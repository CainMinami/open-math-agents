import OMAStatements.S_mo_76525_c2

open OMA.S_mo_76525_c2 Module

namespace OMA.S_mo_76525_c2

private def layer (A : Type) [Ring A] : ℕ → Ideal A
  | 0 => ⊤
  | n + 1 => Ring.jacobson A • layer A n

private theorem vanishes (K A : Type) [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] (d : ℕ) (hd : finrank K A = d) : layer A d = ⊥ := by
  have bound (n : ℕ) : finrank K ((layer A n).restrictScalars K) ≤ d - n := by
    induction n with
    | zero =>
      simpa [hd] using (layer A 0 |>.restrictScalars K).finrank_le
    | succ n ih =>
      by_cases h : layer A n = ⊥
      · rw [layer, h, Submodule.smul_bot]
        rw [Submodule.restrictScalars_bot, Submodule.finrank_eq_zero.mpr rfl]
        exact Nat.zero_le _
      have fg : (layer A n).FG :=
        Submodule.FG.of_restrictScalars K (IsNoetherian.noetherian _)
      have lt : layer A (n+1) < layer A n := Submodule.FG.jacobson_smul_lt h fg
      have := Submodule.finrank_lt_finrank_of_lt ((Submodule.restrictScalars_lt K).mpr lt)
      omega
  have hz := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero
    (show finrank K ((layer A d).restrictScalars K) ≤ 0 by simpa using bound d))
  exact bot_unique (fun _ hv => show _ ∈ (⊥ : Submodule K A) from hz.le hv)

private theorem translate_mem {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Fintype G]
    (x : MonoidAlgebra (ZMod p) G) (g : G)
    {V : Submodule (ZMod p) (MonoidAlgebra (ZMod p) G)}
    {v : MonoidAlgebra (ZMod p) G} (hv : v ∈ V) :
    MonoidAlgebra.of (ZMod p) G g * x * v ∈ step x V := by
  let b := finBasis (ZMod p) V
  let w : V := ⟨v, hv⟩
  have he : (∑ i, (b.repr w i) • (b i).val) = v := by
    have hsum := congrArg V.subtype (b.sum_repr w)
    rw [map_sum] at hsum
    simpa only [map_smul, Submodule.subtype_apply] using hsum
  rw [← he, Finset.mul_sum]
  apply Submodule.sum_mem
  intro i _
  rw [mul_smul_comm]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(g, i), rfl⟩)

end OMA.S_mo_76525_c2

theorem OMA.solution : type_of% @OMA.S_mo_76525_c2.main := by
  intro p hp G hG hfin x
  let A := MonoidAlgebra (ZMod p) G
  constructor
  · intro hx
    have incl (n : ℕ) : (step x)^[n] ⊤ ≤ (layer A n).restrictScalars (ZMod p) := by
      induction n with
      | zero => exact fun _ _ => Submodule.mem_top
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        apply Submodule.span_le.mpr
        rintro _ ⟨⟨g, i⟩, rfl⟩
        let b := finBasis (ZMod p) ((step x)^[n] ⊤)
        exact Ideal.mul_mem_mul ((Ring.jacobson A).mul_mem_left _ hx) (ih (b i).property)
    have dim : finrank (ZMod p) A = Fintype.card G := by
      exact finrank_eq_card_basis
        (Finsupp.basisSingleOne.map (MonoidAlgebra.coeffLinearEquiv (ZMod p)).symm)
    have h := incl (Fintype.card G)
    rw [vanishes (ZMod p) A _ dim] at h
    exact bot_unique h
  · intro h
    rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
    intro y
    have mem (n : ℕ) : (y * x) ^ n ∈ (step x)^[n] ⊤ := by
      induction n with
      | zero => exact Submodule.mem_top
      | succ n ih =>
        rw [Function.iterate_succ_apply', pow_succ']
        generalize (y * x) ^ n = v at ih ⊢
        induction y using MonoidAlgebra.induction_on with
        | of g => exact translate_mem x g ih
        | add a b ha hb =>
          rw [add_mul, add_mul]
          exact Submodule.add_mem _ ha hb
        | smul r a ha =>
          rw [smul_mul_assoc, smul_mul_assoc]
          exact Submodule.smul_mem _ r ha
    have hn : IsNilpotent (y * x) := by
      have hm := mem (Fintype.card G)
      rw [h] at hm
      exact ⟨_, hm⟩
    obtain ⟨z, hz⟩ := hn.isUnit_add_one.exists_left_inv
    rw [mul_add, mul_one, ← mul_assoc] at hz
    exact ⟨z, by rw [hz, sub_self]; exact Submodule.zero_mem _⟩
