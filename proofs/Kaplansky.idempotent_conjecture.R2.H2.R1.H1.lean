import OMAReductions.R_Kaplansky_idempotent_conjecture_R2_H2_R1

-- Credit: @Oceanswave

/-!
Zalesskii's trace theorem: expand `a = a ^ p` over `p`-letter words in the support. The sum is
invariant under cyclic rotation, so in characteristic `p` only the constant words survive, and
torsion-freeness leaves the word `(1, ..., 1)`. Supports of size at most `1` are checked directly.
-/

/-- A power expanded into words in the support. -/
private lemma pow_words {K G : Type} [CommSemiring K] [Monoid G] (a : MonoidAlgebra K G) (n : ℕ) :
    a ^ n = ∑ w : Fin n → a.coeff.support,
      MonoidAlgebra.single (List.ofFn fun i => (w i : G)).prod (∏ i, a.coeff (w i)) := by
  induction n with
  | zero => simp [MonoidAlgebra.one_def]
  | succ n ih =>
    rw [pow_succ', ih, ← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type]
    conv_lhs => arg 1; rw [← a.sum_coeff_single, Finsupp.sum]
    simp [Finset.sum_mul_sum, List.ofFn_succ, Fin.prod_univ_succ]
    exact (Finset.sum_attach _ _).symm

open Fin.NatCast in
/-- In characteristic `p`, a rotation-invariant sum over `p`-letter words only sees constants. -/
private lemma sum_words {K β : Type} [CommRing K] [Fintype β] {m : ℕ} [CharP K (m + 1)]
    (hp : (m + 1).Prime) (F : (Fin (m + 1) → β) → K) (hF : ∀ w, F (fun i => w (i + 1)) = F w) :
    ∑ w, F w = ∑ b, F fun _ => b := by
  classical
  let σ : Equiv.Perm (Fin (m + 1) → β) := (Equiv.addRight 1).symm.arrowCongr (Equiv.refl β)
  have hσ : σ ^ (m + 1) = 1 := by
    have h : ∀ k : ℕ, ∀ w i, (σ ^ k) w i = w (i + k) := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        intro w i
        rw [pow_succ, Equiv.Perm.mul_apply, ih, Nat.cast_succ, ← add_assoc]
        rfl
    ext w i
    rw [h, Fin.natCast_self, add_zero, Equiv.Perm.one_apply]
  have hfix : ({w | σ w = w} : Finset _) = Finset.univ.image fun b _ => b := by
    ext w
    simp only [Finset.mem_filter_univ, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun h => ⟨w 0, funext fun i => ?_⟩, by rintro ⟨b, rfl⟩; rfl⟩
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      rw [ih, ← Fin.coeSucc_eq_succ]
      exact (congrFun h i.castSucc).symm
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun w => σ w = w), hfix,
    Finset.sum_image fun _ _ _ _ h => congrFun h 0, add_eq_left]
  refine (Finset.sum_comp id F).trans (Finset.sum_eq_zero fun c _ => ?_)
  rw [nsmul_eq_mul, (CharP.cast_eq_zero_iff K (m + 1) _).mpr, zero_mul]
  have := Fact.mk hp
  by_contra h
  rw [← Fintype.card_coe] at h
  obtain ⟨x, hx⟩ := Equiv.Perm.exists_fixed_point_of_prime (n := 1) h
    (σ := σ.subtypePerm fun w => by simp [show F (σ w) = F w from hF w])
    (by rw [pow_one, Equiv.Perm.subtypePerm_pow]; simp only [hσ]; rfl)
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).2 (congrArg Subtype.val hx)

theorem OMA.solution : OMA.R_Kaplansky_idempotent_conjecture_R2_H2_R1.H1 := by
  classical
  refine ⟨fun p K _ _ G _ hp hG a ha => ?_, fun K _ G _ a ha hs => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.succ_pred hp.ne_zero).symm⟩
    conv_rhs => rw [← ha.pow_succ_eq m, pow_words]
    simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    rw [sum_words hp]
    · have h (g : G) : g ^ (m + 1) = 1 ↔ g = 1 :=
        ⟨fun h => hG.eq_one_of_isOfFinOrder (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, m.succ_pos, h⟩),
          fun h => by rw [h, one_pow]⟩
      simp only [List.ofFn_const, List.prod_replicate, Fin.prod_const, h]
      rw [Finset.sum_coe_sort a.coeff.support fun g => if g = 1 then a.coeff g ^ (m + 1) else 0,
        Finset.sum_ite_eq']
      split_ifs with h1
      · rfl
      · rw [Finsupp.notMem_support_iff.mp h1, zero_pow m.succ_ne_zero]
    · intro w
      refine if_congr ?_ (Equiv.prod_comp (Equiv.addRight 1) fun i => a.coeff (w i)) rfl
      rw [List.ofFn_succ', List.ofFn_succ (f := fun i => (w i : G))]
      simpa using mul_eq_one_comm
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with h0 | h1
    · exact .inl (by simpa using h0)
    · obtain ⟨g, c, hc, h⟩ := Finsupp.card_support_eq_one'.mp h1
      obtain rfl : a = .single g c := MonoidAlgebra.coeff_injective h
      rcases MonoidAlgebra.single_inj.mp ((MonoidAlgebra.single_mul_single _ _ _ _).symm.trans ha)
        with ⟨h2, h3⟩ | ⟨h2, -⟩
      · rw [mul_eq_left.mp h2, (mul_eq_left₀ hc).mp h3]
        exact .inr MonoidAlgebra.one_def.symm
      · exact (mul_ne_zero hc hc h2).elim
