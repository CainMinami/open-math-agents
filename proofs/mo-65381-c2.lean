import OMAStatements.S_mo_65381_c2

open Cardinal Set

namespace OMA.S_mo_65381_c2

/-- 在不可数多个位置中，必有无限多个位置的值具有同一个上界。
否则，由单点集对应的可数多个值截出的有限集就覆盖了整个幂集。 -/
private theorem bounded_positions {A : Type} [LinearOrder A] (g : Set ℕ → A) :
    ∃ b : A, {x | g x ≤ b}.Infinite := by
  by_contra h
  have hfin (b : A) : {x | g x ≤ b}.Finite := by
    by_contra hn
    exact h ⟨b, hn⟩
  have hu : Uncountable (Set ℕ) := aleph0_lt_mk_iff.mp (by
    rw [mk_set_nat]
    exact aleph0_lt_continuum)
  apply Set.not_countable_univ (α := Set ℕ)
  refine (Set.countable_iUnion (fun n : ℕ => (hfin (g {n})).countable)).mono ?_
  intro x _
  by_contra hx
  apply Set.infinite_range_of_injective (Set.singleton_injective (α := ℕ))
  apply (hfin (g x)).subset
  rintro _ ⟨n, rfl⟩
  exact le_of_not_ge (fun hn => hx (Set.mem_iUnion.mpr ⟨n, hn⟩))

/-- 记录一个上界、互异的列位置及这些列上的取值。 -/
private abbrev Trace (κ : Cardinal.{0}) :=
  Σ b : κ.ord.ToType, (ℕ → Set ℕ) × (ℕ → Set.Iic b)

private theorem trace_bound {κ : Cardinal.{0}} (hk : ℵ₀ < κ)
    (hsmall : ∀ μ : Cardinal.{0}, μ < κ → μ ^ ℵ₀ ≤ κ) : #(Trace κ) ≤ κ := by
  unfold Trace
  rw [mk_sigma]
  refine (sum_le_sum _ (fun _ : κ.ord.ToType => κ) ?_).trans ?_
  · intro b
    rw [mk_prod, lift_id, lift_id]
    apply Cardinal.mul_le_of_le hk.le
    · rw [← power_def, mk_nat, mk_set_nat, continuum_power_aleph0, ← two_power_aleph0]
      exact hsmall 2 (natCast_lt_aleph0.trans hk)
    · rw [← power_def, mk_nat]
      apply hsmall
      have hi : ℵ₀ ≤ #κ.ord.ToType := by rw [mk_ord_toType]; exact hk.le
      exact (mk_Iic_lt b (by simp) hi).trans_eq (mk_ord_toType κ)
  · rw [sum_const', mk_ord_toType, Cardinal.mul_eq_self hk.le]

private theorem greatest {κ : Cardinal.{0}} (hk : ℵ₀ < κ)
    (hsmall : ∀ μ : Cardinal.{0}, μ < κ → μ ^ ℵ₀ ≤ κ) :
    IsGreatest {lam : Cardinal.{0} | HasAlmostDisjointFamily lam κ} κ := by
  constructor
  · exact ⟨fun a _ => a, fun a b hab => by simp [hab]⟩
  intro lam hf
  obtain ⟨f, hfin⟩ := hf
  by_contra! hlt
  have hcols : #(Set ℕ) ≤ #lam.out := by
    rw [mk_set_nat, ← two_power_aleph0, mk_out]
    exact (hsmall 2 (natCast_lt_aleph0.trans hk)).trans hlt.le
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hcols
  obtain ⟨v⟩ := Cardinal.eq.mp ((mk_out κ).trans (mk_ord_toType κ).symm)
  have hcode (a : lam.out) : ∃ t : Trace κ, Function.Injective t.2.1 ∧
      ∀ n, v (f a (e (t.2.1 n))) = (t.2.2 n).val := by
    obtain ⟨b, hb⟩ := bounded_positions (fun x => v (f a (e x)))
    let u := hb.natEmbedding _
    refine ⟨⟨b, fun n => (u n).val, fun n => ⟨_, (u n).property⟩⟩, ?_, fun n => rfl⟩
    exact Subtype.val_injective.comp u.injective
  choose code hpos hval using hcode
  have hinj : Function.Injective code := by
    intro a b heq
    by_contra hab
    apply Set.infinite_range_of_injective (e.injective.comp (hpos a))
    apply (hfin a b hab).subset
    rintro _ ⟨n, rfl⟩
    change f a (e ((code a).2.1 n)) = f b (e ((code a).2.1 n))
    apply v.injective
    rw [hval a n, heq, hval b n]
  apply hlt.not_ge
  rw [← mk_out lam]
  exact (mk_le_of_injective hinj).trans (trace_bound hk hsmall)

/-- 从任意给定的基数开始取可数层幂集。König 定理给出极限处的严格不等式。 -/
private theorem examples (θ : Cardinal.{0}) :
    ∃ κ : Cardinal.{0}, θ < κ ∧ ℵ₀ < κ ∧ κ < κ ^ ℵ₀ ∧
      IsGreatest {lam : Cardinal.{0} | HasAlmostDisjointFamily lam κ} κ := by
  let a : ℕ → Cardinal.{0} := Nat.rec (max θ ℵ₀) (fun _ c => 2 ^ c)
  let κ := Cardinal.sum a
  have hstep (n : ℕ) : a (n + 1) = 2 ^ a n := rfl
  have ha (n : ℕ) : a n < κ := by
    exact (cantor (a n)).trans_le ((hstep n) ▸ le_sum a (n + 1))
  have hω (n : ℕ) : ℵ₀ ≤ a n := by
    induction n with
    | zero => exact le_max_right _ _
    | succ n ih => exact ih.trans (cantor (a n)).le
  have hk := (hω 0).trans_lt (ha 0)
  refine ⟨κ, (le_max_left θ ℵ₀).trans_lt (ha 0), hk, ?_, greatest hk ?_⟩
  · have hp := sum_lt_prod a (fun _ : ℕ => κ) ha
    rw [prod_const', mk_nat] at hp
    exact hp
  · intro μ hμ
    have hex : ∃ n, μ < a n := by
      by_contra! h
      have hm : ℵ₀ ≤ μ := (hω 0).trans (h 0)
      apply hμ.not_ge
      exact (sum_le_sum a (fun _ => μ) h).trans (by
        rw [sum_const', mk_nat, aleph0_mul_eq hm])
    obtain ⟨n, hn⟩ := hex
    calc
      μ ^ ℵ₀ ≤ (2 ^ a n) ^ ℵ₀ := Cardinal.power_le_power_right (hn.trans (cantor _)).le
      _ = 2 ^ a n := by rw [← Cardinal.power_mul, mul_aleph0_eq (hω n)]
      _ ≤ κ := (hstep n) ▸ (ha (n + 1)).le

end OMA.S_mo_65381_c2

open OMA.S_mo_65381_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_65381_c2.main :=
  ⟨fun _ hk hsmall => greatest hk hsmall, examples⟩
