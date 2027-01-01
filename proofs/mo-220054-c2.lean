import OMAStatements.S_mo_220054_c2
open OMA.S_mo_220054_c2 Finset Matrix
namespace WalshProof
variable {n k : ℕ} (a : V n) (c : Fin k → V n)

private lemma sign_add (u v : ZMod 2) :
    (if u + v = 0 then (1 : ℚ) else -1) =
    (if u = 0 then (1 : ℚ) else -1) * (if v = 0 then (1 : ℚ) else -1) := by
  have cases2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases cases2 u with rfl | rfl <;> rcases cases2 v with rfl | rfl <;> simp [show (1:ZMod 2) + 1 = 0 by decide]

private lemma addW (b x : V n) : walsh (a+b) x = walsh a x * walsh b x := by
  simp only [walsh, Pi.add_apply, add_mul, sum_add_distrib, sign_add]

private lemma avg (s : Finset (Fin k)) :
    moment a c s = if a + ∑ i ∈ s, c i = 0 then 1 else 0 := by
  have prodW (x : V n) : ∏ i ∈ s, walsh (c i) x = walsh (∑ i ∈ s, c i) x := by
    induction s using Finset.induction_on with
    | empty => simp [walsh]
    | @insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, addW]
  unfold moment
  simp_rw [prodW, ← addW]
  generalize a + ∑ i ∈ s, c i = b
  split_ifs with hb
  · subst b
    simp [walsh]
  · obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
      by_contra! h
      exact hb (funext h)
    let y : V n := Pi.single i 1
    have hy : walsh b y = -1 := by
      simp [walsh, y, Pi.single_apply, mul_ite, hi]
    have h := Equiv.sum_comp (Equiv.addRight y) (walsh b)
    have shift (x : V n) : walsh b (x+y) = -walsh b x := by
      have e : walsh b (x+y) = walsh b x * walsh b y := by
        simp only [walsh, Pi.add_apply, mul_add, sum_add_distrib, sign_add]
      rw [e, hy, mul_neg_one]
    simp only [Equiv.coe_addRight, shift, sum_neg_distrib] at h
    rw [show ∑ x, walsh b x = 0 by linarith, zero_div]

private lemma diff (s t : Finset (Fin k)) (ht : t ⊆ s) :
    moment (0 : V n) c (s \ t) =
      if a + ∑ i ∈ s, c i = a + ∑ i ∈ t, c i then 1 else 0 := by
  rw [avg, zero_add, ← sum_sdiff ht (f := c)]
  simp only [add_right_inj, add_eq_right]

private lemma vanish (s : Finset (Fin k)) :
    a + ∑ i ∈ s, c i ≠ 0 → cumulant a c s = 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs
    rw [cumulant, avg, if_neg hs, sum_eq_zero, sub_zero]
    intro t ht
    have h := mem_ssubsets.mp ht
    rw [dif_pos h, diff a c s t h.1]
    split_ifs with he
    · rw [ih t h (he ▸ hs : a + ∑ i ∈ t, c i ≠ 0), zero_mul]
    · exact mul_zero _

private lemma unitDet {ι : Type} [PartialOrder ι] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℚ) (d : ∀ i, A i i = 1) (z : ∀ i j, ¬ j ≤ i → A i j = 0) :
    A.det = 1 := by
  let e : ι ≃ LinearExtension ι := ⟨toLinearExtension, fun i => i, fun _ => rfl, fun _ => rfl⟩
  let := Fintype.ofEquiv ι e
  rw [← det_reindex_self e A, det_of_isLowerTriangular]
  · simp [Matrix.reindex_apply, d]
  · intro i j hij
    apply z
    intro h
    exact (not_le_of_gt (show i < j from hij)) ((toLinearExtension (α := ι)).monotone (show e.symm j ≤ e.symm i from h))

private lemma rowSum (s : Finset (Fin k)) (hs : a + ∑ i ∈ s, c i = 0) :
    (∑ t ∈ fiber a c, if t ⊆ s then cumulant a c t else 0) = 1 := by
  rw [← sum_filter]
  have hset : (fiber a c).filter (fun t => t ⊆ s) =
      s.powerset.filter (fun t => a + ∑ i ∈ t, c i = 0) := by
    ext t
    simp [fiber, and_comm]
  rw [hset, sum_filter, ← sum_erase_add _ _ (mem_powerset.mpr (Subset.refl s)), if_pos hs]
  conv_lhs => rhs; rw [cumulant, avg, if_pos hs]
  suffices he : (∑ t ∈ s.powerset.erase s, if a + ∑ i ∈ t, c i = 0 then cumulant a c t else 0) =
      ∑ t ∈ s.ssubsets, (if _h : t ⊂ s then cumulant a c t * moment 0 c (s \ t) else 0) by
    rw [he]; ring
  apply sum_congr
  · rfl
  intro t ht
  have h := mem_ssubsets.mp (show t ∈ s.ssubsets from ht)
  rw [dif_pos h, diff a c s t h.1, hs]
  by_cases he : a + ∑ i ∈ t, c i = 0
  · simp [he]
  · simp [he, Ne.symm he]

end WalshProof
open WalshProof

theorem OMA.solution : type_of% @OMA.S_mo_220054_c2.main := by
  intro n k a c
  split_ifs with h
  · let A : Matrix ↥(fiber a c) ↥(fiber a c) ℚ :=
      Matrix.of fun s t => if t.val ⊆ s.val then 1 else 0
    let v : ↥(fiber a c) → ℚ := fun t => cumulant a c t.val
    let u : ↥(fiber a c) := ⟨univ, by simp [fiber, h]⟩
    have hd : A.det = 1 := by
      apply unitDet
      · intro i
        simp [A]
      · intro i j hij
        exact if_neg (show ¬ j.val ⊆ i.val from hij)
    have hv : A *ᵥ v = fun _ => 1 := by
      funext s
      simp only [mulVec, dotProduct, A, v, Matrix.of_apply, ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_subtype (fiber a c) (fun _ => Iff.rfl)
        (fun t => if t ⊆ s.val then cumulant a c t else 0)]
      exact rowSum a c s.val (mem_filter.mp s.property).2
    have ht : table a c = A.updateCol u (fun _ => 1) := by
      ext s t
      simp only [table, A, Matrix.of_apply, Matrix.updateCol_apply, Subtype.ext_iff, u]
      split_ifs <;> grind
    rw [ht, ← cramer_apply, cramer_eq_adjugate_mulVec, ← hv, mulVec_mulVec,
      adjugate_mul, hd, one_smul, one_mulVec]
  · exact vanish a c univ h
