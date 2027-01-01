import OMAStatements.S_mo_245013_c2
import Mathlib
-- ID: mo-245013-c2
-- Model: GPT-6
-- UTC: 2027-01-01T10:00:33Z
-- SHA: fe8ebeb26ca8cfc4507a11e78c32d9c5cf3c0e9e
-- Upstream: b820a8e4c5fa0bb034d6c7e028e207f1c3dedce7

open Matrix OMA.S_mo_245013_c2

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_245013_c2.main := by
  classical
  intro n hn V hV M
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a,b]
  obtain ⟨r, hr⟩ := (V.finite_toSet.image (fun X => X a b / X a a)).bddAbove
  let u : Fin n → ℝ := fun i => if i = a then 1 else r + 1
  have ua : u a = 1 := if_pos rfl
  have ub : u b = r + 1 := if_neg hab.symm
  let w : Fin n → Fin n → ℝ := fun i => Pi.single i 1 - Pi.single a (u i)
  let q : Mat n → ℝ := fun X => ∑ i, star (w i) ⬝ᵥ X *ᵥ w i
  have nonneg (X : Mat n) (h : feasible X) : 0 ≤ q X :=
    Finset.sum_nonneg fun i _ => h.1.dotProduct_mulVec_nonneg _
  have pos (X : Mat n) (hx : X ∈ V) : 0 < q X := by
    have h := hV X hx
    refine (nonneg X h).lt_of_ne fun he => ?_
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ) (fun i _ => h.1.dotProduct_mulVec_nonneg (w i))).mp he.symm
    have colEq (i j : Fin n) : X j i = X j a * u i := by
      have hh := congrFun ((h.1.dotProduct_mulVec_zero_iff _).mp (hz i (Finset.mem_univ _))) j
      simpa [w, mulVec_sub, mulVec_single, Matrix.col, mul_comm, sub_eq_zero] using hh
    have ha : X a a ≠ 0 := by
      intro heq
      have ht : X.trace = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        change X i i = 0
        have hs : X i a = X a i := by
          simpa using congrArg (fun A : Mat n => A a i) h.1.1.eq
        rw [colEq i i, hs, colEq i a, heq, zero_mul, zero_mul]
      exact zero_ne_one (ht.symm.trans h.2)
    have hl : X a b / X a a ≤ r := hr ⟨X,hx,rfl⟩
    rw [colEq b a, mul_comm, mul_div_cancel_right₀ _ ha, ub] at hl
    linarith
  obtain ⟨s,hs⟩ := (V.finite_toSet.image (fun X => (M+1) / q X)).bddAbove
  let k := max s 0
  let C : Mat n := of fun i j => (if i = j then 1 else 0) - k * ∑ l, w l i * w l j
  have val (X : Mat n) (h : feasible X) : value C X = 1 - k * q X := by
    unfold value
    simp only [C, of_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    change X.trace - _ = _
    rw [h.2]
    congr 1
    simp only [q, dotProduct, mulVec, Pi.star_apply, star_trivial, mul_assoc,
      Finset.sum_mul, Finset.mul_sum]
    conv_lhs =>
      arg 2
      ext i
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  refine ⟨C, ?_, ⟨?_, ?_⟩, ?_⟩
  · ext i j
    simp [C, eq_comm, mul_comm]
  · have hu : 0 < u ⬝ᵥ u := by
      unfold dotProduct
      exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨a, Finset.mem_univ _, by simp [ua]⟩
    let Y := (u ⬝ᵥ u)⁻¹ • vecMulVec u u
    have hy : feasible Y := by
      constructor
      · have hp : (vecMulVec u u).PosSemidef := by
          simpa using posSemidef_vecMulVec_self_star u
        exact hp.smul (inv_nonneg.mpr hu.le)
      · simp [Y, trace_smul, trace_vecMulVec, hu.ne']
    refine ⟨Y, hy, ?_⟩
    have hq : q Y = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hw : u ⬝ᵥ w i = 0 := by
        simp [w, dotProduct_sub, dotProduct_single, ua]
      simp [Y, smul_mulVec, vecMulVec_mulVec, hw]
    rw [val Y hy, hq, mul_zero, sub_zero]
  · rintro _ ⟨X,hx,rfl⟩
    rw [val X hx]
    exact sub_le_self _ (mul_nonneg (le_max_right _ _) (nonneg X hx))
  · intro X hx
    have hb : (M+1) / q X ≤ k := le_trans (hs ⟨X,hx,rfl⟩) (le_max_left _ _)
    rw [val X (hV X hx)]
    linarith [(div_le_iff₀ (pos X hx)).mp hb]
