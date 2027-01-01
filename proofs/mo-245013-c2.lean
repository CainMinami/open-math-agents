import OMAStatements.S_mo_245013_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# One diagonal entry suffices to avoid saturation

Source: https://mathoverflow.net/questions/245013
Use an upper bound r on the inverses of one sample diagonal, with
zero inverse at zero. The penalty is the trace outside the selected
plane plus the quadratic form on (-r,1). It vanishes on the projector
onto (1,r). For strict positivity on samples, evaluate the quadratic
form at the doubled or halved slope, according to the diagonal entry.
-/

open OMA.S_mo_245013_c2 Matrix

set_option maxHeartbeats 1100000 in
theorem OMA.solution : type_of% @OMA.S_mo_245013_c2.main := by
  intro n hn V hv M
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, hn⟩
  have h : a ≠ b := by simp [a, b]
  obtain ⟨r, hr⟩ := (V.finite_toSet.image fun X => (X a a)⁻¹).bddAbove
  let w : Fin n → ℝ := Pi.single a (-r) + Pi.single b 1
  let g (X : Mat n) := 1 - (X a a + X b b) + star w ⬝ᵥ X *ᵥ w
  have diag (X : Mat n) (p : feasible X) : 0 ≤ 1 - (X a a + X b b) := by
    rw [sub_nonneg, ← p.2, trace, ← Finset.sum_pair (f := fun i => X i i) h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => p.1.diag_nonneg
  have pos (X : Mat n) (hx : X ∈ V) : 0 < g X := by
    have p := hv X hx
    have hq (t : ℝ) := p.1.dotProduct_mulVec_nonneg (Pi.single a (-t) + Pi.single b 1)
    simp [g, w, Matrix.mulVec] at hq ⊢
    rcases (show 0 ≤ X a a from p.1.diag_nonneg).eq_or_lt with e | e
    · linarith [diag X p, hq (2 * r), congrArg (fun t => t * r ^ 2) e]
    · have hi : (X a a)⁻¹ ≤ r := hr ⟨X, hx, rfl⟩
      linarith [diag X p, hq (r / 2), (inv_le_iff_one_le_mul₀ e).mp hi,
        mul_nonneg (sq_nonneg (r - 1)) e.le]
  obtain ⟨s, hs⟩ := (V.finite_toSet.image fun X => (M + 1) / g X).bddAbove
  let k := max s 0
  let C : Mat n := 1 - k • (1 - (single a a 1 + single b b 1) + vecMulVec w w)
  have val (X : Mat n) (p : feasible X) : value C X = 1 - k * g X := by
    simp [C, value, g, one_apply, single_apply, sub_mul, add_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, vecMulVec, dotProduct, Matrix.mulVec,
      mul_assoc, ite_and, show (∑ i, X i i) = 1 from p.2]
    simp [mul_add, mul_comm]
  refine ⟨C, ?_, ⟨?_, ?_⟩, ?_⟩
  · simp [IsSymm, C, transpose_vecMulVec]
  · let v : Fin n → ℝ := Pi.single a 1 + Pi.single b r
    let Y := (1 + r ^ 2)⁻¹ • vecMulVec v v
    have py : feasible Y := by
      refine ⟨?_, ?_⟩
      · simpa using (posSemidef_vecMulVec_self_star v).smul (show 0 ≤ (1 + r ^ 2)⁻¹ by positivity)
      · simp [Y, trace_smul, trace_vecMulVec, v, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h.symm,
          ← sq, show 1 + r ^ 2 ≠ 0 by positivity]
    refine ⟨Y, py, (val Y py).trans ?_⟩
    simp [Y, g, w, v, vecMulVec, mulVec, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h.symm]
    exact Or.inr (by linarith [inv_mul_cancel₀ (show 1 + r ^ 2 ≠ 0 by positivity)])
  · exact fun _ ⟨X, p, e⟩ => e ▸ (val X p).le.trans (sub_le_self _
      (mul_nonneg (le_max_right _ _) (add_nonneg (diag X p) (p.1.dotProduct_mulVec_nonneg w))))
  · intro X hx
    linarith only [val X (hv X hx), (div_le_iff₀ (pos X hx)).mp
      (show (M + 1) / g X ≤ k from (hs ⟨X, hx, rfl⟩).trans (le_max_left _ _))]
