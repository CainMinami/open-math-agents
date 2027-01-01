import OMAStatements.S_mo_333146_c2

open Polynomial OMA.S_mo_333146_c2

namespace ReciprocalRoots
variable {p : ℕ} [Fact p.Prime]

private theorem reduceProd (k : ℕ) (z w : ZMod p) (h : z*w = 1) :
    (∏ j ∈ Finset.range k, (a p j - z)) =
      eval (z+w) (quadCoeffs p k).1 + z * eval (z+w) (quadCoeffs p k).2 := by
  induction k with
  | zero => simp [quadCoeffs]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, quadCoeffs]
    simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X]
    linear_combination eval (z+w) (quadCoeffs p n).2 * h

private theorem doubleRoot (x y c : ZMod p) :
    (x = c ∧ y = c) ↔ (x+y = 2*c ∧ x*y = c^2) := by
  constructor
  · rintro ⟨rfl, rfl⟩
    constructor <;> ring
  · rintro ⟨hs, hm⟩
    have hx : (x-c)^2 = 0 := by
      linear_combination x*hs - hm
    have he := sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
    exact ⟨he, by linear_combination hs - he⟩

private theorem criterion (k : ℕ) (z w : ZMod p) (h : z*w = 1) :
    (f p k z = 0 ∧ f p k w = 0) ↔ IsRoot (traces p k) (z+w) := by
  unfold f traces
  rw [sub_eq_zero, sub_eq_zero, reduceProd k z w h,
    reduceProd k w z (by rw [mul_comm, h]), add_comm w z, doubleRoot]
  rw [← dvd_iff_isRoot, dvd_gcd_iff, dvd_iff_isRoot, dvd_iff_isRoot]
  simp only [IsRoot, eval_sub, eval_add, eval_mul, eval_X, eval_C, eval_pow,
    eval_ofNat, sub_eq_zero]
  apply and_congr
  · apply iff_of_eq
    congr 1
    ring
  · apply iff_of_eq
    congr 1
    linear_combination (eval (z+w) (quadCoeffs p k).2)^2 * h

end ReciprocalRoots

theorem OMA.solution : type_of% @OMA.S_mo_333146_c2.main := by
  intro p k hp _ z
  constructor
  · rintro ⟨hz, hf⟩
    have h := mul_inv_cancel₀ hz
    exact ⟨z+z⁻¹, (ReciprocalRoots.criterion k z z⁻¹ h).mp hf,
      by linear_combination -h⟩
  · rintro ⟨t, ht, he⟩
    have hz : z ≠ 0 := by
      intro hz
      simp [hz] at he
    have h := mul_inv_cancel₀ hz
    have et : t = z+z⁻¹ := by
      apply mul_left_cancel₀ hz
      linear_combination -he - h
    rw [et] at ht
    exact ⟨hz, (ReciprocalRoots.criterion k z z⁻¹ h).mpr ht⟩
