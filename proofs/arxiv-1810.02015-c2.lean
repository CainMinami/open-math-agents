import OMAStatements.S_arxiv_1810_02015_c2
import Mathlib

namespace W1810b

theorem key {H : Type} [Ring H] (T a b : H) (hT : (T + 1) * (T - a) = 0) (hba : b * a = 1)
    (hTb : T * b = b * T) (hTa : T * a = a * T) :
    T * (b * T - (1 - b)) = 1 ∧ (b * T - (1 - b)) * T = 1 ∧
      (T + 1) * (T + 1) = (1 + a) * (T + 1) := by
  have h1 : T * (b * T - (1 - b)) - 1 =
      b * ((T + 1) * (T - a)) + (b * a - 1) * (T + 1) + b * (T * a - a * T) +
        (T * b - b * T) * T + (T * b - b * T) := by
    noncomm_ring
  have h2 : (b * T - (1 - b)) * T - 1 =
      b * ((T + 1) * (T - a)) + (b * a - 1) * (T + 1) + b * (T * a - a * T) := by
    noncomm_ring
  have h3 : (T + 1) * (T + 1) - (1 + a) * (T + 1) = (T + 1) * (T - a) + (T * a - a * T) := by
    noncomm_ring
  rw [hT, hba, hTb, hTa] at h1
  rw [hT, hba, hTa] at h2
  rw [hT, hTa] at h3
  simp only [sub_self, mul_zero, zero_mul, add_zero, zero_add] at h1 h2 h3
  exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2, sub_eq_zero.mp h3⟩

end W1810b

open W1810b in
theorem OMA.solution : type_of% @OMA.S_arxiv_1810_02015_c2.main := by
  intro H _ _ T hT
  apply key T _ _ hT
  · rw [← map_mul, ← LaurentPolynomial.T_add]
    norm_num
  · exact (Algebra.commutes _ T).symm
  · exact (Algebra.commutes _ T).symm
