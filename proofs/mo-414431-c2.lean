import OMAStatements.S_mo_414431_c2
import Mathlib

namespace ABC414431

/-- `q(a,b) = (a⁵+b⁵)/(a+b)` is `5a⁴` modulo `a+b`. -/
lemma q_mod_a (a b : ℤ) :
    a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4
      = 5 * a ^ 4 + (a + b) * (-4 * a ^ 3 + 3 * a ^ 2 * b - 2 * a * b ^ 2 + b ^ 3) := by
  ring

/-- `q(a,b)` is `5b⁴` modulo `a+b`. -/
lemma q_mod_b (a b : ℤ) :
    a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4
      = 5 * b ^ 4 + (a + b) * (-4 * b ^ 3 + 3 * a * b ^ 2 - 2 * a ^ 2 * b + a ^ 3) := by
  ring

/-- If `q(a,b) = c² (a+b)²` then `a+b ∣ 5a⁴`. -/
lemma dvd_a (a b c : ℤ)
    (h : a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4 - c ^ 2 * (a + b) ^ 2 = 0) :
    (a + b) ∣ 5 * a ^ 4 := by
  refine ⟨c ^ 2 * (a + b) - (-4 * a ^ 3 + 3 * a ^ 2 * b - 2 * a * b ^ 2 + b ^ 3), ?_⟩
  have := q_mod_a a b
  linear_combination h - this

/-- If `q(a,b) = c² (a+b)²` then `a+b ∣ 5b⁴`. -/
lemma dvd_b (a b c : ℤ)
    (h : a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4 - c ^ 2 * (a + b) ^ 2 = 0) :
    (a + b) ∣ 5 * b ^ 4 := by
  refine ⟨c ^ 2 * (a + b) - (-4 * b ^ 3 + 3 * a * b ^ 2 - 2 * a ^ 2 * b + a ^ 3), ?_⟩
  have := q_mod_b a b
  linear_combination h - this

end ABC414431

open OMA.S_mo_414431_c2 ABC414431 in
theorem OMA.solution : type_of% @OMA.S_mo_414431_c2.main := by
  refine ⟨fun x y z => by unfold f; ring, ?_⟩
  intro x y z hf
  have hs : x + y = (x + z) + (y - z) := by ring
  have h' : (x + z) ^ 4 - (x + z) ^ 3 * (y - z) + (x + z) ^ 2 * (y - z) ^ 2 - (x + z) * (y - z) ^ 3
      + (y - z) ^ 4 - (-3 * x + 4 * y) ^ 2 * ((x + z) + (y - z)) ^ 2 = 0 := by
    rw [← hs]; exact hf
  have ha := dvd_a (x + z) (y - z) (-3 * x + 4 * y) h'
  have hb := dvd_b (x + z) (y - z) (-3 * x + 4 * y) h'
  rw [← hs] at ha hb
  refine ⟨⟨ha, hb⟩, fun hcop => ?_⟩
  have hcop4 : IsCoprime (x + y) ((y - z) ^ 4) := hcop.pow_right
  have hb' : (x + y) ∣ (y - z) ^ 4 * 5 := by rw [mul_comm]; exact hb
  exact hcop4.dvd_of_dvd_mul_left hb'
