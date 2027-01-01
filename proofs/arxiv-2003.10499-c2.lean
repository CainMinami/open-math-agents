import OMAStatements.S_arxiv_2003_10499_c2
import Mathlib

namespace W03b

open Real OMA.S_arxiv_2003_10499_c2

lemma sin_pos_of (m i : ℕ) (hm : 0 < m) (hi : 0 < i) (him : i < m) :
    0 < sin (i * π / m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  have him' : (i : ℝ) < m := by exact_mod_cast him
  apply sin_pos_of_pos_of_lt_pi
  · positivity
  · rw [div_lt_iff₀ hm']; nlinarith [pi_pos]

end W03b

open Real OMA.S_arxiv_2003_10499_c2 W03b in
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_10499_c2.main := by
  intro m hm
  have hm0 : 0 < m := by omega
  have hmR : (m : ℝ) ≠ 0 := by positivity
  have hs : 0 < sin (π / m) := by
    have := sin_pos_of m 1 hm0 one_pos (by omega)
    simpa using this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [dim]
  · simp [dim, hs.ne']
  · unfold dim
    rw [mul_div_assoc, mul_div_cancel₀ π hmR, sin_pi, zero_div]
  · intro i hi him
    exact div_pos (sin_pos_of m i hm0 hi him) hs
  · intro i hi
    unfold dim
    congr 1
    rw [Nat.cast_sub hi]
    have : ((m : ℝ) - i) * π / m = π - i * π / m := by field_simp
    rw [this, sin_pi_sub]
  · intro i hi
    unfold dim
    rw [Nat.cast_sub hi]
    push_cast
    have e1 : ((i : ℝ) - 1) * π / m = i * π / m - π / m := by ring
    have e2 : ((i : ℝ) + 1) * π / m = i * π / m + π / m := by ring
    rw [e1, e2, sin_sub, sin_add]
    field_simp
    ring
  · intro h3
    have h3' : (3 : ℝ) ≤ m := by exact_mod_cast h3
    have hmpos : (0 : ℝ) < m := by positivity
    have hle : π / m ≤ π / 3 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) h3'
    have hpos : 0 < π / m := by positivity
    constructor
    · have : cos (π / 3) ≤ cos (π / m) :=
        cos_le_cos_of_nonneg_of_le_pi hpos.le (by linarith [pi_pos]) hle
      rw [cos_pi_div_three] at this
      linarith
    · have : cos (π / m) < 1 := by
        have h := cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl (by linarith [pi_pos]) hpos
        simpa using h
      linarith
