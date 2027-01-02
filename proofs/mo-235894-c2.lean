import OMAStatements.S_mo_235894_c2
import Mathlib

namespace X2_235894
open OMA.S_mo_235894_c2 Polynomial Polynomial.Chebyshev

noncomputable def th (N j : ℕ) : ℝ := Real.pi * (2 * j + 1) / (2 * N)

lemma cos_sum (N m : ℕ) (h0 : 0 < m) (h1 : m < 2 * N) :
    ∑ j ∈ Finset.range N, Real.cos (m * th N j) = 0 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set s := Real.sin (m * Real.pi / (2 * N)) with hs
  have hs0 : s ≠ 0 := by
    apply ne_of_gt
    apply Real.sin_pos_of_pos_of_lt_pi
    · have : (0 : ℝ) < m := by exact_mod_cast h0
      positivity
    · rw [div_lt_iff₀ (by positivity)]
      have : (m : ℝ) < 2 * N := by exact_mod_cast h1
      nlinarith [Real.pi_pos]
  have key : ∀ j : ℕ, 2 * s * Real.cos (m * th N j) =
      Real.sin (m * Real.pi * ((j + 1 : ℕ) : ℝ) / N) - Real.sin (m * Real.pi * (j : ℝ) / N) := by
    intro j
    rw [hs, Real.two_mul_sin_mul_cos]
    have e1 : m * Real.pi / (2 * N) - m * th N j = -(m * Real.pi * (j : ℝ) / N) := by
      unfold th; field_simp; ring
    have e2 : m * Real.pi / (2 * N) + m * th N j = m * Real.pi * ((j + 1 : ℕ) : ℝ) / N := by
      unfold th; push_cast; field_simp; ring
    rw [e1, e2, Real.sin_neg]; ring
  have hsum : 2 * s * ∑ j ∈ Finset.range N, Real.cos (m * th N j) = 0 := by
    rw [Finset.mul_sum]
    simp_rw [key]
    rw [Finset.sum_range_sub (fun j : ℕ => Real.sin (m * Real.pi * (j : ℝ) / N))]
    have : m * Real.pi * (N : ℝ) / N = (m : ℕ) * Real.pi := by field_simp
    rw [this, Real.sin_nat_mul_pi]; simp
  rcases mul_eq_zero.1 hsum with h | h
  · exfalso; exact hs0 (by linarith)
  · exact h

lemma cos_sum0 (N : ℕ) : ∑ j ∈ Finset.range N, Real.cos ((0 : ℕ) * th N j) = N := by simp

lemma cc (a b : ℕ) (x : ℝ) :
    Real.cos (a * x) * Real.cos (b * x) =
      (Real.cos (((a + b : ℕ) : ℝ) * x) + Real.cos (((if b ≤ a then a - b else b - a : ℕ) : ℝ) * x)) / 2 := by
  have h2 := Real.two_mul_cos_mul_cos (a * x) (b * x)
  have e : Real.cos (((if b ≤ a then a - b else b - a : ℕ) : ℝ) * x) = Real.cos (a * x - b * x) := by
    split_ifs with h
    · rw [Nat.cast_sub h]; ring_nf
    · rw [Nat.cast_sub (by omega), show ((b : ℝ) - a) * x = -(a * x - b * x) by ring, Real.cos_neg]
  rw [e]; push_cast
  rw [show ((a : ℝ) + b) * x = a * x + b * x by ring]
  linarith

lemma orth (N k l : ℕ) (hk : k < N) (hl : l < N) :
    ∑ j ∈ Finset.range N, Real.cos (l * th N j) * Real.cos (k * th N j) =
      if l = k then (if k = 0 then (N : ℝ) else (N : ℝ) / 2) else 0 := by
  simp_rw [cc l k]
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  by_cases hlk : l = k
  · subst hlk
    simp only [if_true, le_refl, Nat.sub_self]
    rw [cos_sum0]
    by_cases h0 : l = 0
    · subst h0; simp only [add_zero, if_true]; rw [cos_sum0]; ring
    · rw [cos_sum N (l + l) (by omega) (by omega), if_neg h0]; ring
  · rw [if_neg hlk, cos_sum N (l + k) (by omega) (by omega),
      cos_sum N _ (by split_ifs <;> omega) (by split_ifs <;> omega)]; ring

end X2_235894

open OMA.S_mo_235894_c2 X2_235894 Polynomial Polynomial.Chebyshev in
theorem OMA.solution : type_of% @OMA.S_mo_235894_c2.main := by
  intro N c k hk
  have hn : ∀ (m : ℕ) (j : ℕ), (T ℝ (m : ℤ)).eval (cnode N j) = Real.cos (m * th N j) := by
    intro m j
    unfold cnode
    rw [T_real_cos]; rfl
  have he : ∀ j, (expansion N c).eval (cnode N j) = ∑ l ∈ Finset.range N, c l * Real.cos (l * th N j) := by
    intro j
    unfold expansion
    rw [eval_finsetSum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [eval_mul, eval_C, hn]
  simp_rw [he, hn, Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ l ∈ Finset.range N, ∑ j ∈ Finset.range N, c l * Real.cos (l * th N j) * Real.cos (k * th N j)
      = c l * (if l = k then (if k = 0 then (N : ℝ) else (N : ℝ) / 2) else 0) := by
    intro l hl
    rw [← orth N k l hk (Finset.mem_range.1 hl), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl this]
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' (Finset.range N) k, if_pos (Finset.mem_range.2 hk)]
  split_ifs <;> ring
