import OMAStatements.S_mo_334657_c2
import Mathlib

namespace BelyiC2

open Polynomial OMA.S_mo_334657_c2

noncomputable def k : ℂ := 1 / (lam ^ 256 * (1 - lam) ^ 2869)

lemma lam_ne : lam ≠ 0 := by unfold lam; norm_num
lemma one_sub_lam_ne : 1 - lam ≠ 0 := by unfold lam; norm_num

lemma k_ne : k ≠ 0 := by
  unfold k; exact one_div_ne_zero (mul_ne_zero (pow_ne_zero _ lam_ne) (pow_ne_zero _ one_sub_lam_ne))

lemma phi_eq : phi = C k * X ^ (255 + 1) * (1 - X) ^ (2868 + 1) := by
  unfold phi k; simp only [Nat.reduceAdd]

lemma phi_eq' : phi = C k * X ^ 256 * (1 - X) ^ 2869 := by
  unfold phi k; rfl

lemma gen_eval (m n : ℕ) (c w : ℂ) :
    (C c * X ^ (m + 1) * (1 - X) ^ (n + 1) : ℂ[X]).eval w = c * w ^ (m + 1) * (1 - w) ^ (n + 1) := by
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one]

lemma gen_deriv (m n : ℕ) (c w : ℂ) :
    (derivative (C c * X ^ (m + 1) * (1 - X) ^ (n + 1) : ℂ[X])).eval w =
      c * w ^ m * (1 - w) ^ n * ((m + 1) * (1 - w) - (n + 1) * w) := by
  simp only [derivative_mul, derivative_C, derivative_pow, derivative_sub,
    derivative_one, derivative_X, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one, zero_mul, zero_add, eval_zero, add_tsub_cancel_right]
  push_cast
  ring

lemma phi_eval (w : ℂ) : phi.eval w = k * w ^ 256 * (1 - w) ^ 2869 := by
  rw [phi_eq, gen_eval]

lemma dphi_eval (w : ℂ) :
    (derivative phi).eval w = k * w ^ 255 * (1 - w) ^ 2868 * (256 - 3125 * w) := by
  rw [phi_eq, gen_deriv]
  congr 1
  push_cast
  ring

lemma P_eval (c : ℂ) : P.eval c = (c ^ 5 - c) ^ 4 := by simp [P]

lemma dP_eval (c : ℂ) : (derivative P).eval c = 4 * (c ^ 5 - c) ^ 3 * (5 * c ^ 4 - 1) := by
  simp [P, derivative_pow, derivative_sub]

lemma P_crit (c : ℂ) (h : (derivative P).eval c = 0) : P.eval c = 0 ∨ P.eval c = lam := by
  rw [dP_eval] at h
  rw [P_eval]
  rcases mul_eq_zero.1 h with h1 | h1
  · left
    rcases mul_eq_zero.1 h1 with h2 | h2
    · norm_num at h2
    · rw [pow_eq_zero_iff (by norm_num)] at h2; rw [h2]; ring
  · right
    have h4 : c ^ 4 = 1 / 5 := by linear_combination h1 / 5
    have h5 : c ^ 5 - c = -(4 / 5) * c := by linear_combination c * h4
    rw [h5, lam]
    linear_combination (256 / 625) * h4

lemma phi_crit (w : ℂ) (h : (derivative phi).eval w = 0) : w = 0 ∨ w = 1 ∨ w = lam := by
  rw [dphi_eval] at h
  rcases mul_eq_zero.1 h with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · rcases mul_eq_zero.1 h2 with h3 | h3
      · exact absurd h3 k_ne
      · exact Or.inl (pow_eq_zero_iff (by norm_num) |>.1 h3)
    · right; left
      have := pow_eq_zero_iff (n := 2868) (by norm_num) |>.1 h2
      linear_combination -this
  · right; right
    unfold lam
    linear_combination -h1 / 3125

lemma phi_zero : phi.eval 0 = 0 := by rw [phi_eval]; simp
lemma phi_one : phi.eval 1 = 0 := by rw [phi_eval]; simp
lemma phi_lam : phi.eval lam = 1 := by
  rw [phi_eval]; unfold k
  have := mul_ne_zero (pow_ne_zero 256 lam_ne) (pow_ne_zero 2869 one_sub_lam_ne)
  rw [one_div, mul_assoc, inv_mul_cancel₀ this]

lemma natDegree_P : P.natDegree = 20 := by
  unfold P
  rw [natDegree_pow, natDegree_sub_eq_left_of_natDegree_lt] <;> simp

lemma natDegree_phi : phi.natDegree = 3125 := by
  rw [phi_eq']
  have h1 : (1 - X : ℂ[X]).natDegree = 1 := by
    rw [natDegree_sub_eq_right_of_natDegree_lt] <;> simp
  have hne : (1 - X : ℂ[X]) ≠ 0 := by
    intro h; rw [h] at h1; simp at h1
  rw [natDegree_mul, natDegree_C_mul_X_pow _ _ k_ne, natDegree_pow, h1]
  · exact mul_ne_zero (C_ne_zero.2 k_ne) (pow_ne_zero _ X_ne_zero)
  · exact pow_ne_zero _ hne

end BelyiC2

open Polynomial OMA.S_mo_334657_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_334657_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · unfold B; rw [natDegree_comp, BelyiC2.natDegree_P, BelyiC2.natDegree_phi]
  · intro c hc
    unfold B at hc ⊢
    rw [derivative_comp, eval_mul, eval_comp] at hc
    rw [eval_comp]
    rcases mul_eq_zero.1 hc with h | h
    · rcases BelyiC2.P_crit c h with h2 | h2 <;> rw [h2]
      · exact Or.inl BelyiC2.phi_zero
      · exact Or.inr BelyiC2.phi_lam
    · rcases BelyiC2.phi_crit _ h with h2 | h2 | h2 <;> rw [h2]
      · exact Or.inl BelyiC2.phi_zero
      · exact Or.inl BelyiC2.phi_one
      · exact Or.inr BelyiC2.phi_lam
  · intro x hx
    unfold B
    rw [eval_comp, BelyiC2.P_eval, show x ^ 5 - x = 1 by linear_combination hx]
    simpa using BelyiC2.phi_one
