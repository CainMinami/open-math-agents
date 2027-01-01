import OMAStatements.S_mo_360297_c2
import Mathlib

namespace Walsh360297

open OMA.S_mo_360297_c2 Finset

theorem one_ne_zero' : (1 : ZMod 2) ≠ 0 := by decide

theorem one_add_one' : (1 : ZMod 2) + 1 = 0 := by decide

theorem cases2 (t : ZMod 2) : t = 0 ∨ t = 1 := by revert t; decide

theorem sgn_add (a b : ZMod 2) : sgn a * sgn b = sgn (a + b) := by
  rcases cases2 a with rfl | rfl <;> rcases cases2 b with rfl | rfl <;>
    simp [sgn, one_add_one']

theorem abs_sgn (a : ZMod 2) : |sgn a| = 1 := by
  unfold sgn; split_ifs <;> simp

theorem abs_chi {n : ℕ} (x y : Fin n → ZMod 2) : |chi x y| = 1 := by
  unfold chi; rw [Finset.abs_prod]; simp [abs_sgn]

theorem sum_sgn (z : ZMod 2) : ∑ t : ZMod 2, sgn (t * z) = if z = 0 then 2 else 0 := by
  have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [hu, Finset.sum_pair one_ne_zero'.symm]
  rcases cases2 z with rfl | rfl <;> simp [sgn]; norm_num

theorem orth {n : ℕ} (y y' : Fin n → ZMod 2) :
    ∑ x, chi x y * chi x y' = if y = y' then (2 : ℝ) ^ n else 0 := by
  classical
  have h1 : ∀ x : Fin n → ZMod 2, chi x y * chi x y' = ∏ i, sgn (x i * (y i + y' i)) := by
    intro x; unfold chi; rw [← Finset.prod_mul_distrib]
    congr 1; ext i; rw [sgn_add, mul_add]
  simp only [h1]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ)
    (fun i t => sgn (t * (y i + y' i)))]
  simp only [sum_sgn]
  by_cases h : y = y'
  · subst h
    rw [if_pos rfl]
    have : ∀ i, y i + y i = 0 := fun i => CharTwo.add_self_eq_zero (y i)
    simp [this]
  · rw [if_neg h]
    have : ∃ i, y i + y' i ≠ 0 := by
      by_contra hc; push Not at hc
      apply h; ext i
      have := hc i
      have e : y' i = -y i := eq_neg_of_add_eq_zero_right this
      rw [e, ZMod.neg_eq_self_mod_two]
    obtain ⟨i, hi⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg hi])

theorem sq_of_boolean {n : ℕ} {f : (Fin n → ZMod 2) → ℝ} (hf : IsBoolean f) (y) : f y * f y = 1 := by
  rcases hf y with h | h <;> rw [h] <;> norm_num

theorem parseval {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) (hf : IsBoolean f) :
    ∑ x, fhat f x ^ 2 = 1 := by
  classical
  have hN : (2 : ℝ) ^ n ≠ 0 := by positivity
  have e : ∀ x, fhat f x ^ 2 = (1 / 2 ^ n) ^ 2 * ∑ y, ∑ y', f y * f y' * (chi x y * chi x y') := by
    intro x; unfold fhat; rw [mul_pow, sq (∑ y, chi x y * f y), Finset.sum_mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro y _; apply Finset.sum_congr rfl; intro y' _; ring
  simp only [e]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin n → ZMod 2)))
    (γ := Fin n → ZMod 2) (f := fun x y' => f _ * f y' * (chi x _ * chi x y'))]
  simp only [← Finset.mul_sum, orth, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, sq_of_boolean hf, one_mul, Finset.sum_const, Finset.card_univ]
  rw [Fintype.card_pi]
  simp only [ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

theorem abs_fhat_sub {n : ℕ} (f g : (Fin n → ZMod 2) → ℝ) (x) :
    |fhat f x - fhat g x| ≤ (1 / 2 ^ n) * ∑ y, |f y - g y| := by
  unfold fhat
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity), ← Finset.sum_sub_distrib]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  apply Finset.sum_congr rfl; intro y _
  rw [← mul_sub, abs_mul, abs_chi, one_mul]

end Walsh360297

open Walsh360297 OMA.S_mo_360297_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_360297_c2.main := by
  classical
  refine ⟨?_, ?_⟩
  · intro n f hf
    apply Real.le_sqrt_of_sq_le
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n → ZMod 2)))
      (f := fun x => |fhat f x|)
    simp only [sq_abs, parseval f hf, mul_one, Finset.card_univ] at h
    rw [Fintype.card_pi] at h
    simp only [ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    unfold W; exact_mod_cast h
  · intro n f g hf hg
    have h1 : |W f - W g| ≤ ∑ x, |fhat f x - fhat g x| := by
      unfold W; rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum fun x _ => abs_abs_sub_abs_le_abs_sub (fhat f x) (fhat g x)
    have h2 : ∑ x, |fhat f x - fhat g x| ≤ ∑ y, |f y - g y| := by
      refine (Finset.sum_le_sum fun x _ => abs_fhat_sub f g x).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi]
      simp only [ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; field_simp
    have h3 : ∑ y, |f y - g y| = ∑ y, if f y ≠ g y then (2 : ℝ) else 0 := by
      apply Finset.sum_congr rfl; intro y _
      split_ifs with h
      · rcases hf y with a | a <;> rcases hg y with b | b <;> rw [a, b] at h ⊢
        all_goals first | exact absurd rfl h | norm_num
      · push Not at h; rw [h, sub_self, abs_zero]
    rw [h3, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul] at h2
    linarith
