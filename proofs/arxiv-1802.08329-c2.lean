import OMAStatements.S_arxiv_1802_08329_c2
import Mathlib

namespace WB00P_1802_08329

open MvPolynomial OMA.S_arxiv_1802_08329_c2

lemma aeval_monomial' {K : Type} [Field K] (a b : K) (m : Fin 2 →₀ ℕ) (c : K) :
    aeval (fun i : Fin 2 => if i = 0 then C a * X 0 else C b * X 1) (monomial m c) =
      monomial m (c * (a ^ m 0 * b ^ m 1)) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Fin.isValue, if_true, one_ne_zero, if_false, mul_pow, ← map_pow]
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [algebraMap_eq, map_mul]
  ring

lemma coeff_act {K : Type} [Field K] (n : ℕ) (a b : K) (p : MvPolynomial (Fin 2) K)
    (m : Fin 2 →₀ ℕ) :
    coeff m (torusAct n a b p) = (a * b)⁻¹ ^ n * (a ^ m 0 * b ^ m 1) * coeff m p := by
  unfold torusAct
  rw [coeff_C_mul]
  conv_lhs => rw [p.as_sum, map_sum]
  simp only [aeval_monomial', coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single m]
  · simp only [if_true]; ring
  · intro b' _ hb; simp [hb]
  · intro hm; simp [notMem_support_iff.mp hm]

lemma exps {K : Type} [Field K] (n : ℕ) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (hroot : ∀ j : ℕ, 1 ≤ j → j ≤ n → (a / b) ^ j ≠ 1) (u v : ℕ) (huv : u + v = 2 * n)
    (h : (a * b)⁻¹ ^ n * (a ^ u * b ^ v) = 1) : u = n ∧ v = n := by
  have h' : a ^ u * b ^ v = a ^ n * b ^ n := by
    have hne : (a * b) ^ n ≠ 0 := pow_ne_zero _ (mul_ne_zero ha hb)
    rw [inv_pow] at h
    field_simp at h
    rw [h, mul_pow]
  rcases le_or_gt n u with hu | hu
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hu
    have hv : n = v + j := by omega
    subst hv
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj; omega
    · exfalso
      apply hroot j hj (by omega)
      have : a ^ j = b ^ j := by
        have e : a ^ (v + j) * b ^ v * (a ^ j) = a ^ (v + j) * b ^ v * (b ^ j) := by
          linear_combination h'
        exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)) e
      rw [div_pow, this, div_self (pow_ne_zero _ hb)]
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt hu
    subst hj
    exfalso
    have hv : v = u + j + 1 + (j + 1) := by omega
    subst hv
    apply hroot (j + 1) (by omega) (by omega)
    have : b ^ (j + 1) = a ^ (j + 1) := by
      have e : a ^ u * b ^ (u + j + 1) * b ^ (j + 1) = a ^ u * b ^ (u + j + 1) * a ^ (j + 1) := by
        linear_combination h'
      exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)) e
    rw [div_pow, ← this, div_self (pow_ne_zero _ hb)]

end WB00P_1802_08329

open MvPolynomial OMA.S_arxiv_1802_08329_c2 WB00P_1802_08329

theorem OMA.solution : type_of% @OMA.S_arxiv_1802_08329_c2.main := by
  intro K _ n a b ha hb hroot p hp
  have nn0 : (Finsupp.single (0 : Fin 2) n + Finsupp.single 1 n : Fin 2 →₀ ℕ) 0 = n := by simp
  have nn1 : (Finsupp.single (0 : Fin 2) n + Finsupp.single 1 n : Fin 2 →₀ ℕ) 1 = n := by simp
  have fac : (a * b)⁻¹ ^ n * (a ^ n * b ^ n) = 1 := by
    rw [← mul_pow, ← mul_pow, inv_mul_cancel₀ (mul_ne_zero ha hb), one_pow]
  constructor
  · intro hfix
    refine ⟨coeff (Finsupp.single 0 n + Finsupp.single 1 n) p, ?_⟩
    ext m
    rw [coeff_monomial]
    split_ifs with hm
    · rw [hm]
    · by_contra hc
      have hc' : coeff m p ≠ 0 := hc
      have hdeg : m 0 + m 1 = 2 * n := by
        have := (mem_homogeneousSubmodule _ _).mp hp hc'
        rw [← this]; simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]
      have h1 := coeff_act n a b p m
      rw [hfix] at h1
      have h2 : (a * b)⁻¹ ^ n * (a ^ m 0 * b ^ m 1) = 1 := by
        have := mul_right_cancel₀ hc' (h1.symm.trans (one_mul _).symm)
        exact this
      obtain ⟨e0, e1⟩ := exps n a b ha hb hroot (m 0) (m 1) hdeg h2
      apply hm
      ext i
      fin_cases i <;> simp [e0, e1]
  · rintro ⟨c, rfl⟩
    ext m
    rw [coeff_act, coeff_monomial]
    split_ifs with hm
    · rw [← hm, nn0, nn1, fac, one_mul]
    · rw [mul_zero]
