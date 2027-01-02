import OMAStatements.S_mse_209470_c2
import Mathlib

namespace W5abc
open OMA.S_mse_209470_c2

lemma rad_pos (m : ℕ) : 1 ≤ rad m :=
  Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

lemma rad_le (x y z n : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hn : n ≠ 0) :
    rad (x ^ n * y ^ n * z ^ n) ≤ x * y * z := by
  unfold rad
  rw [← mul_pow, ← mul_pow, Nat.primeFactors_pow _ hn]
  exact Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd _)

lemma key (N : ℝ) (hN : 0 < N)
    (h : ∀ a b c : ℕ, (a, b, c) ∈ abcTriples → (c : ℝ) ≤ N * (rad (a * b * c) : ℝ) ^ (1 + (1/6 : ℝ)))
    (x y z n : ℕ) (hx : 0 < x) (hy : 0 < y) (hc : Nat.Coprime x y) (hn : 4 ≤ n)
    (he : x ^ n + y ^ n = z ^ n) :
    x ≤ z ∧ y ≤ z ∧ z ≤ ⌈N ^ 2⌉₊ ∧ n ≤ ⌈N ^ 2⌉₊ + 3 := by
  have hn0 : n ≠ 0 := by omega
  have hxn : 0 < x ^ n := by positivity
  have hyn : 0 < y ^ n := by positivity
  have hxz : x < z := lt_of_pow_lt_pow_left₀ n (Nat.zero_le _) (by omega)
  have hyz : y < z := lt_of_pow_lt_pow_left₀ n (Nat.zero_le _) (by omega)
  have hz : 2 ≤ z := by omega
  have h1 := h (x ^ n) (y ^ n) (z ^ n) ⟨hxn, hyn, hc.pow n n, he⟩
  have hr : rad (x ^ n * y ^ n * z ^ n) ≤ z ^ 3 := by
    refine (rad_le x y z n hx hy (by omega) hn0).trans ?_
    calc x * y * z ≤ z * z * z := by gcongr
      _ = z ^ 3 := by ring
  have hzR : (0 : ℝ) < z := by exact_mod_cast (by omega : 0 < z)
  have h2 : ((rad (x ^ n * y ^ n * z ^ n) : ℕ) : ℝ) ^ (1 + (1/6 : ℝ)) ≤ (z : ℝ) ^ (7/2 : ℝ) := by
    calc _ ≤ ((z : ℝ) ^ 3) ^ (1 + (1/6 : ℝ)) := by
          apply Real.rpow_le_rpow (by positivity) (by exact_mod_cast hr) (by norm_num)
      _ = _ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hzR.le]; norm_num
  have h3 : (z : ℝ) ^ n ≤ N * (z : ℝ) ^ (7/2 : ℝ) := by
    have := h1.trans (mul_le_mul_of_nonneg_left h2 hN.le)
    push_cast at this; exact this
  have h4 : (z : ℝ) ^ (2 * n) ≤ N ^ 2 * (z : ℝ) ^ 7 := by
    have h5 := pow_le_pow_left₀ (by positivity) h3 2
    have h6 : ((z : ℝ) ^ (7/2 : ℝ)) ^ 2 = (z : ℝ) ^ 7 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hzR.le, ← Real.rpow_natCast]; norm_num
    rw [mul_pow, h6, ← pow_mul, mul_comm n 2] at h5
    exact h5
  have h7 : (z : ℝ) ^ (2 * n - 7) ≤ N ^ 2 := by
    have : (z : ℝ) ^ (2 * n) = (z : ℝ) ^ (2 * n - 7) * (z : ℝ) ^ 7 := by
      rw [← pow_add]; congr 1; omega
    rw [this] at h4
    exact le_of_mul_le_mul_right h4 (by positivity)
  have h8 : z ^ (2 * n - 7) ≤ ⌈N ^ 2⌉₊ := by
    exact_mod_cast h7.trans (Nat.le_ceil _)
  refine ⟨hxz.le, hyz.le, (Nat.le_self_pow (by omega) z).trans h8, ?_⟩
  have h9 : n - 3 < 2 ^ (n - 3) := Nat.lt_two_pow_self
  have h10 : 2 ^ (n - 3) ≤ z ^ (2 * n - 7) :=
    (Nat.pow_le_pow_left hz _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  omega

end W5abc

open OMA.S_mse_209470_c2 W5abc in
theorem OMA.solution : type_of% @OMA.S_mse_209470_c2.main := by
  refine ⟨fun h => ?_, fun T F hF => ⟨fun h ε hε => ?_, fun h ε hε => ?_⟩⟩
  · obtain ⟨N, hN, h⟩ := h (1/6) (by norm_num)
    set M := ⌈N ^ 2⌉₊ + 3 with hM
    refine ((Set.finite_Iic M).prod ((Set.finite_Iic M).prod
      ((Set.finite_Iic M).prod (Set.finite_Iic M)))).subset ?_
    rintro ⟨x, y, z, n⟩ ⟨hx, hy, hc, hn, he⟩
    obtain ⟨h1, h2, h3, h4⟩ := key N hN h x y z n hx hy hc hn he
    simp only [Set.mem_prod, Set.mem_Iic]
    dsimp only at *
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · obtain ⟨N, hN, h⟩ := h ε hε
    exact ⟨N, hN, fun a b c ht => h a b c (Or.inl ht)⟩
  · obtain ⟨N, hN, h⟩ := h ε hε
    obtain ⟨B, hB⟩ := (hF.image fun t => t.2.2).bddAbove
    have hone : ∀ m : ℕ, (1 : ℝ) ≤ (rad m : ℝ) ^ (1 + ε) := fun m =>
      Real.one_le_rpow (by exact_mod_cast rad_pos m) (by linarith)
    refine ⟨N + B, by positivity, fun a b c ht => ?_⟩
    have h1 := hone (a * b * c)
    have hB0 : (0 : ℝ) ≤ B := by positivity
    rw [add_mul]
    rcases ht with ht | ht
    · have := h a b c ht
      nlinarith [mul_nonneg hB0 (zero_le_one.trans h1)]
    · have h2 : c ≤ B := hB ⟨(a, b, c), ht, rfl⟩
      have h3 : (c : ℝ) ≤ B := by exact_mod_cast h2
      nlinarith [mul_nonneg hN.le (zero_le_one.trans h1), mul_le_mul_of_nonneg_left h1 hB0]
