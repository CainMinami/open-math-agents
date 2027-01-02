import OMAStatements.S_mo_358502_c2
import Mathlib

/-!
Proof: `2^(n+2) ∣ 3^(2^n) - 1` by induction (`3^(2^(n+1)) - 1 = (3^(2^n) - 1)(3^(2^n) + 1)`).
Writing `3^(2^n) - 1 = 2^(n+2) m`, the radical is submultiplicative and `rad x ≤ x`, so
`rad(1 · b · c) ≤ 2 · m · 3 < 2^(n+2) m + 1 = c`.
-/

namespace W8MO358502

open OMA.S_mo_358502_c2

lemma rad_mul_le (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) : rad (x * y) ≤ rad x * rad y := by
  unfold rad
  rw [Nat.primeFactors_mul hx hy]
  have h := Finset.prod_union_inter (s₁ := x.primeFactors) (s₂ := y.primeFactors) (f := fun p => p)
  have hpos : 0 < ∏ p ∈ x.primeFactors ∩ y.primeFactors, p :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos)
  calc ∏ p ∈ x.primeFactors ∪ y.primeFactors, p
      ≤ (∏ p ∈ x.primeFactors ∪ y.primeFactors, p) * ∏ p ∈ x.primeFactors ∩ y.primeFactors, p :=
        Nat.le_mul_of_pos_right _ hpos
    _ = _ := h

lemma rad_le (x : ℕ) (hx : x ≠ 0) : rad x ≤ x :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hx) (Nat.prod_primeFactors_dvd x)

lemma rad_prime_pow (p k : ℕ) (hp : p.Prime) (hk : k ≠ 0) : rad (p ^ k) = p := by
  unfold rad
  rw [Nat.primeFactors_prime_pow hk hp, Finset.prod_singleton]

lemma two_pow_dvd (n : ℕ) : 2 ^ (n + 3) ∣ 3 ^ 2 ^ (n + 1) - 1 := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have e : 3 ^ 2 ^ (k + 1 + 1) - 1 = (3 ^ 2 ^ (k + 1) - 1) * (3 ^ 2 ^ (k + 1) + 1) := by
      have h1 : 1 ≤ 3 ^ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
      have : 3 ^ 2 ^ (k + 1 + 1) = 3 ^ 2 ^ (k + 1) * 3 ^ 2 ^ (k + 1) := by
        rw [pow_succ 2 (k + 1), pow_mul, sq]
      rw [this]
      zify [h1, Nat.one_le_pow _ _ (by norm_num : 0 < 3), Nat.mul_le_mul h1 h1]
      ring
    rw [e, pow_succ]
    apply Nat.mul_dvd_mul ih
    have : Odd (3 ^ 2 ^ (k + 1)) := Odd.pow (by decide)
    exact (this.add_one).two_dvd

lemma good (n : ℕ) (hn : 1 ≤ n) : IsGood 1 (3 ^ 2 ^ n - 1) (3 ^ 2 ^ n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨m, hm⟩ := two_pow_dvd k
  have hc : 9 ≤ 3 ^ 2 ^ (k + 1) := by
    calc 9 = 3 ^ 2 ^ 1 := by norm_num
      _ ≤ 3 ^ 2 ^ (k + 1) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h8 : 8 ≤ 2 ^ (k + 3) := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
    omega
  refine ⟨⟨by norm_num, ?_, by omega, Nat.coprime_one_left _⟩, ?_⟩
  · omega
  rw [one_mul, hm]
  have h2 : 2 ^ (k + 3) ≠ 0 := by positivity
  have h3 : 3 ^ 2 ^ (k + 1) ≠ 0 := by positivity
  calc rad (2 ^ (k + 3) * m * 3 ^ 2 ^ (k + 1))
      ≤ rad (2 ^ (k + 3) * m) * rad (3 ^ 2 ^ (k + 1)) := rad_mul_le _ _ (by positivity) h3
    _ ≤ (rad (2 ^ (k + 3)) * rad m) * rad (3 ^ 2 ^ (k + 1)) :=
        Nat.mul_le_mul_right _ (rad_mul_le _ _ h2 hm0)
    _ ≤ (2 * m) * 3 := by
        rw [rad_prime_pow 2 _ Nat.prime_two (by omega),
          rad_prime_pow 3 _ Nat.prime_three (by positivity)]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (rad_le m hm0))
    _ < 3 ^ 2 ^ (k + 1) := by
        have : 8 * m ≤ 2 ^ (k + 3) * m := Nat.mul_le_mul_right _ h8
        omega

end W8MO358502

open OMA.S_mo_358502_c2 W8MO358502 in
theorem OMA.solution : type_of% @OMA.S_mo_358502_c2.main := by
  refine ⟨good, fun N => ⟨3 ^ 2 ^ (N + 1), ?_, _, good (N + 1) (by omega)⟩⟩
  calc N < 2 ^ (N + 1) := Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
    _ < 3 ^ 2 ^ (N + 1) := Nat.lt_pow_self (by norm_num)
