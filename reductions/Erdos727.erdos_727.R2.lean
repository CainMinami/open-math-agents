import FormalConjectures.ErdosProblems.«727»

/-!
# Central-Binomial Cancellation and Odd-Shift Reduction of Erdos Problem 727

Proves the exact central-binomial divisibility equivalence
`((n + k)!)^2 ∣ (2 * n)! ↔ (∏_{i=1}^k (n + i))^2 ∣ Nat.choose (2 * n) n`
and downward monotonicity from `k + 1` to `k`, reducing all `k ≥ 2` to `k = 2` and odd `k ≥ 3`.
-/

namespace OMA.R_Erdos727_erdos_727_R2

open Finset

/-- Central-binomial divisibility for `k = 2`: `((n + 1)(n + 2))^2 ∣ C(2n, n)` infinitely often. -/
def H1 : Prop :=
  Set.Infinite {n : ℕ | ((n + 1) * (n + 2)) ^ 2 ∣ (2 * n).choose n}

/-- Central-binomial divisibility for all odd `k ≥ 3`. -/
def H2 : Prop :=
  ∀ k ≥ 3, Odd k →
    Set.Infinite {n : ℕ | (∏ i ∈ Icc 1 k, (n + i)) ^ 2 ∣ (2 * n).choose n}

private lemma factorial_add_eq_mul_prod (n k : ℕ) :
    Nat.factorial (n + k) = Nat.factorial n * ∏ i ∈ Icc 1 k, (n + i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    rw [hIcc, prod_insert (by simp), ← Nat.add_assoc, Nat.factorial_succ, ih]
    ring

private lemma dvd_central_iff (n k : ℕ) :
    (Nat.factorial (n + k)) ^ 2 ∣ Nat.factorial (2 * n) ↔
      (∏ i ∈ Icc 1 k, (n + i)) ^ 2 ∣ (2 * n).choose n := by
  have h2n : Nat.factorial (2 * n) = (Nat.factorial n) ^ 2 * (2 * n).choose n := by
    have hc := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    have hsub : 2 * n - n = n := by omega
    rw [hsub] at hc
    linarith [hc]
  rw [factorial_add_eq_mul_prod, mul_pow, h2n]
  exact Nat.mul_dvd_mul_iff_left (pow_pos (Nat.factorial_pos n) 2)

private lemma prod_Icc_two (n : ℕ) :
    (∏ i ∈ Icc 1 2, (n + i)) = (n + 1) * (n + 2) := by
  have hIcc : Icc 1 2 = {1, 2} := by
    ext x
    simp only [mem_Icc, mem_insert, mem_singleton]
    omega
  rw [hIcc, prod_pair (by decide)]

theorem main : H1 → H2 → type_of% @Erdos727.erdos_727 := by
  intro h1 h2 k hk
  have hset : {n : ℕ | (Nat.factorial (n + k)) ^ 2 ∣ Nat.factorial (2 * n)} =
      {n : ℕ | (∏ i ∈ Icc 1 k, (n + i)) ^ 2 ∣ (2 * n).choose n} := by
    ext n
    exact dvd_central_iff n k
  rw [hset]
  by_cases hk2 : k = 2
  · subst hk2
    dsimp only [H1] at h1
    simpa only [prod_Icc_two] using h1
  · rcases Nat.even_or_odd k with hev | hodd
    · have hodd' : Odd (k + 1) := hev.add_one
      have hinf := h2 (k + 1) (by omega) hodd'
      refine hinf.mono ?_
      intro n hn
      have hsub : Icc 1 k ⊆ Icc 1 (k + 1) := Icc_subset_Icc_right (Nat.le_succ k)
      have hdvd : (∏ i ∈ Icc 1 k, (n + i)) ∣ (∏ i ∈ Icc 1 (k + 1), (n + i)) :=
        prod_dvd_prod_of_subset _ _ _ hsub
      exact (pow_dvd_pow_of_dvd hdvd 2).trans hn
    · exact h2 k (by omega) hodd

end OMA.R_Erdos727_erdos_727_R2
