-- corrects: mo-283066
import Mathlib

/-!
MathOverflow 283066，Haoran Chen。
当 N < 4 时不存在满足要求的正整数。其余情形取 n = ⌊√N⌋。
两个中间区间和三个端点都只需检查至多 4⌊√(2n)⌋ + 3 个和 s。
固定 s 后，small 用整数平方根求出满足乘积限制的最大较小因子。
在第二个区间，原题的 k = s - (2n + 1)，这里也保留 k = 0 的候选。
-/
namespace OMA.S_mo_283066_c2

def HasTwoFactorPairs (N u : ℕ) : Prop :=
  ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a ≤ N ∧ b ≤ N ∧ c ≤ N ∧ d ≤ N ∧
    a * b = u ∧ c * d = u ∧ (a, b) ≠ (c, d) ∧ (a, b) ≠ (d, c)

def score (p q : ℕ) : ℕ := (p * q) * ((p - 1) * (q - 1))

def sums (n N : ℕ) : Finset ℕ :=
  Finset.Icc (if N < n * (n + 1) then 2*n else 2*n + 1)
    (2*n + 2 + 4 * Nat.sqrt (2*n))

def small (N s : ℕ) : ℕ :=
  if s*s ≤ 4*N then s / 2 else (s - (Nat.sqrt (s*s - 4*N - 1) + 1)) / 2

def largest (n N : ℕ) : ℕ :=
  (sums n N).sup fun s => score (small N s) (s - small N s)

theorem main :
    (∀ N : ℕ, N < 4 → ∀ u : ℕ, ¬ HasTwoFactorPairs N u) ∧
    ∀ n N : ℕ,
    2 ≤ n → n*n ≤ N → N ≤ n*(n+2) →
    IsGreatest {u | HasTwoFactorPairs N u} (largest n N) ∧
    ∀ p q : ℕ, 2 ≤ p → p ≤ q → p*q ≤ N →
      (IsGreatest {u | HasTwoFactorPairs N u} (score p q) ↔
        p+q ∈ sums n N ∧ p = small N (p+q) ∧ score p q = largest n N) := by
  sorry

end OMA.S_mo_283066_c2
