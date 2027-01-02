-- corrects: oeis-a282166
import Mathlib

/-!
# OEIS A282166

Peter Kagey 的序列取满足条件的正整数序列之和的最小值。
长度至少为二的连续子串若重复，其起始有序对也重复，故只需检查有序对。
沿用 @RoaringRagnar 的形式化及 Max Alekseyev 的闭式，按社区评审
issue 122402 将选取 m 的阈值上界修正为 n - 2。

来源 https://oeis.org/A282166 (OEIS Foundation, CC BY-SA 4.0).
-/

namespace OMA.S_oeis_a282166_c2

def pairs (w : List ℕ) : List (ℕ × ℕ) := w.zip w.tail

def valid (w : List ℕ) : Prop :=
  (∀ a ∈ w, 0 < a) ∧ (∀ p ∈ pairs w, p.1 ≠ p.2) ∧ (pairs w).Nodup

def sums (n : ℕ) : Set ℚ :=
  {s | ∃ w : List ℕ, w.length = n ∧ valid w ∧ (w.sum : ℚ) = s}

def threshold (m : ℕ) : ℚ :=
  (2 * (m : ℚ)^2 + 8 * m + 1 + 3 * (-1 : ℚ)^m) / 4

def prediction (n m : ℕ) : ℚ :=
  -3/2 + 2*(n : ℚ) + (n : ℚ)*m/2 - m*(2*(m : ℚ)^2 + 15*m + 46)/24 +
    (-1 : ℚ)^n * ((m%2 : ℕ) + 2 : ℚ)/4 + (m%2 : ℕ)*(3/8 : ℚ)

theorem main : ∀ n : ℕ, 4 ≤ n → ∀ m : ℕ,
    IsGreatest {t : ℕ | threshold t ≤ (n : ℚ) - 2} m →
    IsLeast (sums n) (prediction n m) := by
  sorry

end OMA.S_oeis_a282166_c2
