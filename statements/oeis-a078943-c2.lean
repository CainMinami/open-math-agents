-- corrects: oeis-a078943
import Mathlib

/-!
OEIS A078943 与 A356080（Peter Munn 的前瞻猜想）。
https://oeis.org/A078943
https://oeis.org/A356080

用下标 0 表示首项。每阶段只追加到最小缺失值为止，前瞻部分不计入路线长度。
前瞻可在首次超过原有最大值时截断，因此可以要求其终点也是整个扩展的最大值。
最后将下标与数值都平移一位，得到 A078943 所问的正整数排列。
-/

namespace OMA.S_oeis_a078943_c2

def Walk (p : List ℕ) : Prop :=
  p.Nodup ∧ ∀ (i : ℕ) (h : i + 1 < p.length),
    p[i + 1] = p[i] + (i + 1) ∨ p[i] = p[i + 1] + (i + 1)

def RecordEnd (p : List ℕ) : Prop :=
  ∀ z ∈ p, z ≤ p.getLastD 0

def Suitable (p : List ℕ) (m : ℕ) (r : List ℕ) : Prop :=
  r ≠ [] ∧ Walk (p ++ r) ∧ (p ++ r).getLastD 0 = m ∧
    ∃ s : List ℕ, Walk (p ++ r ++ s) ∧ RecordEnd (p ++ r ++ s) ∧
      ∀ z ∈ p ++ r, z < (p ++ r ++ s).getLastD 0

def Stage (p q : List ℕ) : Prop :=
  ∃ (m : ℕ) (r : List ℕ), IsLeast {z : ℕ | z ∉ p} m ∧ Suitable p m r ∧
    (∀ u : List ℕ, Suitable p m u →
      r.length < u.length ∨ (r.length = u.length ∧ r ≤ u)) ∧ q = p ++ r

theorem main :
    ∃ (P : ℕ → List ℕ) (a : ℕ → ℕ),
      P 0 = [0] ∧ (∀ k, Stage (P k) (P (k + 1))) ∧
      (∀ k i, ∀ h : i < (P k).length, (P k)[i] = a i) ∧
      a 0 = 0 ∧ Function.Bijective a ∧
      (∀ i, a (i + 1) = a i + (i + 1) ∨ a i = a (i + 1) + (i + 1)) ∧
      ∃ b : ℕ → ℕ, (∀ i, b (i + 1) = a i + 1) ∧ b 1 = 1 ∧
        (∀ n, 1 ≤ n → 1 ≤ b n ∧ (b (n + 1) = b n + n ∨ b n = b (n + 1) + n)) ∧
        (∀ m, 1 ≤ m → ∃! n, 1 ≤ n ∧ b n = m) := by
  sorry

end OMA.S_oeis_a078943_c2
