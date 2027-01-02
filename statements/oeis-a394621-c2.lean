-- corrects: oeis-a394621
import Mathlib

/-!
# OEIS A394621 的奇偶分类及相邻项

Bill McEachen 在 https://oeis.org/A394621 提出三个包含关系，并观察到奇数项
模 4 余 1 以及相邻数对的现象。这里将包含关系加强为双向判据。对偶数项，
求出在 A145979 中的唯一原像，并用有限的素数及指数检验刻画可取的下标。
最后给出相邻数对的充要条件，不对其出现频率作假设。
-/

namespace OMA.S_oeis_a394621_c2

def IsTerm (k : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q ∧
    ∃ x y : ℤ, (k : ℤ) = x ^ 2 + y ^ 2 + (p : ℤ) ^ 2

def InA079739 (m : ℕ) : Prop :=
  m.Prime ∧ ∃ x y : ℕ, m = x ^ 2 + y ^ 2 + 2

def InA001481 (m : ℕ) : Prop :=
  ∃ x y : ℕ, m = x ^ 2 + y ^ 2

def A145979 (n : ℕ) : ℕ := (2 * n + 4) / Nat.gcd n 4

/-- 检验所有模 4 余 3 的素因子的指数。 -/
def EvenExponents (m : ℕ) : Prop :=
  ∀ r ∈ m.primeFactors, r % 4 = 3 → Even (padicValNat r m)

/-- 对奇下标 n，候选偶数为 2n+4。只需检查不超过其平方根的奇素数。 -/
def IndexTest (n : ℕ) : Prop :=
  ∃ p ∈ Finset.Icc 3 (Nat.sqrt (2 * n + 4)), p.Prime ∧
    (2 * n + 4 - p).Prime ∧ EvenExponents (2 * n + 4 - p ^ 2)

theorem main :
    (∀ k : ℕ, Odd k →
      (IsTerm k ↔ InA079739 (k - 2)) ∧
      (IsTerm k ↔ (k - 2).Prime ∧ InA001481 (k - 4)) ∧
      (IsTerm k ↔ k % 4 = 1 ∧ (k - 2).Prime ∧ EvenExponents (k - 4))) ∧
    (∀ k : ℕ, Even k →
      (IsTerm k ↔ ∃ n : ℕ, A145979 n = k ∧ (∀ m, A145979 m = k → m = n) ∧
        (n = 2 ∨ (Odd n ∧ IndexTest n)))) ∧
    (∀ k : ℕ, IsTerm k ∧ IsTerm (k + 1) ↔
      k = 4 ∨ ∃ n : ℕ, Odd n ∧ k = 2 * n + 3 ∧ IndexTest n ∧
        (2 * n + 1).Prime ∧ EvenExponents (2 * n - 1)) := by sorry

end OMA.S_oeis_a394621_c2
