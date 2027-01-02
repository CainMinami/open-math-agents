-- corrects: oeis-a097704
import Mathlib

/-!
# OEIS A097704

原题 https://oeis.org/A097704 中的 “most” 未指定比例。这里取相对自然密度为 1
的含义，即对任意正整数 m，充分长的前缀中例外占比至多为 1/m。
302、2117 是条目列举的例子，不另设关于例外集合的猜想。
-/

namespace OMA.S_oeis_a097704_c2

/-- 正整数的约数和。每个素数幂 p^e 贡献 1 + p + … + p^e。 -/
def sigma (n : ℕ) : ℕ :=
  n.factorization.prod fun p e => ∑ i ∈ Finset.range (e + 1), p ^ i

/-- 正整数的酉约数和。每个素数幂 p^e 只能整个选取或完全不选。 -/
def usigma (n : ℕ) : ℕ :=
  n.factorization.prod fun p e => 1 + p ^ e

def InA097703 (k : ℕ) : Prop :=
  sigma (216 * k + 108) ≠ 2 * usigma (216 * k + 108)

def InA097704 (k : ℕ) : Prop :=
  InA097703 k ∧ k % 3 ≠ 1

def SatisfiesBernoulliCondition (k : ℕ) : Prop :=
  ¬ Squarefree (Nat.gcd (2 * k + 1) (bernoulli (4 * k + 2)).num.natAbs)

theorem main :
    ∀ m : ℕ, 0 < m → ∀ᶠ N in Filter.atTop,
      m * Set.ncard {k : ℕ | k < N ∧ InA097704 k ∧ ¬ SatisfiesBernoulliCondition k} ≤
        Set.ncard {k : ℕ | k < N ∧ InA097704 k} := by sorry

end OMA.S_oeis_a097704_c2
