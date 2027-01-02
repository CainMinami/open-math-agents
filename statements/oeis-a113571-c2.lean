-- corrects: oeis-a113571
import Mathlib

namespace OMA.S_oeis_a113571_c2

/-!
OEIS A113571 询问，对每个正整数 n，A110545 中最后一次出现 n 的位置是否为 A001008(n)。
取 L = lcm(1,...,n)，则每个 i ∈ [1,n] 都整除 L。调和和 H(n) 通分后为
(∑ᵢ L/i) / L，同时除以最大公因数就得到既约分子 A001008(n) 和既约分母。
-/

def scaled (L n : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 n, L / i

def cancellation (n : ℕ) : ℕ :=
  Nat.gcd (scaled (Nat.lcmUpto n) n) (Nat.lcmUpto n)

def numerator (n : ℕ) : ℕ := scaled (Nat.lcmUpto n) n / cancellation n

def denominator (n : ℕ) : ℕ := Nat.lcmUpto n / cancellation n

def dividesPart (d n : ℕ) : Prop := d ∣ numerator n ∨ d ∣ denominator n

/-- 满足 A110545(d) = n 的所有正整数下标 d。 -/
def firstAt (n : ℕ) : Set ℕ :=
  {d | 0 < d ∧ 0 < n ∧ dividesPart d n ∧
    ∀ m : ℕ, 0 < m → m < n → ¬ dividesPart d m}

theorem main : ∀ n : ℕ, 0 < n → IsGreatest (firstAt n) (numerator n) := by
  sorry

end OMA.S_oeis_a113571_c2
