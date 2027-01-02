-- corrects: oeis-a093454
import Mathlib

/-!
https://oeis.org/A093454
按 Wilson 的观察，精确列出取整前的商为整数的全部正下标。
由于 n! 为正，整数性等价于 n! 整除该段的最小公倍数。
-/

namespace OMA.S_oeis_a093454_c2

def block (n : ℕ) : Finset ℕ :=
  Finset.Icc (n * (n - 1) / 2 + 1) (n * (n + 1) / 2)

def blockLcm (n : ℕ) : ℕ := (block n).lcm id

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      (n.factorial ∣ blockLcm n ↔ n ∈ ({1, 2, 3, 4, 6} : Finset ℕ)) := by sorry

end OMA.S_oeis_a093454_c2
