-- corrects: oeis-a369686
import Mathlib

namespace OMA.S_oeis_a369686_c2

/-!
A359804 is indexed from 1. Store its prefix newest first.
A nondivisor need not be prime, since
a composite can fail to divide even if its factors divide. We therefore
test primality explicitly. A prime divisor of the product plus one
guarantees success. At most the prefix length many multiples are used.
-/

def scan (test : ℕ → Bool) (k : ℕ) : ℕ → ℕ
  | 0 => k
  | r + 1 => if test k then k else scan test (k + 1) r

def extend (xs : List ℕ) : List ℕ :=
  let m := xs[0]! * xs[1]!
  let p := scan (fun d => m % d != 0 && decide (Nat.Prime d)) 2 m
  let k := scan (fun i => !(xs.contains (i * p))) 1 xs.length
  (k * p) :: xs

def prefixRev : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | 2 => [2, 1]
  | n + 3 => extend (prefixRev (n + 2))

def a359804 (n : ℕ) := (prefixRev n).headD 0

def prefixLCM (n : ℕ) := (prefixRev n).foldr Nat.lcm 1

def a369686 (n : ℕ) := prefixLCM n / prefixLCM (n - 1)

noncomputable def a014963 (x : ℕ) : ℕ := by
  classical
  exact if IsPrimePow x then x.minFac else 1

def propertyS : Prop :=
  ∀ n : ℕ, 1 ≤ n → a369686 n = a014963 (a359804 n)

theorem main : a359804 31 = 26 ∧ a359804 42 = 13 ∧
    a369686 31 = 13 ∧ ¬ propertyS := by sorry

end OMA.S_oeis_a369686_c2
