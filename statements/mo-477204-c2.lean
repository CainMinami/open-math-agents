-- corrects: mo-477204
import Mathlib.Init

/-!
Cross-cancellation and Euler products, https://mathoverflow.net/questions/477204
Credit: @pankajarm
Partial answer to Mats Granvik's question. For two reduced fractions the
denominator of their product is the product of denominators exactly when
both cross pairs are coprime. Applied to the absolute ratios 1/2 and 2/3,
this explains why no multiplicative sequence can match the reported
denominators at 4, 9 and 36. The three data points are taken from the post.
Neither their derivation from the q-series nor a general series formula is proved.
-/

namespace OMA.S_mo_477204_c2

def den (m n : Nat) : Nat := n / Nat.gcd m n

theorem main :
    (∀ a b c d : Nat, 0 < b → 0 < d → Nat.gcd a b = 1 → Nat.gcd c d = 1 →
      (den (a*c) (b*d) = b*d ↔ Nat.gcd a d = 1 ∧ Nat.gcd c b = 1)) ∧
    den (1*2) (2*3) = den 1 3 ∧
    ¬ ∃ D : Nat → Nat, (∀ i j, Nat.gcd i j = 1 → D (i*j) = D i * D j) ∧
      D 4 = den 1 2 ∧ D 9 = den 2 3 ∧ D 36 = den 1 3 := by sorry

end OMA.S_mo_477204_c2
