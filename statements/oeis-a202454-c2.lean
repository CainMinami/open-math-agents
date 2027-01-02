-- corrects: oeis-a202454
import Mathlib

/-!
# OEIS A202454: Asymptotics for binary arrays with ordered three-bit windows

Source: https://oeis.org/A202454
Adapted from @romechenko's statement (Apache-2.0).
The exact constant from @bufoproover's proof is required here together
with the seven decimal places given by Vaclav Kotesovec.

Read each three-bit window left to right or top to bottom. Its binary
value must be nondecreasing as its starting position moves along a row
or column. The source specifies the multiplicative constant numerically.
-/

namespace OMA.S_oeis_a202454_c2

def windowValue (a b c : Bool) : ℕ :=
  4 * a.toNat + 2 * b.toNat + c.toNat

def Ordered {m : ℕ} (a : Fin m → Fin m → Bool) : Prop :=
  ∀ (i j k l : Fin m), j.val = i.val + 1 → k.val = j.val + 1 →
    l.val = k.val + 1 → ∀ r : Fin m,
      windowValue (a r i) (a r j) (a r k) ≤ windowValue (a r j) (a r k) (a r l) ∧
      windowValue (a i r) (a j r) (a k r) ≤ windowValue (a j r) (a k r) (a l r)

noncomputable def count (n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin (n + 2) → Fin (n + 2) → Bool)).filter Ordered).card

theorem main :
    let c : ℝ := 169 / Real.sqrt Real.pi
    95.3480396 ≤ c ∧ c < 95.3480397 ∧ Filter.Tendsto
      (fun n : ℕ => (count n : ℝ) / (c * 4 ^ n / Real.sqrt n))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a202454_c2
