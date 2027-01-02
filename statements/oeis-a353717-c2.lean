-- corrects: oeis-a353717
import Mathlib.Init

/-!
Inverting the bit-disjoint greedy sequence, https://oeis.org/A353717
Credit: @pankajarm
N. J. A. Sloane's conditional inverse claim for A353717, using the greedy
rule in Alois P. Heinz's program. Freshness implies injectivity. Thus any
occurrence gives the unique index, and the inverse works on the range
even without the conjectural surjectivity. We characterize missing values
and prove the second inverse law under surjectivity.
-/

namespace OMA.S_oeis_a353717_c2

def legal (a : Nat → Nat) (n m : Nat) :=
  (∀ i, i < n+2 → a i ≠ m) ∧ m &&& a n = 0 ∧ m &&& a (n+1) = 0

def greedy (a : Nat → Nat) :=
  a 0 = 0 ∧ a 1 = 1 ∧ ∀ n, legal a n (a (n+2)) ∧
    ∀ m, legal a n m → a (n+2) ≤ m

noncomputable def index (a : Nat → Nat) (m : Nat) : Int := by
  classical
  exact if h : ∃ n, a n = m then ((Classical.choose h : Nat) : Int) else -1

theorem main : ∀ a : Nat → Nat, greedy a →
    (∀ i j, a i = a j → i = j) ∧
    (∀ n, index a (a n) = (n : Int)) ∧
    (∀ m, index a m = -1 ↔ ¬∃ n, a n = m) ∧
    ((∀ m, ∃ n, a n = m) → ∀ m, a (index a m).toNat = m) := by sorry

end OMA.S_oeis_a353717_c2
