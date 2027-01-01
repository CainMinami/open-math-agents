-- corrects: mo-120381
import Mathlib

/-!
For each positive number of active gates up to N, number just those gates.
External inputs retain their names and may be unused. Each NOR takes an
unordered pair with repetition, including arbitrary feedback and self-loops.
Identify wirings under simultaneous renaming of gates and their output wires.
No functional simplification or designated circuit output is imposed.

https://mathoverflow.net/questions/120381
-/

namespace OMA.S_mo_120381_c2

abbrev Wiring (M k : ℕ) := Fin k → Sym2 (Fin M ⊕ Fin k)

def Renaming {M k : ℕ} (w v : Wiring M k) : Prop :=
  ∃ σ : Equiv.Perm (Fin k), ∀ i, v (σ i) = Sym2.map (Sum.map id σ) (w i)

def Circuits (N M : ℕ) := Σ i : Fin N, Quot (@Renaming M (i.val + 1))

theorem main : ∀ N M : ℕ, Nat.card (Circuits N M) ≤
    ∑ i : Fin N, Nat.choose (M + (i.val + 1) + 1) 2 ^ (i.val + 1) := by sorry

end OMA.S_mo_120381_c2
