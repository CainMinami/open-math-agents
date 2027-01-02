-- corrects: mo-486195
import Mathlib

/-!
Is it ever decidable if a finite set of identities implies a non-reflexive identity?,
https://mathoverflow.net/questions/486195
Credit: @pankajarm
Identities are pairs of terms of `FreeMagma ℕ` (variables `0, 1, ...`); `S ⊨ E` means every magma
satisfying all of `S` satisfies `E`. Proves the test case from user551651's comment:
`{x = x*y, x*y = y} ⊨ x = y`, while neither identity alone implies `x = y`; and it decides
everything each single identity implies: `x = x*y ⊨ t = u` iff `t, u` have the same leftmost
variable, and `x*y = y ⊨ t = u` iff they have the same rightmost variable.
This is a partial answer: whether `S ⊨ E` is decidable in `S` for some fixed non-reflexive `E`
is not covered.
-/

namespace OMA.S_mo_486195_c2

/-- Value of a term in a magma under an assignment of the variables. -/
def eval {M : Type} [Mul M] (v : ℕ → M) (t : FreeMagma ℕ) : M := FreeMagma.lift v t

/-- A magma satisfies the identity `e.1 = e.2`. -/
def Sat (M : Type) [Mul M] (e : FreeMagma ℕ × FreeMagma ℕ) : Prop :=
  ∀ v : ℕ → M, eval v e.1 = eval v e.2

/-- The set of identities `S` implies the identity `E`. -/
def Implies (S : Set (FreeMagma ℕ × FreeMagma ℕ)) (E : FreeMagma ℕ × FreeMagma ℕ) : Prop :=
  ∀ (M : Type) [Mul M], (∀ e ∈ S, Sat M e) → Sat M E

/-- The leftmost variable of a term. -/
def leftmost : FreeMagma ℕ → ℕ
  | .of a => a
  | .mul t _ => leftmost t

/-- The rightmost variable of a term. -/
def rightmost : FreeMagma ℕ → ℕ
  | .of a => a
  | .mul _ u => rightmost u

theorem main :
    let x : FreeMagma ℕ := FreeMagma.of 0
    let y : FreeMagma ℕ := FreeMagma.of 1
    Implies {(x, x * y), (x * y, y)} (x, y) ∧
    ¬ Implies {(x, x * y)} (x, y) ∧ ¬ Implies {(x * y, y)} (x, y) ∧
    (∀ t u : FreeMagma ℕ, Implies {(x, x * y)} (t, u) ↔ leftmost t = leftmost u) ∧
    (∀ t u : FreeMagma ℕ, Implies {(x * y, y)} (t, u) ↔ rightmost t = rightmost u) := by sorry

end OMA.S_mo_486195_c2
