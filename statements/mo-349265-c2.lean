-- corrects: mo-349265
import Mathlib

/-!
MathOverflow 349265, first question. Legs are sorted to count each triple once.
A finite cycle system means a nonempty finite family as in the example:
each entry has two distinct supporting triples within the family. Equivalently
its bipartite incidence graph has minimum degree at least two, so each
component contains a cycle. Connections use only surviving triples.
-/
namespace OMA.S_mo_349265_c2

abbrev T := ℕ × ℕ × ℕ

def Valid (t : T) : Prop :=
  0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.1 ^ 2 + t.2.1 ^ 2 = t.2.2 ^ 2

def Has (t : T) (x : ℕ) : Prop :=
  x = t.1 ∨ x = t.2.1 ∨ x = t.2.2

def round : ℕ → Set T
  | 0 => {t | Valid t}
  | n + 1 => {t | t ∈ round n ∧ ∀ x, Has t x →
      ∃ s ∈ round n, s ≠ t ∧ Has s x}

def Stable (t : T) : Prop := ∀ n, t ∈ round n

def Connected (x y : ℕ) : Prop :=
  Relation.ReflTransGen (fun a b => ∃ t, Stable t ∧ Has t a ∧ Has t b) x y

def Supported (F : Set T) : Prop :=
  ∀ t ∈ F, Valid t ∧ ∀ x, Has t x → ∃ s ∈ F, s ≠ t ∧ Has s x

theorem main : ∀ x, (∃ t, Stable t ∧ Has t x) →
    ∃ F : Set T, F.Finite ∧ Supported F ∧ (∀ t ∈ F, Stable t) ∧
      ∃ t ∈ F, ∃ y, Has t y ∧ Connected x y := by sorry

end OMA.S_mo_349265_c2
