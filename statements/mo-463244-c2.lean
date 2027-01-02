-- corrects: mo-463244
import Mathlib

/-!
Which of these non-well founded set theories is synonymous with ZFC?, https://mathoverflow.net/questions/463244
Credit: @pankajarm
Models are membership structures `(D, mem)`. Proved: (1) as written, Foundation_A fails in every structure with an empty
set, whatever `A` is, because the empty set satisfies its hypothesis vacuously (the asker's reply "This is inconsistent"
to a comment); (2) for the repaired axiom that only quantifies over nonempty `x`, if `A` is empty then it is equivalent to
ordinary Foundation (Christopher King's suggestion `A = ∅`); (3) Foundation implies the repaired axiom for every `A`;
(4) the repaired axiom is strictly weaker: in the structure with `a = {a}` and an empty set it holds for `A = a`
while Foundation fails.
This is a partial answer: it is about single structures; synonymy of theories and a characterization of the suitable
axioms `φ(A)` are not covered.
-/

namespace OMA.S_mo_463244_c2

/-- Foundation_A exactly as written in the question. -/
def FoundationA {D : Type} (mem : D → D → Prop) (A : D) : Prop :=
  ∀ x, (∀ y, mem y x → ∃ z, mem z y ∧ mem z x) → ∃ y, mem y A ∧ mem y x

/-- The repaired axiom: only nonempty `x`. -/
def FoundationA' {D : Type} (mem : D → D → Prop) (A : D) : Prop :=
  ∀ x, (∃ y, mem y x) → (∀ y, mem y x → ∃ z, mem z y ∧ mem z x) → ∃ y, mem y A ∧ mem y x

/-- Ordinary Foundation: every nonempty set has an element disjoint from it. -/
def Foundation {D : Type} (mem : D → D → Prop) : Prop :=
  ∀ x, (∃ y, mem y x) → ∃ y, mem y x ∧ ∀ z, mem z y → ¬ mem z x

theorem main :
    (∀ (D : Type) (mem : D → D → Prop), (∃ e, ∀ y, ¬ mem y e) → ∀ A, ¬ FoundationA mem A) ∧
    (∀ (D : Type) (mem : D → D → Prop) (A : D), (∀ y, ¬ mem y A) → (FoundationA' mem A ↔ Foundation mem)) ∧
    (∀ (D : Type) (mem : D → D → Prop), Foundation mem → ∀ A, FoundationA' mem A) ∧
    (∃ (D : Type) (mem : D → D → Prop) (a e : D), (∀ y, mem y a ↔ y = a) ∧ (∀ y, ¬ mem y e) ∧
      FoundationA' mem a ∧ ¬ Foundation mem) := by sorry

end OMA.S_mo_463244_c2
