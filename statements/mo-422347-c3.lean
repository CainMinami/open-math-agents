-- corrects: mo-422347-c2
import Mathlib

/-!
# Continuous analogue of Szpilrajn's theorem for preorders

Source: https://mathoverflow.net/questions/422347

The previous statement `mo-422347-c2` asked whether every closed-graph preorder on
every nonempty topological space admits a closed-graph complete preorder extension
(which fails on uncountable products such as `ℝ → ℝ`), while omitting the `ℝ²`
example, the closed-sections continuity notion, and positive sufficient conditions
on the topological space.

Here we formalize the complete answer across both continuity notions and both the
general question and the `ℝ²` example:
1. For any complete preorder on any topological space, having closed upper and
   lower sections is equivalent to having a closed graph in `X × X`.
2. (Levin's theorem) On every second-countable, locally compact, Hausdorff space
   `X`, every closed-graph preorder admits a continuous complete preorder extension
   preserving both weak and strict comparisons.
3. For the `ℝ²` example with a continuous function `f : ℝ × ℝ → ℝ` increasing in
   both arguments and a preorder `r` satisfying conditions (1)-(3), closed upper
   and lower sections already imply a closed graph, so `r` always admits a
   continuous complete preorder extension under either continuity notion.
4. In general, closed upper and lower sections alone do not suffice even on the
   compact metrizable space `[0, 1]`.
5. Second-countability cannot be dropped from the general theorem even for compact
   Hausdorff spaces: adapting the uncountable-product construction of `mo-422347-c2`
   to `[0, 1]^ℝ` yields a closed-graph preorder with no continuous complete
   preorder extension.
-/

namespace OMA.S_mo_422347_c3

universe u

/-- A binary relation is complete (total) if every pair of elements is comparable. -/
def IsComplete {X : Type u} (r : X → X → Prop) : Prop :=
  ∀ x y : X, r x y ∨ r y x

/-- The asymmetric (strict) part of a relation: `x ≻ y` iff `x ≿ y` and `¬ (y ≿ x)`. -/
def StrictRel {X : Type u} (r : X → X → Prop) (x y : X) : Prop :=
  r x y ∧ ¬ r y x

/-- A relation `s` extends `r` if it preserves both weak and strict comparisons. -/
def Extends {X : Type u} (r s : X → X → Prop) : Prop :=
  (∀ x y : X, r x y → s x y) ∧ (∀ x y : X, StrictRel r x y → StrictRel s x y)

/-- Continuity by closed sections: all upper and lower sections `{y | r y x}` and
`{y | r x y}` are closed. -/
def HasClosedSections {X : Type u} [TopologicalSpace X] (r : X → X → Prop) : Prop :=
  ∀ x : X, IsClosed {y : X | r y x} ∧ IsClosed {y : X | r x y}

/-- Continuity by closed graph: the graph `{(x, y) | r x y}` is closed in `X × X`. -/
def HasClosedGraph {X : Type u} [TopologicalSpace X] (r : X → X → Prop) : Prop :=
  IsClosed {p : X × X | r p.1 p.2}

/-- A continuous complete preorder extending `r` (satisfying both continuity notions). -/
def IsContinuousCompleteExtension {X : Type u} [TopologicalSpace X]
    (r s : X → X → Prop) : Prop :=
  IsPreorder X s ∧ IsComplete s ∧ Extends r s ∧ HasClosedGraph s ∧ HasClosedSections s

/-- Conditions (1)-(3) for the `ℝ²` example relative to a function `f : ℝ × ℝ → ℝ`. -/
def SatisfiesExampleConditions (f : ℝ × ℝ → ℝ) (r : (ℝ × ℝ) → (ℝ × ℝ) → Prop) : Prop :=
  (∀ x y : ℝ × ℝ, y.1 ≤ x.1 → y.2 ≤ x.2 → r x y) ∧
  (∀ x y : ℝ × ℝ, f x = 0 → f y = 0 → r x y ∧ r y x) ∧
  (∀ x y : ℝ × ℝ, 0 ≤ f x → f y ≤ 0 →
    r x y ∧ ((0 < f x ∨ f y < 0) → StrictRel r x y))

theorem main :
    (∀ (X : Type u) [TopologicalSpace X] (s : X → X → Prop),
      IsPreorder X s → IsComplete s → (HasClosedSections s ↔ HasClosedGraph s)) ∧
    (∀ (X : Type u) [TopologicalSpace X] [LocallyCompactSpace X]
      [SecondCountableTopology X] [T2Space X] (r : X → X → Prop),
      IsPreorder X r → HasClosedGraph r → ∃ s, IsContinuousCompleteExtension r s) ∧
    (∀ (f : ℝ × ℝ → ℝ), Continuous f →
      (∀ x y : ℝ × ℝ, y.1 ≤ x.1 → y.2 ≤ x.2 → f y ≤ f x) →
      ∀ (r : (ℝ × ℝ) → (ℝ × ℝ) → Prop),
        IsPreorder (ℝ × ℝ) r → SatisfiesExampleConditions f r → HasClosedSections r →
        HasClosedGraph r ∧ ∃ s, IsContinuousCompleteExtension r s) ∧
    (∃ r : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → Prop,
      IsPreorder (Set.Icc (0 : ℝ) 1) r ∧ HasClosedSections r ∧
      ¬ ∃ s, IsContinuousCompleteExtension r s) ∧
    (∃ r : (ℝ → Set.Icc (0 : ℝ) 1) → (ℝ → Set.Icc (0 : ℝ) 1) → Prop,
      IsPreorder (ℝ → Set.Icc (0 : ℝ) 1) r ∧ HasClosedGraph r ∧
      ¬ ∃ s, IsContinuousCompleteExtension r s) := by
  sorry

end OMA.S_mo_422347_c3
