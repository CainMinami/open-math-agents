-- corrects: mo-331279
import Mathlib

/-!
MathOverflow 331279. Store the east-step heights in reverse order.
The algorithm returns all minimizing shapes, including ties. A subproblem
keeps a frontier of shapes distinguished by their counts at smaller caps.
Strict improvement at the full cap survives every legal extension.
At the outermost step only the full cap matters.
-/
namespace OMA.S_mo_331279_c2

def shape (k a s : ℕ) (x : List ℕ) : Prop :=
  x.length = k ∧ (a :: x).IsChain (· ≥ ·) ∧ x.sum = s

noncomputable def paths (a : ℕ) (x : List ℕ) : ℕ :=
  {y : List ℕ | (a :: y).IsChain (· ≥ ·) ∧ List.Forall₂ (· ≤ ·) y x}.ncard

/-- Counts indexed by a cap on the largest step of the lower path. -/
def profile : List ℕ → ℕ → ℕ
  | [], _ => 1
  | h :: x, t => ∑ i ∈ Finset.range (min h t + 1), profile x i

/-- Discard a shape only if another improves the full count and
does at least as well at every cap from b through a. -/
def prune (a b : ℕ) (S : Finset (List ℕ)) : Finset (List ℕ) :=
  S.filter fun x => ¬ ∃ y ∈ S, profile y a < profile x a ∧
    ∀ i ∈ Finset.Icc b a, profile y i ≤ profile x i

def frontier : ℕ → ℕ → ℕ → ℕ → Finset (List ℕ)
  | 0, _, s, _ => if s = 0 then {[]} else ∅
  | k + 1, a, s, b => prune a b <|
      (Finset.range (min a s + 1)).biUnion fun h =>
        (frontier k h (s - h) 0).image (List.cons h)

def optimalShapes (k a n : ℕ) := frontier k a (n - a) a

theorem main : ∀ k a n : ℕ, a < n →
    ((optimalShapes k a n).Nonempty ↔ n ≤ k * a + a) ∧
    ∀ x : List ℕ, x ∈ optimalShapes k a n ↔
      shape k a (n - a) x ∧
      ∀ y, shape k a (n - a) y → paths a x ≤ paths a y := by sorry

end OMA.S_mo_331279_c2
