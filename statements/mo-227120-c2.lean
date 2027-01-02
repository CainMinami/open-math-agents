-- corrects: mo-227120
import Mathlib

/-!
# Minimum Cartesian-product partition of a finite set of points
https://mathoverflow.net/questions/227120

Use the input points themselves as labels. Each labeling determines a
partition, so we only test whether each occupied fiber is the product
of its projections. The search cost measured here counts labeling tests,
excluding the cost of an individual test and of collecting the minimizers.
The algorithm returns all optimal families. For a Boolean table use its
true entries as the input finset.
-/

namespace OMA.S_mo_227120_c2

variable {A B : Type} [DecidableEq A] [DecidableEq B]

def block (p : Finset (A × B)) (f : ↥p → ↥p) (i : ↥p) : Finset (A × B) :=
  (p.attach.filter fun j => f j = f i).image Subtype.val

def parts (p : Finset (A × B)) (f : ↥p → ↥p) : Finset (Finset (A × B)) :=
  p.attach.image (block p f)

def labels (p : Finset (A × B)) : Finset (↥p → ↥p) := Finset.univ

def passes (p : Finset (A × B)) (f : ↥p → ↥p) : Prop :=
  ∀ r ∈ parts p f, r = r.image Prod.fst ×ˢ r.image Prod.snd

instance (p : Finset (A × B)) (f : ↥p → ↥p) : Decidable (passes p f) := by
  unfold passes
  infer_instance

def candidates (p : Finset (A × B)) :=
  ((labels p).filter (passes p)).image (parts p)

def solve (p : Finset (A × B)) : Finset (Finset (Finset (A × B))) :=
  let c := candidates p
  if h : c.Nonempty then
    c.filter fun s => s.card = (c.image Finset.card).min' (h.image _)
  else ∅

def isPartition (p : Finset (A × B)) (s : Finset (Finset (A × B))) : Prop :=
  s.biUnion id = p ∧
  (∀ r ∈ s, r.Nonempty ∧ ∃ x : Finset A, ∃ y : Finset B, r = x ×ˢ y) ∧
  ∀ r ∈ s, ∀ t ∈ s, r ≠ t → Disjoint r t

theorem main : ∀ {X Y : Type} [DecidableEq X] [DecidableEq Y] (p : Finset (X × Y)),
    (labels p).card = p.card ^ p.card ∧
    (solve p).Nonempty ∧
    ∀ s, s ∈ solve p ↔ isPartition p s ∧
      ∀ t, isPartition p t → s.card ≤ t.card := by
  sorry

end OMA.S_mo_227120_c2
