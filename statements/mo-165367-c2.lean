-- corrects: mo-165367
import Mathlib

/-!
# Crossing bound implies Reidemeister move bound?
https://mathoverflow.net/questions/165367

Use plane rotation systems for single-component diagrams. Traverse the component
starting on an edge incident with infinity, directing it with infinity on its left.
The two visits at a vertex have opposite parity (smoothing there gives two closed
curves whose mutual intersection count is even). Number vertices by even visits.
The permutation gives the corresponding odd visits. The two bits give the cyclic
order of the four half-edges and the choice of overpass. Faces are the orbits of
edge reversal followed by counterclockwise rotation. Euler's sphere condition is
imposed and the face on the right of the backwards root dart is distinguished.
Thus even when the spherical map is unchanged, a different choice of infinity
need not give the same plane diagram.

A move can use a fresh root on the exterior away from its supporting disk.
In the traversal word it removes the two ends of each internal edge of an
empty monogon or bigon, or interchanges them for an empty triangle. A bigon
needs one upper and one lower strand. A triangle needs a top and a bottom
strand (excluding cyclic overcrossings). Crossing names are immaterial.
The theorem bounds the shortest reduction, retaining only witnessed moves.
The base-two expression in the question is (2K)^(2K), extended by 1 at zero.
-/

namespace OMA.S_mo_165367_c2

abbrev Raw (k : ℕ) := Equiv.Perm (Fin k) × (Fin k → Bool × Bool)
abbrev Visit (k : ℕ) := Fin k × Bool
abbrev Dart (k : ℕ) := Visit k × Bool

variable {k : ℕ}

def nextV (v : Visit k) : Visit k :=
  if v.2 then (finRotate k v.1, false) else (v.1, true)

def edge (d : Dart k) : Dart k :=
  if d.2 then (nextV d.1, false)
  else if d.1.2 then ((d.1.1, false), true)
  else (((finRotate k).symm d.1.1, true), true)

def vertex (r : Raw k) (v : Visit k) : Fin k :=
  if v.2 then r.1.symm v.1 else v.1

def mate (r : Raw k) (v : Visit k) : Visit k :=
  if v.2 then (r.1.symm v.1, false) else (r.1 v.1, true)

def turnBit (r : Raw k) (v : Visit k) : Bool :=
  xor (r.2 (vertex r v)).1 v.2

def isOver (r : Raw k) (v : Visit k) : Bool :=
  xor (r.2 (vertex r v)).2 v.2

def rotateD (r : Raw k) (d : Dart k) : Dart k :=
  (mate r d.1, if turnBit r d.1 then d.2 else !d.2)

def face (r : Raw k) (d e : Dart k) : Prop :=
  Relation.ReflTransGen (fun a b => rotateD r (edge a) = b) d e

def outside (r : Raw k) (d : Dart k) : Prop :=
  ∃ h : 0 < k, face r ((⟨0, h⟩, false), false) d

def plane (r : Raw k) : Prop :=
  k = 0 ∨ ∃ f : Dart k → Fin (k + 2), Function.Surjective f ∧
    ∀ a b, f a = f b ↔ face r a b

abbrev Diagram := Σ n : ℕ, {r : Raw n // plane r}

/-- Isomorphism of decorated plane maps. The auxiliary direction of traversal
and the root edge may change, but the outer face must be carried along. -/
def reroot (r s : Raw k) : Prop :=
  ∃ p : Equiv.Perm (Dart k), ∀ d,
    p (edge d) = edge (p d) ∧
    p (rotateD r d) = rotateD s (p d) ∧
    isOver r d.1 = isOver s (p d).1 ∧
    (outside r d ↔ outside s (p d))

def visits (k : ℕ) : List (Visit k) :=
  (List.finRange k).flatMap fun i => [(i, false), (i, true)]

def mark (r : Raw k) (name : Fin k ↪ ℕ) (v : Visit k) : ℕ × Bool × Bool :=
  (name (vertex r v), turnBit r v, isOver r v)

def startV (d : Dart k) : Visit k :=
  if d.2 then d.1 else (edge d).1

/-- The boundary traverses each selected edge exactly once and has m distinct
vertices. The cut before visit zero must be outside the local replacement. -/
def polygon (r : Raw k) (m : ℕ) (E : Finset (Visit k)) : Prop :=
  ∃ d : Dart k, ¬ outside r d ∧
    Set.BijOn startV {a | face r d a} (↑E : Set (Visit k)) ∧
    E.card = m ∧ Set.InjOn (fun a : Dart k => vertex r a.1) {a | face r d a} ∧
    (∀ v ∈ E, (nextV v).1.val ≠ 0 ∨ (nextV v).2 = true) ∧
    (m = 1 ∨ ∀ b : Bool, ∃ v ∈ E, isOver r v = b ∧ isOver r (nextV v) = b)

def rewriteVisits (E : Finset (Visit k)) (flip : Bool) : List (Visit k) :=
  (visits k).flatMap fun v =>
    if v ∈ E then (if flip then [nextV v, v] else [])
    else if (edge (v, false)).1 ∈ E then [] else [v]

def localMove (A B : Diagram) : Prop :=
  ∃ (m : ℕ) (r : Raw A.1) (s : Raw B.1) (E : Finset (Visit A.1))
      (i : Fin A.1 ↪ ℕ) (j : Fin B.1 ↪ ℕ),
    ((m = 1 ∧ A.1 = B.1 + 1) ∨ (m = 2 ∧ A.1 = B.1 + 2) ∨
      (m = 3 ∧ A.1 = B.1 ∧ 3 ≤ A.1)) ∧
    reroot A.2.val r ∧ reroot B.2.val s ∧ polygon r m E ∧
    (rewriteVisits E (decide (m = 3))).map (mark r i) =
      (visits B.1).map (mark s j)

def ReidemeisterStep (A B : Diagram) : Prop := localMove A B ∨ localMove B A

def witnessed (s : List Diagram) (A B : Diagram) : Prop :=
  ∃ l r, s = l ++ A :: B :: r

theorem main :
    ∀ (K : ℕ) (D : Diagram) (s : List Diagram),
      (D :: s).IsChain ReidemeisterStep →
      (∀ A ∈ D :: s, A.1 ≤ K) →
      (∀ A ∈ (D :: s).getLast?, A.1 = 0) →
      ∃ t : List Diagram,
        (D :: t).IsChain (fun A B => ReidemeisterStep A B ∧ witnessed (D :: s) A B) ∧
        (D :: t).getLast? = (D :: s).getLast? ∧
        (D :: t).Nodup ∧ t.length < (2 * K) ^ (2 * K) := by
  sorry

end OMA.S_mo_165367_c2
