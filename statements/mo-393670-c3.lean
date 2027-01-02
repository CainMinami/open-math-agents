-- corrects: mo-393670-c2
import Mathlib

/-!
# Enumerating encircled points

Source: https://mathoverflow.net/questions/393670

A diagram consists of unlabeled dots and non-intersecting circles in the plane
or on the sphere, where circles may enclose dots and other circles. On the
sphere, an infinity move pushes any circle around the rest of the diagram to
the other side of the sphere.

The topological diagram model (`Diagram`, `Plane`, `Same`) and the canonical
compact word encoding (`pack`, `word`, `circle`, `code`, `below`,
`canonicalWord`) are reused from `mo-393670-c2`.

What was missing from `mo-393670-c2`:
1. `mo-393670-c2` provided only the canonical notation and omitted the
   enumeration and exact counts of diagrams for both the planar and spherical
   variants.
2. Allowing empty circles and repeated nested circles yields infinitely many
   diagrams for a fixed dot count `n` unless either the number of circles `m`
   is also fixed or empty and repeated nested circles are excluded.

`mo-393670-c3` keeps the unambiguous compact notation for both variants and
adds finiteness and exact counting formulas for both interpretations:
- General diagrams with `n` dots and `m` circles (matching the sample drawings
  in the source question, which include concentric nested circles): exact
  planar counts via the bivariate Euler-transform recurrence and exact
  spherical counts via Otter's centroid identity.
- Reduced diagrams with `n` dots (excluding empty circles and repeated nested
  circles, and on the sphere excluding diagrams that acquire an empty or
  repeated circle under any infinity move): exact planar and spherical counts
  for every `n`.
-/

namespace OMA.S_mo_393670_c3

inductive Diagram where
  | empty
  | dot
  | ring (inside : Diagram)
  | join (a b : Diagram)

open Diagram

inductive Plane : Diagram → Diagram → Prop where
  | refl (a) : Plane a a
  | symm {a b} : Plane a b → Plane b a
  | trans {a b c} : Plane a b → Plane b c → Plane a c
  | unit (a) : Plane (join a empty) a
  | comm (a b) : Plane (join a b) (join b a)
  | assoc (a b c) : Plane (join (join a b) c) (join a (join b c))
  | add {a b c d} : Plane a b → Plane c d → Plane (join a c) (join b d)
  | wrap {a b} : Plane a b → Plane (ring a) (ring b)

inductive Same (sphere : Bool) : Diagram → Diagram → Prop where
  | flat {a b} : Plane a b → Same sphere a b
  | infinity (a b) : sphere = true → Same sphere (join (ring a) b) (join (ring b) a)
  | symm {a b} : Same sphere a b → Same sphere b a
  | trans {a b c} : Same sphere a b → Same sphere b c → Same sphere a c

def dots : Diagram → ℕ
  | empty => 0
  | dot => 1
  | ring a => dots a
  | join a b => dots a + dots b

def rings : Diagram → ℕ
  | empty => 0
  | dot => 0
  | ring a => rings a + 1
  | join a b => rings a + rings b

def size : Diagram → ℕ
  | empty => 0
  | dot => 1
  | ring a => size a + 2
  | join a b => size a + size b

abbrev Region := Multiset (List ℕ)

def pack (xs : List (List ℕ)) : List ℕ :=
  xs.flatMap fun w => w.length :: w

def word (u : Region) : List ℕ :=
  pack (u.sort (· ≤ ·))

def circle (u : Region) : Region := {0 :: word u}

def code : Diagram → Region
  | empty => 0
  | dot => {[]}
  | ring a => circle (code a)
  | join a b => code a + code b

/-- Rootings obtained by moving the outer region inside each circle of `a`,
where `k` holds the rest of the current region. -/
def below : Diagram → Region → Finset (List ℕ)
  | empty, _ => ∅
  | dot, _ => ∅
  | ring a, k => insert (word (code a + circle k)) (below a (circle k))
  | join a b, k => below a (code b + k) ∪ below b (code a + k)

def canonicalWord (sphere : Bool) (a : Diagram) : List ℕ :=
  if sphere then
    (insert (word (code a)) (below a 0)).min' (Finset.insert_nonempty _ _)
  else word (code a)

/-- A planar diagram has no empty circles and no repeated nested circles. -/
def PlanarReduced : Diagram → Prop
  | empty => True
  | dot => True
  | ring a => PlanarReduced a ∧ ¬ Plane a empty ∧ ¬ ∃ b, Plane a (ring b)
  | join a b => PlanarReduced a ∧ PlanarReduced b

/-- A spherical diagram has no empty circles and no repeated nested circles
in any spherical projection (under all infinity moves). -/
def SphericalReduced (a : Diagram) : Prop :=
  ∀ b, Same true a b → PlanarReduced b

abbrev PlanarClass (n m : ℕ) :=
  Quot (fun a b : { d : Diagram // dots d = n ∧ rings d = m } => Plane a.1 b.1)

abbrev SphericalClass (n m : ℕ) :=
  Quot (fun a b : { d : Diagram // dots d = n ∧ rings d = m } => Same true a.1 b.1)

abbrev ReducedPlanarClass (n : ℕ) :=
  Quot (fun a b : { d : Diagram // PlanarReduced d ∧ dots d = n } => Plane a.1 b.1)

abbrev ReducedSphericalClass (n : ℕ) :=
  Quot (fun a b : { d : Diagram // SphericalReduced d ∧ dots d = n } => Same true a.1 b.1)

noncomputable def planarCount (n m : ℕ) : ℕ :=
  Nat.card (PlanarClass n m)

noncomputable def sphericalCount (n m : ℕ) : ℕ :=
  Nat.card (SphericalClass n m)

noncomputable def reducedPlanarCount (n : ℕ) : ℕ :=
  Nat.card (ReducedPlanarClass n)

noncomputable def reducedSphericalCount (n : ℕ) : ℕ :=
  Nat.card (ReducedSphericalClass n)

/-- Compact unambiguous notation for both planar and spherical diagrams,
together with finiteness and exact counting recurrences for general diagrams
(indexed by `n` dots and `m` circles) and for reduced diagrams without empty
or repeated nested circles (indexed by `n` dots). -/
theorem main :
    (∀ (sphere : Bool) (a b : Diagram),
      (canonicalWord sphere a).length = size a ∧
      (canonicalWord sphere a = canonicalWord sphere b ↔ Same sphere a b)) ∧
    (∀ n m : ℕ, Finite (PlanarClass n m) ∧ Finite (SphericalClass n m)) ∧
    (∀ n : ℕ, planarCount n 0 = 1 ∧ sphericalCount n 0 = 1) ∧
    (∀ n m : ℕ,
      m * planarCount n m =
        ∑ k ∈ Finset.Icc 1 m,
          ∑ b ∈ Finset.range (m / k),
            ∑ a ∈ Finset.range (n / k + 1),
              (b + 1) * planarCount a b * planarCount (n - k * a) (m - k * (b + 1))) ∧
    (∀ n k : ℕ,
      2 * sphericalCount n (k + 1) +
        ∑ n1 ∈ Finset.range (n + 1), ∑ m1 ∈ Finset.range (k + 1),
          planarCount n1 m1 * planarCount (n - n1) (k - m1) =
        2 * planarCount n (k + 1) +
          if 2 ∣ n ∧ 2 ∣ k then planarCount (n / 2) (k / 2) else 0) ∧
    (∀ n : ℕ, Finite (ReducedPlanarClass n) ∧ Finite (ReducedSphericalClass n)) ∧
    (reducedPlanarCount 0 = 1 ∧ reducedSphericalCount 0 = 1) ∧
    (∀ n : ℕ, 1 ≤ n →
      2 ∣ reducedPlanarCount n ∧
      n * (reducedPlanarCount n / 2) =
        ∑ k ∈ Finset.Icc 1 n, reducedPlanarCount (n - k) +
        ∑ w ∈ Finset.Ico 1 n, ∑ k ∈ Finset.Icc 1 (n / w),
          w * (reducedPlanarCount w / 2) * reducedPlanarCount (n - k * w) ∧
      reducedSphericalCount n +
        ∑ i ∈ Finset.Ico 1 n,
          (reducedPlanarCount i / 2) * (reducedPlanarCount (n - i) / 2) =
        reducedPlanarCount n / 2) := by
  sorry

end OMA.S_mo_393670_c3
