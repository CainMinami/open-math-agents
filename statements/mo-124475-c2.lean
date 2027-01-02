-- corrects: mo-124475
import Mathlib

/-!
# Pollak rotations for rooted graphs
https://mathoverflow.net/questions/124475/what-is-the-graphical-version-of-the-circle-parking-story

Use a common circular dial for all nonsink preferences. The possible blank labels
are the reduced Laplacian translations modulo the circumference. Label r means
that rotating back by r gives a successful priority firing run. The bijection
gives the same number of inputs for each blank, with zero exactly the ordinary
parking event. On the complete graph these labels are precisely simultaneous
rotations on n+1 spots (the blank is displaced from the distinguished spot by r).
This gives a translation using the original graph, without requiring a cone.
-/

namespace OMA.S_mo_124475_c2
open Finset Matrix
abbrev V (n : ℕ) := Fin n → ℤ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
variable {n : ℕ}

def chips (S : Finset (Fin n)) : V n := fun i => if i ∈ S then 1 else 0

/-- On S this is the number of edges to already fired vertices, including the sink. -/
def cut (L : Mat n) (S : Finset (Fin n)) : V n := L.mulVec (chips S)

/-- Reduced Laplacian encoding a connected undirected multigraph. The diagonal
is the degree, minus each off-diagonal entry is the edge multiplicity and the
row sum counts edges to the sink. Connectivity is the nonempty cut condition. -/
def Rooted (L : Mat n) : Prop :=
  (∀ i j, L i j = L j i) ∧ (∀ i j, i ≠ j → L i j ≤ 0) ∧
  (∀ i, 0 ≤ ∑ j, L i j) ∧
  ∀ S : Finset (Fin n), S.Nonempty → ∃ i ∈ S, 0 < cut L S i

/-- The sink fires first. From remaining cars S, fire the least eligible one.
The threshold is exactly instability of degree - 1 - p after earlier firings. -/
inductive Fires (L : Mat n) (p : V n) : Finset (Fin n) → Prop
  | done : Fires L p ∅
  | step {S : Finset (Fin n)} (i : Fin n) (hi : i ∈ S)
      (ready : p i < cut L S i)
      (first : ∀ j ∈ S, p j < cut L S j → i ≤ j)
      (rest : Fires L p (S.erase i)) : Fires L p S

def Parking (L : Mat n) (p : V n) : Prop := 0 ≤ p ∧ Fires L p univ

def Dial (m : ℤ) (a : V n) : Prop := ∀ i, 0 ≤ a i ∧ a i < m

def wrap (m : ℤ) (a : V n) : V n := fun i => a i % m

def Rotation (L : Mat n) (m : ℤ) (r : V n) : Prop :=
  ∃ x, r = wrap m (L.mulVec x)

def Circle (L : Mat n) (m : ℤ) : Prop :=
  0 < m ∧ (∀ i, L i i < m) ∧
  Set.BijOn (fun t : V n × V n => wrap m (t.1 + t.2))
    {t | Parking L t.1 ∧ Rotation L m t.2} {a | Dial m a} ∧
  ∀ a, Dial m a → (Parking L a ↔
    ∀ r, Rotation L m r → Parking L (wrap m (a - r)) → r = 0)

def complete (n : ℕ) : Mat n := Matrix.of fun i j => if i = j then (n : ℤ) else -1

theorem main :
    (∀ (n : ℕ) (L : Mat n), Rooted L → ∃ m, Circle L m) ∧
    (∀ n : ℕ, Circle (complete n) (n + 1) ∧
      ∀ r, Rotation (complete n) (n + 1) r ↔
        ∃ k : ℤ, 0 ≤ k ∧ k < (n : ℤ) + 1 ∧ ∀ i, r i = k) := by sorry

end OMA.S_mo_124475_c2
