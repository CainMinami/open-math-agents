-- corrects: mo-259485
import Mathlib

/-!
# Minimum k-Union
Source: https://mathoverflow.net/questions/259485

Finite sets are encoded by natural-number labels. Sort the distinct input sets
by size and take the first k for a k-approximation. For the threshold problem
a certificate is a subset of the input universe (one bit per element).
Checking it only requires counting its bits and scanning the family for
contained sets. For hardness, a graph is given by its distinct two-element
edges. The Clique reduction keeps this list and changes only the thresholds.
These are combinatorial guarantees, without a machine model of running time.
-/

namespace OMA.S_mo_259485_c2
open Finset

def cover (T : Finset (Finset ℕ)) : Finset ℕ := T.biUnion id

def feasible (F : Finset (Finset ℕ)) (k b : ℕ) : Prop :=
  ∃ T ⊆ F, T.card = k ∧ (cover T).card ≤ b

def checkCover (F : Finset (Finset ℕ)) (k b : ℕ) (W : Finset ℕ) : Bool :=
  decide (W.card ≤ b ∧ k ≤ (F.filter (fun s => s ⊆ W)).card)

def smallFirst (L : List (Finset ℕ)) (k : ℕ) : Finset (Finset ℕ) :=
  ((L.insertionSort (fun s t => s.card ≤ t.card)).take k).toFinset

theorem main :
    (∀ (L : List (Finset ℕ)) (k : ℕ), L.Nodup → k ≤ L.length →
      smallFirst L k ⊆ L.toFinset ∧ (smallFirst L k).card = k ∧
      ∀ T ⊆ L.toFinset, T.card = k →
        (cover (smallFirst L k)).card ≤ k * (cover T).card) ∧
    (∀ F k b, feasible F k b ↔
      ∃ W ⊆ cover F, checkCover F k b W = true) ∧
    (∀ (E : Finset (Finset ℕ)) (r : ℕ), 2 ≤ r → (∀ e ∈ E, e.card = 2) →
      ((∃ V : Finset ℕ, V.card = r ∧ powersetCard 2 V ⊆ E) ↔
        feasible E (r.choose 2) r)) := by sorry

end OMA.S_mo_259485_c2
