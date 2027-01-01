-- corrects: mo-365609
import Mathlib

/-!
Penelope Benenati, MathOverflow 365609, July 14, 2020, CC BY-SA 4.0.
https://mathoverflow.net/questions/365609/distance-properties-of-the-permutations-of-a-set-of-points-in-a-euclidean-space

The source selects one maximizing permutation and compares the two conditional
means for every pair ordered by that selection. The parent required the
comparison for every maximizing permutation. The three-point disproof of the
parent can fail at a particular choice of maximizer. Here the same single
maximizer must work for all pairs, and ties allow a choice of maximizer.

The conjecture is stated in each finite dimension. The maximum distance equals
one, expressed by an upper bound and a pair attaining it. For each tested pair,
the strict comparison ensures the indices are distinct. A permutation with one
order and the permutation that swaps those two indices witness that both means
are taken over nonempty sets.
-/

namespace OMA.S_mo_365609_c2

open Finset

def tripleScore {n : ℕ} {K : Type*} [AddCommMonoid K]
    (w : Fin n → Fin n → K) (p : Equiv.Perm (Fin n)) : K :=
  ∑ i, ∑ j, ∑ k, if p i < p j ∧ p j < p k then w i j else 0

noncomputable def score {d n : ℕ} (points : Fin n → EuclideanSpace ℝ (Fin d))
    (p : Equiv.Perm (Fin n)) : ℝ :=
  tripleScore (fun i j => 1 - dist (points i) (points j)) p

def preceding {n : ℕ} (i j : Fin n) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter fun p => p i < p j

def meanBefore {n : ℕ} {K : Type*} [Field K] (value : Equiv.Perm (Fin n) → K)
    (i j : Fin n) : K :=
  (∑ p ∈ preceding i j, value p) / ((preceding i j).card : K)

def Conjecture (d : ℕ) : Prop :=
  ∀ (n : ℕ) (points : Fin n → EuclideanSpace ℝ (Fin d)),
    Function.Injective points →
    (∀ i j, dist (points i) (points j) ≤ 1) →
    (∃ i j, dist (points i) (points j) = 1) →
    ∃ p : Equiv.Perm (Fin n), (∀ q, score points q ≤ score points p) ∧
      ∀ i j, p i < p j → meanBefore (score points) j i ≤ meanBefore (score points) i j

theorem main : ∀ d, Conjecture d := by
  sorry

end OMA.S_mo_365609_c2
