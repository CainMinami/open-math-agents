-- corrects: arxiv-2307.10852
import Mathlib

namespace OMA.S_arxiv_2307_10852_c2

open scoped Pointwise

/-! Ferroni and Higashitani, arXiv:2307.10852, Conjecture 5.7.
The Ehrhart series has coefficients L_P(k), distinct from the coefficients
of its numerator h*. Integral translation puts any lattice polytope in the
nonnegative orthant and translates its kth dilate by k times that vector.
The two coordinate blocks are arbitrary and either may be empty. -/

abbrev Lattice (B F : Type) := (B → ℕ) × (F → ℕ)

variable {B F : Type}

def embed (x : Lattice B F) : (B → ℝ) × (F → ℝ) :=
  (fun i => x.1 i, fun i => x.2 i)

def polytope (V : Set (Lattice B F)) := convexHull ℝ (embed '' V)

def points (V : Set (Lattice B F)) (k : ℕ) : Set (Lattice B F) :=
  {x | ∃ y ∈ polytope V, (k : ℝ) • y = embed x}

def sums {E : Type} [AddCommMonoid E] (V : Set E) : ℕ → Set E
  | 0 => {0}
  | n + 1 => sums V n + V

def IDP (V : Set (Lattice B F)) : Prop :=
  ∀ k, points V k ⊆ sums (points V 1) k

theorem main : ∀ (B F : Type) [Fintype B] [Fintype F] (V : Set (Lattice B F)),
    V.Nonempty → V.Finite → IDP V →
    ∀ k : ℕ, (points V k).ncard * (points V (k+2)).ncard ≤
      (points V (k+1)).ncard ^ 2 := by sorry

end OMA.S_arxiv_2307_10852_c2
