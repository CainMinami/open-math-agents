-- corrects: mo-496219
import Mathlib

/-!
# How to achieve the PBW property?
https://mathoverflow.net/questions/496219/how-to-achieve-the-pbw-property

A rank criterion for the homogeneous, noncommutative Gröbner interpretation.
The free algebra on a finite alphabet models the tensor algebra on a based
vector space. The surjection π presents A with arbitrary kernel I.
Rank words by length first, then by r within each length. For every initial
segment of the two-letter words, test the dimension of its image against
the number of ordered pairs in it. Only independence of ordered monomials
is needed from the proposed basis.

The conclusions give a quadratic Gröbner presentation, triangular straightening
in every degree modulo those very relations, and the ordered monomial basis.
No grading of A or restriction on the degrees of generators of I is assumed.
-/
namespace OMA.S_mo_496219_c2

abbrev W (n : ℕ) := List (Fin n)
abbrev Ordered (n : ℕ) := {w : W n // w.Pairwise (· ≤ ·)}
abbrev T (K : Type) [Field K] (n : ℕ) := FreeAlgebra K (Fin n)

variable {K A : Type} [Field K] [Ring A] [Algebra K A] {n : ℕ}

def Admissible (r : W n → ℕ) : Prop :=
  (∀ u v, List.length u = List.length v → r u = r v → u = v) ∧
  ∀ u v, List.length u = List.length v → r u < r v →
    ∀ a b : W n, r (a ++ u ++ b) < r (a ++ v ++ b)

noncomputable def word (K : Type) [Field K] (w : W n) : T K n :=
  (w.map (FreeAlgebra.ι K)).prod

noncomputable def mon (π : T K n →ₐ[K] A) (w : Ordered n) := π (word K w.val)

abbrev Pairs (r : W n → ℕ) (d : ℕ) :=
  {p : Fin n × Fin n // r [p.1, p.2] ≤ d}

abbrev SortedPairs (r : W n → ℕ) (d : ℕ) :=
  {p : Pairs r d // p.val.1 ≤ p.val.2}

def RankTest (π : T K n →ₐ[K] A) (r : W n → ℕ) : Prop :=
  ∀ d, Module.finrank K (Submodule.span K (Set.range
    (fun p : Pairs r d => π (word K [p.val.1, p.val.2])))) ≤ Nat.card (SortedPairs r d)

noncomputable def earlier (K : Type) [Field K] (r : W n → ℕ) (w : W n) :=
  Submodule.span K {z : T K n | ∃ v : Ordered n, v.val.length = w.length ∧
    r v.val < r w ∧ word K v.val = z}

def rules (π : T K n →ₐ[K] A) (r : W n → ℕ) : Set (T K n) :=
  {z | ∃ i j : Fin n, j < i ∧ ∃ t ∈ earlier K r [i,j],
    π (word K [i,j]) = π t ∧ z = word K [i,j] - t}

theorem main : ∀ (π : T K n →ₐ[K] A) (r : W n → ℕ),
    Function.Surjective π → Admissible r → LinearIndependent K (mon π) → RankTest π r →
    TwoSidedIdeal.ker π = TwoSidedIdeal.span (rules π r) ∧
    (∀ w : W n, ¬ w.Pairwise (· ≤ ·) →
      ∃ t ∈ earlier K r w, word K w - t ∈ TwoSidedIdeal.span (rules π r)) ∧
    (∃ b : Module.Basis (Ordered n) K A, ∀ w, b w = mon π w) := by sorry

end OMA.S_mo_496219_c2
