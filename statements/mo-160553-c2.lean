-- corrects: mo-160553
import Mathlib

/-!
# Existence of an infinite pseudointersection for countable SFIP families (ℵ₀ < 𝔭)

Source: https://mathoverflow.net/questions/160553
Credit: @Kay0k1, @yhay81

The post asks for applications and properties of generic reals (such as Mathias reals,
which add infinite pseudointersections to families with the strong finite intersection
property, separating cardinal characteristics of the continuum such as `𝔭`).

The parent statement `mo-160553` assumed the strictly increasing sequence `r : ℕ → ℕ`
already existed with `∀ i, ∃ N, ∀ n ≥ N, r n ∈ A i`, reducing `main` to a tautology
without constructing a pseudointersection. This corrected edition `mo-160553-c2` states
the genuine existence theorem for countable families with the strong finite intersection
property (`ℵ₀ < 𝔭`): every countable family `A : ℕ → Set ℕ` whose finite intersections
are all infinite admits an infinite pseudointersection `P : Set ℕ` (witnessed by a
strictly increasing sequence `r : ℕ → ℕ`).

`main` states that for every `A : ℕ → Set ℕ` with the strong finite intersection
property (`∀ F : Finset ℕ, (⋂ i ∈ F, A i).Infinite`), there exists a strictly increasing
`r : ℕ → ℕ` whose range is infinite and almost contained in every `A i`.

Not covered: uncountable families, Mathias forcing, or relative consistency results
separating cardinal characteristics of the continuum.
-/

namespace OMA.S_mo_160553_c2

theorem main :
    ∀ (A : ℕ → Set ℕ),
      (∀ F : Finset ℕ, (⋂ i ∈ F, A i).Infinite) →
      ∃ r : ℕ → ℕ, StrictMono r ∧ (Set.range r).Infinite ∧
        ∀ i : ℕ, (Set.range r \ A i).Finite := by
  sorry

end OMA.S_mo_160553_c2
