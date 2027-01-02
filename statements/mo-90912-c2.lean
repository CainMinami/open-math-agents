-- corrects: mo-90912
import Mathlib

/-!
Every curve is a Hurwitz space in infinitely many ways, https://mathoverflow.net/questions/90912
Credit: @pankajarm
Background result on the combinatorial model of H_n (Riemann existence): degree-n covers of P¹
branched over 4 points correspond to Nielsen tuples (a,b,c,d) in S_n with abcd = 1, no entry trivial,
generating a transitive group, and components of H_n to orbits of the braid moves σ₁, σ₂, σ₃.
`main` proves: there are finitely many Nielsen tuples of each degree, each braid move is a bijection
of tuples that maps Nielsen tuples exactly onto Nielsen tuples, and a degree-2 Nielsen tuple exists.
The dictionary with covers and curves is not formalized; the question (a natural subset with finite
fibres) is not covered.
-/

namespace OMA.S_mo_90912_c2

open Equiv

/-- A 4-tuple of permutations of `Fin n` (monodromy around the 4 branch points). -/
abbrev Tup (n : ℕ) := Perm (Fin n) × Perm (Fin n) × Perm (Fin n) × Perm (Fin n)

/-- The entries of a tuple. -/
def gens {n : ℕ} (g : Tup n) : Set (Perm (Fin n)) := {g.1, g.2.1, g.2.2.1, g.2.2.2}

/-- Nielsen tuple: product one, no trivial entry, transitive generated group. -/
def IsNielsen (n : ℕ) (g : Tup n) : Prop :=
  g.1 * g.2.1 * g.2.2.1 * g.2.2.2 = 1 ∧
  (g.1 ≠ 1 ∧ g.2.1 ≠ 1 ∧ g.2.2.1 ≠ 1 ∧ g.2.2.2 ≠ 1) ∧
  ∀ x y : Fin n, ∃ h ∈ Subgroup.closure (gens g), h x = y

/-- The braid (Hurwitz) moves. -/
def σ₁ {n : ℕ} (g : Tup n) : Tup n := (g.1 * g.2.1 * g.1⁻¹, g.1, g.2.2.1, g.2.2.2)
def σ₂ {n : ℕ} (g : Tup n) : Tup n := (g.1, g.2.1 * g.2.2.1 * g.2.1⁻¹, g.2.1, g.2.2.2)
def σ₃ {n : ℕ} (g : Tup n) : Tup n := (g.1, g.2.1, g.2.2.1 * g.2.2.2 * g.2.2.1⁻¹, g.2.2.1)

theorem main :
    (∀ n : ℕ, {g : Tup n | IsNielsen n g}.Finite ∧
      Function.Bijective (σ₁ (n := n)) ∧ Function.Bijective (σ₂ (n := n)) ∧
      Function.Bijective (σ₃ (n := n)) ∧
      ∀ g : Tup n, (IsNielsen n (σ₁ g) ↔ IsNielsen n g) ∧ (IsNielsen n (σ₂ g) ↔ IsNielsen n g) ∧
        (IsNielsen n (σ₃ g) ↔ IsNielsen n g)) ∧
    ∃ g : Tup 2, IsNielsen 2 g := by sorry

end OMA.S_mo_90912_c2
