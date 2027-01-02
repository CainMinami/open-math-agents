-- corrects: mo-336668
import Mathlib

/-!
MathOverflow 336668, https://mathoverflow.net/questions/336668

We answer the open-ended question by giving both canonical one-sided extensions
and a simultaneous Ramsey application. The outer variable determines the continuity
convention. Even on the diagonal the two conventions can disagree.
For every finite coloring there is a monochromatic finite-sums set of bases.
Every finite part of it admits a whole finite-sums set of partners of the same
color, with uniform colors for the powers in each direction. The two power
colors are selected by the two iterated limits at the same ultrafilter.
-/

namespace OMA.S_mo_336668_c2

abbrev Beta := Ultrafilter ℕ+

def power (x y : ℕ+) : ℕ+ := x ^ (y : ℕ)

def lift₂ (f : ℕ+ → ℕ+ → ℕ+) (p q : Beta) : Beta :=
  p.bind fun x => q.map (f x)

def canonical (f : ℕ+ → ℕ+ → ℕ+) (E : Beta → Beta → Beta) : Prop :=
  (∀ x y, E (pure x) (pure y) = pure (f x y)) ∧
  (∀ q, Continuous fun p => E p q) ∧
  (∀ x : ℕ+, Continuous fun q => E (pure x) q)

def baseOuter := lift₂ power
def exponentOuter (p q : Beta) := lift₂ (flip power) q p

theorem main :
    (∀ E, canonical power E ↔ E = baseOuter) ∧
    (∀ E, canonical (flip power) (flip E) ↔ E = exponentOuter) ∧
    (∃ p, baseOuter p p ≠ exponentOuter p p) ∧
    ∃ u : Beta, ∀ (k : ℕ) (c : ℕ+ → Fin k), ∃ d i j : Fin k,
      {x | c x = d} ∈ u ∧
      {z | c z = i} ∈ baseOuter u u ∧
      {z | c z = j} ∈ exponentOuter u u ∧
      ∃ a : Stream' ℕ+, (∀ x ∈ Hindman.FS a, 1 < x ∧ c x = d) ∧
        ∀ F : Finset ℕ+, (↑F : Set ℕ+) ⊆ Hindman.FS a →
          ∃ b : Stream' ℕ+, ∀ y ∈ Hindman.FS b, 1 < y ∧ c y = d ∧
            ∀ x ∈ F, x < y ∧ c (power x y) = i ∧ c (power y x) = j := by
  sorry

end OMA.S_mo_336668_c2
