-- corrects: arxiv-2002.03615
import Mathlib

/-!
# Minimal automorphisms: the Riemann sphere has none

Source: https://arxiv.org/abs/2002.03615
Credit: @pankajarm; the question (does a compact Kähler manifold with a minimal automorphism
have to be a torus) is from Serge Cantat and Olga Paris-Romaskevich.

The Riemann sphere is modelled as `OnePoint ℂ` and an automorphism as a Möbius map
`z ↦ (a z + b) / (c z + d)` with `a d - b c ≠ 0`. This is a partial answer: it proves every
such map has a fixed point, whose orbit is a single point and so not dense; hence no Möbius map
of the sphere is minimal. That automorphisms of the sphere are exactly Möbius maps is not
formalized, and higher dimensions and the general conjecture are not covered.
-/

namespace OMA.S_arxiv_2002_03615_c2

/-- The Möbius map `z ↦ (a z + b) / (c z + d)` on the Riemann sphere `OnePoint ℂ`. -/
noncomputable def mob (a b c d : ℂ) : OnePoint ℂ → OnePoint ℂ
  | OnePoint.infty => if c = 0 then OnePoint.infty else ((a / c : ℂ) : OnePoint ℂ)
  | (z : ℂ) => if c * z + d = 0 then OnePoint.infty else (((a * z + b) / (c * z + d) : ℂ) : OnePoint ℂ)

theorem main : ∀ a b c d : ℂ, a * d - b * c ≠ 0 →
    ∃ p : OnePoint ℂ, mob a b c d p = p ∧
      ¬ Dense (Set.range fun n : ℕ => (mob a b c d)^[n] p) := by
  sorry

end OMA.S_arxiv_2002_03615_c2
