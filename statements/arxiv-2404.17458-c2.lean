-- corrects: arxiv-2404.17458
import Mathlib

/-!
Penner's form descends to a non-degenerate form in shear coordinates, https://arxiv.org/abs/2404.17458
Credit: @pankajarm
A triangulation of a closed surface is modelled as in the parent: `edge : F × Fin 3 ≃ E × Bool` lists the two
occurrences of each edge among the oriented faces. `faceForm a b` is Penner's pulled-back Weil-Petersson form
ω̃_P on decorated coordinates a, b : E → ℝ (Lam, Theorem 3.1) and `shear a` is the map h (log cross ratios).
`main` proves that ω̃_P is alternating, depends on a only through h(a), and that h(a) ≠ 0 gives some b with
ω̃_P(a, b) ≠ 0: so ω_P is a well-defined symplectic form on W^ℝ = h(ℝ^E) ≅ T Teich(S_{g,n}).
Background result: Lam's Conjecture B, non-degeneracy of ω_P restricted to the circle-pattern space W_X^ℝ, is
not covered.
-/

namespace OMA.S_arxiv_2404_17458_c2

/-- The map h: in each oriented incident face, the preceding edge minus the following edge. -/
def shear {F E : Type} (edge : F × Fin 3 ≃ E × Bool) (a : E → ℝ) (e : E) : ℝ :=
  ∑ side : Bool,
    let p := edge.symm (e, side)
    a (edge (p.1, p.2 + 2)).1 - a (edge (p.1, p.2 + 1)).1

/-- Penner's form `-2 ∑_{ijk} (a_ij (b_jk - b_ki) + a_jk (b_ki - b_ij) + a_ki (b_ij - b_jk))`. -/
def faceForm {F E : Type} [Fintype F] (edge : F × Fin 3 ≃ E × Bool) (a b : E → ℝ) : ℝ :=
  -2 * ∑ f : F, ∑ j : Fin 3,
    a (edge (f, j)).1 * (b (edge (f, j + 1)).1 - b (edge (f, j + 2)).1)

theorem main : ∀ (F E : Type) [Fintype F] [Fintype E] (edge : F × Fin 3 ≃ E × Bool),
    (∀ a b : E → ℝ, faceForm edge a b = -faceForm edge b a) ∧
    (∀ a a' b : E → ℝ, shear edge a = shear edge a' → faceForm edge a b = faceForm edge a' b) ∧
    (∀ a : E → ℝ, shear edge a ≠ 0 → ∃ b : E → ℝ, faceForm edge a b ≠ 0) := by
  sorry

end OMA.S_arxiv_2404_17458_c2
