-- corrects: mo-392320
import Mathlib

/-!
https://mathoverflow.net/questions/392320

For each of at most 27 assignments of roots of f to the three distinct roots of g,
form the Lagrange interpolant of degree at most two. Test its coefficients for
rationality. Repeated values are allowed so the test also detects rational roots.
This applies in particular to the two parametrized cubics whenever g is irreducible.
-/

namespace OMA.S_mo_392320_c2

open Polynomial
open Classical in

theorem main : ∀ (f g : ℚ[X]), f.natDegree = 3 → g.natDegree = 3 →
    Irreducible g →
    (¬ Irreducible (f.map (algebraMap ℚ (AdjoinRoot g))) ↔
      ∃ σ : g.rootSet ℂ → f.rootSet ℂ,
        let P := Lagrange.interpolate Finset.univ (fun x : g.rootSet ℂ => x.val)
          (fun x => (σ x).val)
        (P.coeffs : Set ℂ) ⊆ Set.range (algebraMap ℚ ℂ)) := by sorry

end OMA.S_mo_392320_c2
