-- corrects: mo-409040
import Mathlib

/-!
# Finding a basis for the range of a linear function
https://mathoverflow.net/questions/409040

Write n = r + s. The two projections after the invertible row operations
are the top r and bottom s rows. The bottom block is a cokernel of A:
every linear map killing A factors uniquely through it.

For the computational question we count scalar arithmetic in exact dense
elimination. Pivot searches, permutations, assignments and copying are free.
At step k move a nonzero active pivot into position (permuting only original
columns, undoing coordinate permutations on output). Divide each trailing
pivot-row entry by the pivot, then multiply and subtract for every trailing
entry of every row below, even for a zero multiplier. Set pivot-column
entries to one and zeros by assignment. Extra columns travel with the rows
but never supply pivots. Stop when the active original block vanishes.
-/

namespace OMA.S_mo_409040_c2

/-- Forward elimination on a rows-by-cols matrix of rank r with extra
right-hand sides. Each trailing column costs one division and two
operations per lower row. -/
def forward (rows cols extra r : ℕ) : ℕ :=
  ∑ k ∈ Finset.range r, (cols - (k + 1) + extra) * (1 + 2 * (rows - (k + 1)))

/-- Full-width Gauss-Jordan on the s independent equations in n variables.
At each pivot divide all n entries and update all other rows. Negate the
free block to read off the basis with identity free coordinates. -/
def solveCost (n s : ℕ) : ℕ :=
  (∑ _k ∈ Finset.range s, n * (1 + 2 * (s - 1))) + s * (n - s)

/-- Compare reducing the transpose with reducing [A | I] and solving
the bottom equations. The strict comparison concerns this implementation,
with no claim about sparse methods or wall time. -/
theorem main :
    ∀ {m r s : ℕ} (A : (Fin m → ℝ) →ₗ[ℝ] (Fin (r + s) → ℝ))
      (E : (Fin (r + s) → ℝ) ≃ₗ[ℝ] ((Fin r → ℝ) × (Fin s → ℝ))),
      r ≤ m →
      Function.Surjective (fun x => (E (A x)).1) →
      (∀ x, (E (A x)).2 = 0) →
      let E₂ := (LinearMap.snd ℝ (Fin r → ℝ) (Fin s → ℝ)).comp E.toLinearMap
      Function.Surjective E₂ ∧ A.range = E₂.ker ∧
      (∀ (W : Type) [AddCommGroup W] [Module ℝ W]
        (T : (Fin (r + s) → ℝ) →ₗ[ℝ] W), T.comp A = 0 →
          ∃! U : (Fin s → ℝ) →ₗ[ℝ] W, U.comp E₂ = T) ∧
      let n := r + s
      let direct := forward m n 0 r
      let viaKernel := forward n m n r + solveCost n s
      viaKernel = direct + r * m + n * (r * (r - 1) + 2 * r * s) + solveCost n s ∧
      (direct < viaKernel ↔ 0 < n) := by
  sorry

end OMA.S_mo_409040_c2
