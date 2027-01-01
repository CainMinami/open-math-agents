-- corrects: mo-393640
import Mathlib

namespace OMA.S_mo_393640_c2

/-- Positive combinations of the rank-one forms of the integer columns. -/
noncomputable def form {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ)
    (w : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ k, w k * (∑ r, (V r k : ℝ) * x r)^2

/-- Cell vertex sets on the fixed lattice, before any quotient by basis changes. -/
def delaunay {n : ℕ} (q : (Fin n → ℝ) → ℝ) : Set (Set (Fin n → ℤ)) :=
  {S | ∃ c : Fin n → ℝ, S = {p : Fin n → ℤ | ∀ z : Fin n → ℤ,
    q (fun r => (p r : ℝ) - c r) ≤ q (fun r => (z r : ℝ) - c r)}}

/-- Linear forms and the second Voronoi decomposition (MathOverflow 393640).
The maximal minor bound alone gives no dimension-independent bound on the
number of second Voronoi strata met by the positive span. Already for d = n
with integer columns and the unique maximal minor equal to 2, arbitrarily
many distinct Delaunay decompositions occur. -/
theorem main : ∀ B : ℕ, ∃ n : ℕ, ∃ V : Matrix (Fin n) (Fin n) ℤ,
    V.det = 2 ∧ ∃ w : Fin B → Fin n → ℝ, (∀ i k, 0 < w i k) ∧
    Function.Injective (fun i => delaunay (form V (w i))) := by sorry

end OMA.S_mo_393640_c2
