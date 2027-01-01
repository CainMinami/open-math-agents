-- corrects: mo-391272
import Mathlib

/-!
# Ehrhart–Macdonald reciprocity with multiplicities
https://mathoverflow.net/questions/391272

For each fixed n, one interior count at dilation n+p detects the exact
multiplicity at -n for every sufficiently large prime p. We take the
Ehrhart polynomial and reciprocity law in the question as given.
Relative interior and the intrinsic dimension allow lower-dimensional polytopes.
-/
namespace OMA.S_mo_391272_c2
open Polynomial

noncomputable def latticeCount {d : ℕ} (S : Set (Fin d → ℝ)) (t : ℕ) : ℕ :=
  Set.ncard {z : Fin d → ℤ | ∃ x ∈ S, (fun i => (z i : ℝ)) = (t : ℝ) • x}

theorem main : ∀ (d : ℕ) (V : Finset (Fin d → ℤ)) (P : Set (Fin d → ℝ)),
    P = convexHull ℝ ((fun z : Fin d → ℤ => fun i => (z i : ℝ)) '' (V : Set _)) →
    P.Nonempty → ∀ L : ℚ[X],
    (∀ t : ℕ, L.eval (t : ℚ) = (latticeCount P t : ℚ)) →
    (∀ t : ℕ, 0 < t → L.eval (-(t : ℚ)) =
      (-1 : ℚ) ^ L.natDegree * latticeCount (intrinsicInterior ℝ P) t) →
    ∀ n : ℕ, ∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p →
      ∀ k : ℕ, p ^ k ∣ latticeCount (intrinsicInterior ℝ P) (n + p) ↔
        k ≤ L.rootMultiplicity (-(n : ℚ)) := by sorry

end OMA.S_mo_391272_c2
