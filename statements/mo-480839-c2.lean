-- corrects: mo-480839
import Mathlib

/-!
Are local complete intersections of small codimension necessarily (global) complete intersections?,
https://mathoverflow.net/questions/480839
Credit: @pankajarm
Partial answer, for the set-theoretic reading of the hypothesis: over any field, smoothness cannot be weakened to "set-theoretic
(local) complete intersection" in Hartshorne's conjecture. Let `X ⊂ ℙ^(m+3)` be the cone over the twisted cubic with an
`(m-1)`-dimensional vertex, given by its prime homogeneous ideal `I`. Then `X` has dimension `m + 1` (the ring has dimension
`m + 2`), which exceeds `2(m+3)/3` once `m ≥ 4`; `X` is the common zero set of two forms, even in the strong sense that `I` is
the radical of the ideal they generate; but no two polynomials generate `I`, so `X` is not a complete intersection.
Local complete intersections in the ideal-theoretic sense (`X` is not one at its vertex; remark, not proved here), Hartshorne's
conjecture itself, and the cohomology of such examples are left open here.
-/

namespace OMA.S_mo_480839_c2

open MvPolynomial

/-- Homogeneous coordinates `x₀, x₁, x₂, x₃, z₁, ..., z_m` of `ℙ^(m+3)`. -/
abbrev R (k : Type) [Field k] (m : ℕ) : Type := MvPolynomial (Fin 4 ⊕ Fin m) k

/-- The parametrisation `xᵢ ↦ s^(3-i) t^i`, `zⱼ ↦ zⱼ` of the affine cone, with values in `k[s, t, z₁, ..., z_m]`. -/
noncomputable def param (k : Type) [Field k] (m : ℕ) : R k m →ₐ[k] MvPolynomial (Fin 2 ⊕ Fin m) k :=
  aeval (Sum.elim (fun i : Fin 4 => X (Sum.inl 0) ^ (3 - (i : ℕ)) * X (Sum.inl 1) ^ (i : ℕ))
    (fun j => X (Sum.inr j)))

/-- The ideal of all polynomials vanishing on the cone over the twisted cubic. -/
noncomputable def I (k : Type) [Field k] (m : ℕ) : Ideal (R k m) := RingHom.ker (param k m)

theorem main : ∀ (k : Type) [Field k] (m : ℕ),
    (I k m).IsPrime ∧
    (∀ f ∈ I k m, ∀ d, homogeneousComponent d f ∈ I k m) ∧
    ringKrullDim (R k m ⧸ I k m) = m + 2 ∧
    (4 ≤ m → 2 * (m + 3) < 3 * (m + 1)) ∧
    (∃ q g : R k m, q.IsHomogeneous 2 ∧ g.IsHomogeneous 3 ∧ I k m = (Ideal.span {q, g}).radical) ∧
    ∀ a b : R k m, I k m ≠ Ideal.span {a, b} := by sorry

end OMA.S_mo_480839_c2
