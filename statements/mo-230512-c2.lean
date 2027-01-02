-- corrects: mo-230512
import Mathlib

/-!
Set of Special Unitary Matrices that are dense in SU(4) and obey certain relations,
https://mathoverflow.net/questions/230512
Credit: @pankajarm
With the cyclic reading of the relations (the asker's correction in the comments: `U₁` and `U_N` braid and do
not commute), for `N = 4` this gives explicit matrices: `U_i = ζ P_{(i, i+1)}` with `ζ = e^{πi/4}`, `P` the
permutation matrix of a transposition, indices mod 4. It proves each `U_i ∈ SU(4)`, cyclic neighbours braid and do
not commute, and non-neighbours commute. This is a partial answer: the group generated here is finite, so density
in `SU(4)` (the main point of the question) is not covered.
-/

namespace OMA.S_mo_230512_c2

/-- The transposition `(i, i+1)` of `Fin 4`, indices mod 4. -/
def s (i : Fin 4) : Equiv.Perm (Fin 4) := Equiv.swap i (i + 1)

/-- The scalar `ζ = exp(π i / 4)`, with `ζ⁴ = -1`. -/
noncomputable def ζ : ℂ := Complex.exp (Real.pi * Complex.I / 4)

/-- `U i = ζ • P_{(i, i+1)}`. -/
noncomputable def U (i : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ := ζ • (s i).permMatrix ℂ

theorem main :
    (∀ i, U i ∈ Matrix.specialUnitaryGroup (Fin 4) ℂ) ∧
    (∀ i, U i * U (i + 1) * U i = U (i + 1) * U i * U (i + 1)) ∧
    (∀ i, U i * U (i + 1) ≠ U (i + 1) * U i) ∧
    (∀ i, U i * U (i + 2) = U (i + 2) * U i) := by sorry

end OMA.S_mo_230512_c2
