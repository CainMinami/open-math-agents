-- corrects: mo-24440
import Mathlib

/-!
Must we close weakly to apply the spectral theorem?, https://mathoverflow.net/questions/24440
Credit: @pankajarm
Background result: the finite-dimensional case, where no closure is needed. For a Hermitian n × n complex matrix T
with eigenvector unitary U and eigenvalues λᵢ, and any set S of reals, the spectral projection
E = U diag(1_S(λᵢ)) U* is a self-adjoint idempotent, equals Mathlib's functional calculus cfc 1_S T, and is a real
polynomial in T (Lagrange interpolation on the eigenvalues). So in finite dimensions every spectral projection of
a self-adjoint element of a unital *-algebra A of matrices already lies in A, and a(A) = A.
Pedersen's question for infinite-dimensional separable H (whether a(A) = A'' or a finite iterate suffices) is not
covered.
-/

namespace OMA.S_mo_24440_c2

open Matrix Polynomial

theorem main : ∀ (n : ℕ) (T : Matrix (Fin n) (Fin n) ℂ) (hT : T.IsHermitian) (S : Set ℝ),
    let E : Matrix (Fin n) (Fin n) ℂ := (hT.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
      diagonal (fun i => ((S.indicator (fun _ => (1 : ℝ)) (hT.eigenvalues i) : ℝ) : ℂ)) *
      star (hT.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
    E * E = E ∧ star E = E ∧ E = cfc (S.indicator (fun _ => (1 : ℝ))) T ∧
      ∃ p : ℝ[X], E = aeval T p := by
  sorry

end OMA.S_mo_24440_c2
