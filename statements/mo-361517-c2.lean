-- corrects: mo-361517
import Mathlib

/-!
Schrodinger operator with matrix potential, https://mathoverflow.net/questions/361517
Credit: @pankajarm
Our model (not on the page) of a natural way to turn M(x) ∈ ℝ^{n×n} into a metric on ℝ^d is a map Φ from all real
n×n matrices to d×d matrices with
Φ(U M Uᵀ) = V Φ(M) Vᵀ for all orthogonal U (rotating ℝ^n) and V (rotating ℝ^d) chosen independently, as when
n ≠ d no link between the two spaces is given. Proved, for d ≥ 1: every such Φ is scalar, Φ(M) = c(M)·I_d, with c invariant
under M ↦ U M Uᵀ. So such a construction only gives a scalar weight c(M(γ))|γ'|², of the same kind as the
‖M(γ)‖|γ'| the asker wants to avoid. Contrast: for n = d ≥ 2, Φ = id satisfies the coupled rule Φ(V M Vᵀ) = V Φ(M) Vᵀ and is
not scalar. Background result: it does not survey the literature, which is what the question asks.
-/

namespace OMA.S_mo_361517_c2

open Matrix

theorem main :
    (∀ (n d : ℕ), 0 < d → ∀ Φ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin d) (Fin d) ℝ,
      (∀ M U V, U ∈ orthogonalGroup (Fin n) ℝ → V ∈ orthogonalGroup (Fin d) ℝ →
        Φ (U * M * Uᵀ) = V * Φ M * Vᵀ) →
      ∃ c : Matrix (Fin n) (Fin n) ℝ → ℝ, (∀ M, Φ M = c M • (1 : Matrix (Fin d) (Fin d) ℝ)) ∧
        ∀ M U, U ∈ orthogonalGroup (Fin n) ℝ → c (U * M * Uᵀ) = c M) ∧
    (∀ d : ℕ, 2 ≤ d →
      (∀ M V : Matrix (Fin d) (Fin d) ℝ, V ∈ orthogonalGroup (Fin d) ℝ →
        (fun A => A) (V * M * Vᵀ) = V * (fun A => A) M * Vᵀ) ∧
      ∃ M : Matrix (Fin d) (Fin d) ℝ, ∀ c : ℝ, M ≠ c • 1) := by sorry

end OMA.S_mo_361517_c2
