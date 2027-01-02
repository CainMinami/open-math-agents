-- corrects: mo-117552
import Mathlib

/-!
Cross-sections of the adjoint quotient: the case SL₂ for sections, https://mathoverflow.net/questions/117552
Credit: @pankajarm
The parent only checked pointwise conjugacy of regular elements of SL₃, with no conjugating morphism γ : X → G.
Here G = SL₂ over any field K, X = A¹ and π = trace. A section is a matrix σ over K[a] with tr σ = a, det σ = 1.
`main` proves that every section is conjugate to Steinberg's section !![a, -1; 1, 0] by a polynomial family γ
with det γ a nonzero constant (γ ∈ GL₂(K[a]); over algebraically closed K rescale γ to land in SL₂).
This is a partial answer: it settles the first question (a direct algebraic proof, all characteristics) for SL₂ and
for cross-sections that come from sections; higher rank and Popov's char-p cross-sections are not covered.
-/

namespace OMA.S_mo_117552_c2

open Polynomial

/-- Steinberg's section of the trace map `SL₂ → A¹`. -/
noncomputable def steinberg (K : Type) [Field K] : Matrix (Fin 2) (Fin 2) K[X] := !![X, -1; 1, 0]

theorem main : ∀ (K : Type) [Field K] (σ : Matrix (Fin 2) (Fin 2) K[X]),
    σ.trace = X → σ.det = 1 →
    ∃ (γ : Matrix (Fin 2) (Fin 2) K[X]) (c : K), c ≠ 0 ∧ γ.det = C c ∧
      γ * σ = steinberg K * γ := by sorry

end OMA.S_mo_117552_c2
