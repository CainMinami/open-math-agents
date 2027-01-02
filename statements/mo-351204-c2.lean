-- corrects: mo-351204
import Mathlib

/-!
Commutator algorithm, https://mathoverflow.net/questions/351204
Credit: @pankajarm
For `A, B ∈ SL(2, ℤ)` and their commutator `[A, B] = A B A⁻¹ B⁻¹`, proved: (1) the Fricke trace identity
`tr [A, B] = (tr A)² + (tr B)² + (tr AB)² - tr A · tr B · tr AB - 2` (standard); (2) a mod-2 test: if `M ∈ SL(2, ℤ)`
is a commutator then `tr M` is odd or both off-diagonal entries of `M` are even (so, e.g., `[[1,1],[0,1]]` is not one);
(3) `-I` is not a commutator in `SL(2, ℤ)` nor in `SL(2, ℝ)` (the remark of Mark Sapir and the parent statement).
This is a partial answer: it gives necessary conditions only; an algorithm that decides or finds commutators, and
Thompson's theorem that every other element of `SL(2, ℝ)` is a commutator, are not covered.
-/

namespace OMA.S_mo_351204_c2

open Matrix

theorem main :
    (∀ A B : SpecialLinearGroup (Fin 2) ℤ,
      trace ((A * B * A⁻¹ * B⁻¹ : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
        trace (A : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 + trace (B : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 +
          trace ((A * B : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 -
          trace (A : Matrix (Fin 2) (Fin 2) ℤ) * trace (B : Matrix (Fin 2) (Fin 2) ℤ) *
            trace ((A * B : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) - 2) ∧
    (∀ A B M : SpecialLinearGroup (Fin 2) ℤ, A * B * A⁻¹ * B⁻¹ = M →
      Odd (trace (M : Matrix (Fin 2) (Fin 2) ℤ)) ∨
        (Even ((M : Matrix (Fin 2) (Fin 2) ℤ) 0 1) ∧ Even ((M : Matrix (Fin 2) (Fin 2) ℤ) 1 0))) ∧
    (¬ ∃ A B : SpecialLinearGroup (Fin 2) ℤ,
      ((A * B * A⁻¹ * B⁻¹ : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = -1) ∧
    (¬ ∃ A B : SpecialLinearGroup (Fin 2) ℝ,
      ((A * B * A⁻¹ * B⁻¹ : SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = -1) := by sorry

end OMA.S_mo_351204_c2
