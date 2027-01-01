-- corrects: mo-359733
import Mathlib

/-!
MathOverflow 359733, question 2. We require both module formulations of
very strong π-regularity and the finite matrix formulation.
-/
namespace OMA.S_mo_359733_c2

def AllFGCoHopfian (R : Type) [Ring R] : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M],
    ∀ f : M →ₗ[R] M, Function.Injective f → Function.Surjective f

def StronglyPiRegular (R : Type) [Ring R] : Prop :=
  ∀ a : R, ∃ n : ℕ, 0 < n ∧ ∃ b : R, a ^ n = a ^ (n + 1) * b

def VonNeumannRegular (R : Type) [Ring R] : Prop :=
  ∀ a : R, ∃ b : R, a = a * b * a

theorem main :
    ∃ (A : Type) (_ : Ring A),
      AllFGCoHopfian A ∧ AllFGCoHopfian Aᵐᵒᵖ ∧
      (∀ d : ℕ, StronglyPiRegular (Matrix (Fin d) (Fin d) A)) ∧
      VonNeumannRegular (Subring.center A) ∧ ¬ VonNeumannRegular A := by
  sorry

end OMA.S_mo_359733_c2
