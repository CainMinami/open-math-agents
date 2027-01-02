-- corrects: mo-424653
import Mathlib

/-!
The cyclic analogue of the gonality of the superelliptic curve sⁿ = tᵐ + 1, https://mathoverflow.net/questions/424653
Credit: @pankajarm
Let γ_c be the least degree of a cyclic cover C → ℙ¹ of C : sⁿ = tᵐ + 1, with n, m ≥ 2 invertible in the algebraically
closed field K, and δ = min(n, m). Proved: γ_c ≤ δ; γ_c = 1 exactly when n = m = 2; hence for δ = 2 one has γ_c = δ if and only
if (n, m) ≠ (2, 2) (this contains n = 6, m = 2); and for the cubic n = m = 3, in characteristic ≠ 2, γ_c = 2 < δ.
This is a partial answer: the other cases with δ ≥ 3, among them n = 6 and m = 3, 4, 5, 6, are open here.
Model: F is the function field of C, generated over K by s and t with t transcendental, and a cyclic cover of degree d is a
transcendental x in F with F/K(x) finite Galois of degree d with cyclic group. The lower bound rests on the
Fermat-Catalan theorem for polynomials, which shows that C is not rational.
-/

namespace OMA.S_mo_424653_c2

open IntermediateField

/-- F = K(s, t) is the function field of the curve sⁿ = tᵐ + 1. -/
structure IsFunctionField (K F : Type) [Field K] [Field F] [Algebra K F] (n m : ℕ) (s t : F) : Prop where
  eq : s ^ n = t ^ m + 1
  trans : Transcendental K t
  gen : adjoin K {s, t} = ⊤

/-- x : C → ℙ¹ is a cyclic cover of degree d. -/
def IsCyclicCover (K F : Type) [Field K] [Field F] [Algebra K F] (x : F) (d : ℕ) : Prop :=
  Transcendental K x ∧ FiniteDimensional K⟮x⟯ F ∧ IsGalois K⟮x⟯ F ∧ IsCyclic (F ≃ₐ[K⟮x⟯] F) ∧
    Module.finrank K⟮x⟯ F = d

/-- The cyclic gonality γ_c. -/
noncomputable def gammaC (K F : Type) [Field K] [Field F] [Algebra K F] : ℕ :=
  sInf {d | ∃ x : F, IsCyclicCover K F x d}

theorem main : ∀ (K F : Type) [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (n m : ℕ) (s t : F),
    2 ≤ n → 2 ≤ m → (n : K) ≠ 0 → (m : K) ≠ 0 → IsFunctionField K F n m s t →
    (∃ x : F, IsCyclicCover K F x (gammaC K F)) ∧
    gammaC K F ≤ min n m ∧
    (gammaC K F = 1 ↔ n = 2 ∧ m = 2) ∧
    (min n m = 2 → (gammaC K F = min n m ↔ ¬ (n = 2 ∧ m = 2))) ∧
    (n = 3 → m = 3 → (2 : K) ≠ 0 → gammaC K F = 2) := by sorry

end OMA.S_mo_424653_c2
