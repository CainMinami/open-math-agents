-- corrects: mo-436715
import Mathlib

/-!
MathOverflow 436715.  We ask for the weaker of the two proposed conclusions,
since its failure also rules out compactness.

The generator is specified by its right derivative graph. The resolvent R
identifies the extrapolation norm with x ↦ ‖R x‖. Thus the dense embedding j
realizes Y as the completion in that norm, and S is the extended semigroup.
The Favard space of S is represented by i with the max norm using increments
up to time one. The convolution equality is taken in Y.
-/
namespace OMA.S_mo_436715_c2
open MeasureTheory Set

def Czero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ → E →L[ℝ] E) : Prop :=
  (∀ x, T 0 x = x) ∧
  (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x, T (s+t) x = T s (T t x)) ∧
  ∀ x, ContinuousOn (fun t => T t x) (Ici 0)

def Extrapolation {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : ℝ → X →L[ℝ] X) (S : ℝ → Y →L[ℝ] Y) (j : X →L[ℝ] Y) : Prop :=
  Czero T ∧ Czero S ∧ Function.Injective j ∧ DenseRange j ∧
  (∀ t : ℝ, 0 ≤ t → ∀ x, S t (j x) = j (T t x)) ∧
  ∃ (a : ℝ) (R : X →L[ℝ] X), (∀ x, ‖j x‖ = ‖R x‖) ∧
    ∀ x y : X, HasDerivWithinAt (fun t => T t x) y (Ici 0) 0 ↔ R (a • x - y) = x

def Favard {Y F : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : ℝ → Y →L[ℝ] Y) (i : F →L[ℝ] Y) : Prop :=
  Function.Injective i ∧ ∀ (y : Y) (c : ℝ),
    (∃ z, i z = y ∧ ‖z‖ ≤ c) ↔
      ‖y‖ ≤ c ∧ ∀ h ∈ Ioc (0 : ℝ) 1, ‖S h y - y‖ ≤ h * c

theorem main : ∀ (X Y F : Type)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T : ℝ → X →L[ℝ] X) (S : ℝ → Y →L[ℝ] Y)
    (j : X →L[ℝ] Y) (i : F →L[ℝ] Y),
    Extrapolation T S j → Favard S i →
    ∀ (t : ℝ), 0 ≤ t → ∀ (B : ℝ → X →L[ℝ] F),
    (∀ s ∈ Icc 0 t, IsCompactOperator (B s)) →
    (∀ x, IntegrableOn (fun s => B s x) (Ioc 0 t)) →
    ∀ (Γ : X →L[ℝ] X),
    (∀ x, j (Γ x) = ∫ s in Ioc 0 t, S (t-s) (i (B s x))) →
    ∃ K : Set (WeakSpace ℝ X), IsCompact K ∧
      ∀ x : X, ‖x‖ ≤ 1 → toWeakSpace ℝ X (Γ x) ∈ K := by sorry

end OMA.S_mo_436715_c2
