-- corrects: mo-472581
import Mathlib

/-!
MathOverflow 472581. A necessary and sufficient finite interpolation criterion.
One may test any convenient finite generating family of the invariant polynomial
part. The bounds must be fixed before choosing the finite samples. Only tensor
values at finitely many points and orders enter each test. No regularity of the
assignments, section of the orbit map, or nonsingularity is assumed.
-/
namespace OMA.S_mo_472581_c2
open scoped ContDiff

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Target (k : ℕ) := Fin k → ℝ
abbrev Tensor (k m : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin m => Target k) ℝ
abbrev Jets (k : ℕ) := ∀ m : ℕ, Target k → Tensor k m

def invariant {n : ℕ} (G : Subgroup (Space n ≃ₗᵢ[ℝ] Space n)) (f : Space n → ℝ) : Prop :=
  ∀ g ∈ G, ∀ x, f (g x) = f x

def generates {n k : ℕ} (E : Subalgebra ℝ (Space n → ℝ))
    (G : Subgroup (Space n ≃ₗᵢ[ℝ] Space n)) (Q : Fin k → Space n → ℝ) : Prop :=
  ∀ p, p ∈ Algebra.adjoin ℝ (Set.range Q) ↔ p ∈ E ∧
    p ∈ Algebra.adjoin ℝ (Set.range (fun i : Fin n => fun x : Space n => x i)) ∧ invariant G p

noncomputable def slope {k : ℕ} (J : Jets k) (m : ℕ) (a : Target k) :
    Target k →L[ℝ] Tensor k m :=
  continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) => Target k) ℝ (J (m+1) a)

/-- The same countable table bounds tensor sizes and first-order Taylor errors
on unit neighborhoods. Unused entries of J can always be filled with zeros. -/
def finiteTest {n k : ℕ} (P : Fin k → Space n → ℝ) (f : Space n → ℝ) : Prop :=
  ∃ M : ℕ → ℕ → ℝ, (∀ m r, 0 ≤ M m r) ∧
    ∀ (S : Finset (Space n)) (T : Finset (ℕ × Target k × Target k)),
      ∃ J : Jets k, (∀ m a, ‖J m a‖ ≤ M m ⌈‖a‖⌉₊) ∧
        (∀ x ∈ S, J 0 (fun i => P i x) 0 = f x) ∧
        ∀ t ∈ T, ∀ m a b, t = (m,a,b) → ‖b - a‖ ≤ 1 →
          ‖J m b - J m a - slope J m a (b - a)‖ ≤ M m ⌈‖a‖⌉₊ * ‖b - a‖ * ‖b - a‖

theorem main : ∀ (n k : ℕ) (G : Subgroup (Space n ≃ₗᵢ[ℝ] Space n)),
    IsCompact (Set.range (fun g : G => g.val.toLinearIsometry.toContinuousLinearMap)) →
    ∀ (E : Subalgebra ℝ (Space n → ℝ)), (∀ f ∈ E, ContDiff ℝ ∞ f) →
    ∀ Q : Fin k → Space n → ℝ, generates E G Q →
    ((∀ f ∈ E, invariant G f → ∃ g : Target k → ℝ, ContDiff ℝ ∞ g ∧
      ∀ x, f x = g (fun i => Q i x)) ↔
     ∃ l : ℕ, ∃ P : Fin l → Space n → ℝ, generates E G P ∧
       ∀ f ∈ E, invariant G f → finiteTest P f) := by sorry

end OMA.S_mo_472581_c2
