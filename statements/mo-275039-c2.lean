-- corrects: mo-275039
import Mathlib

/-!
Is every contractible open bounded domain in R^{2n} symplectomorphic to a star-shaped domain?, https://mathoverflow.net/questions/275039
Credit: @pankajarm
Background result; the question itself is left open. (1) An open set that is symplectomorphic to a nonempty star-shaped set is
contractible, so the contractibility asked for in the question is a necessary condition. (2) Failing to be star-shaped is not enough for
an example: in every dimension `2n ≥ 2` there is an open bounded contractible domain with smooth boundary that is not star-shaped about any
point and still is symplectomorphic to the open unit ball. Coordinates are `q_i = x (inl i)`, `p_i = x (inr i)`, and a
symplectomorphism is a smooth bijection with smooth inverse whose derivative preserves the standard form.
-/

namespace OMA.S_mo_275039_c2

open Set
open scoped ContDiff

/-- `ℝ^{2n}` with coordinates `q_i = x (inl i)` and `p_i = x (inr i)`. -/
abbrev E (n : ℕ) := (Fin n ⊕ Fin n) → ℝ

/-- The standard symplectic form `∑ dq_i ∧ dp_i`. -/
def sform {n : ℕ} (u v : E n) : ℝ := ∑ i, (u (.inl i) * v (.inr i) - u (.inr i) * v (.inl i))

/-- `A` and `B` are symplectomorphic. -/
def Symplectomorphic {n : ℕ} (A B : Set (E n)) : Prop :=
  ∃ f g : E n → E n, ContDiffOn ℝ ∞ f A ∧ ContDiffOn ℝ ∞ g B ∧ MapsTo f A B ∧ MapsTo g B A ∧ InvOn g f A B ∧
    ∀ x ∈ A, ∀ u v, sform (fderiv ℝ f x u) (fderiv ℝ f x v) = sform u v

/-- `A` is a bounded domain with smooth boundary: the negative set of a smooth function that has bounded closed sublevel
set and nonzero derivative at each of its zeros. -/
def IsBoundedSmoothDomain {n : ℕ} (A : Set (E n)) : Prop :=
  ∃ ρ : E n → ℝ, ContDiff ℝ ∞ ρ ∧ A = {x | ρ x < 0} ∧ Bornology.IsBounded {x | ρ x ≤ 0} ∧
    ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0

/-- The open unit ball of `ℝ^{2n}` for the Euclidean norm. -/
def unitBall (n : ℕ) : Set (E n) := {x | ∑ j, x j ^ 2 < 1}

theorem main :
    (∀ (n : ℕ) (A B : Set (E n)) (b : E n), IsOpen A → B.Nonempty → StarConvex ℝ b B → Symplectomorphic A B →
      ContractibleSpace A) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ A : Set (E n), IsOpen A ∧ IsBoundedSmoothDomain A ∧ ContractibleSpace A ∧
      (∀ a : E n, ¬ StarConvex ℝ a A) ∧ Symplectomorphic A (unitBall n)) := by sorry

end OMA.S_mo_275039_c2
