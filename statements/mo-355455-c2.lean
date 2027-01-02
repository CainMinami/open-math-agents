-- corrects: mo-355455
import Mathlib

/-!
# The Seiberg-Witten type equations for forms: no self-dual solutions
https://mathoverflow.net/questions/355455
Credit: @pankajarm

Partial answer: a constraint on the solution space, over an open set `U` of flat oriented `ℝ⁴` (so
also for flat four-manifolds, such as the torus, in local coordinates). Forms are given by
components: `θ i`, and `α i j` of which only `i < j` are used. `α` is `C²`, `θ` is `C¹`. `N` stands
for `‖α‖` and may be any positive function, so the pointwise norm (where `α` has no zeros) and the
`L²` norm are both allowed. `main` proves: (1) the first equation alone forces `dθ ∧ α = 0`;
(2) for a solution of both equations `|α₊|² / N = ⟨(dθ)₋, α₋⟩` at every point; (3) hence a solution
with `α₋ = 0` has `α = 0`: there are no nonzero self-dual solutions; (4) with `θ = 0` every constant
anti-self-dual `α` is a solution, so the two halves behave differently.
Not covered: curved metrics, compactness or transversality of the moduli space, and the definition
of an invariant, which is what the question finally asks for.
-/

namespace OMA.S_mo_355455_c2

abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Partial derivative in direction `i`. -/
noncomputable def pd (i : Fin 4) (f : E4 → ℝ) (x : E4) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- Components of `dθ`. -/
noncomputable def dOne (θ : Fin 4 → E4 → ℝ) (i j : Fin 4) (x : E4) : ℝ :=
  pd i (θ j) x - pd j (θ i) x

/-- The three components of the self-dual part, for `e01+e23`, `e02-e13`, `e03+e12`. -/
noncomputable def sd (F : Fin 4 → Fin 4 → E4 → ℝ) (x : E4) : Fin 3 → ℝ :=
  ![(F 0 1 x + F 2 3 x) / 2, (F 0 2 x - F 1 3 x) / 2, (F 0 3 x + F 1 2 x) / 2]

/-- The three components of the anti-self-dual part, for `e01-e23`, `e02+e13`, `e03-e12`. -/
noncomputable def asd (F : Fin 4 → Fin 4 → E4 → ℝ) (x : E4) : Fin 3 → ℝ :=
  ![(F 0 1 x - F 2 3 x) / 2, (F 0 2 x + F 1 3 x) / 2, (F 0 3 x - F 1 2 x) / 2]

/-- `dα + θ ∧ α = 0` on `U`. -/
def FirstEq (U : Set E4) (α : Fin 4 → Fin 4 → E4 → ℝ) (θ : Fin 4 → E4 → ℝ) : Prop :=
  ∀ x ∈ U, ∀ i j k : Fin 4, i < j → j < k →
    pd i (α j k) x - pd j (α i k) x + pd k (α i j) x
      + (θ i x * α j k x - θ j x * α i k x + θ k x * α i j x) = 0

/-- `(dθ)₊ = α₊ / N` on `U`. -/
def SecondEq (U : Set E4) (N : E4 → ℝ) (α : Fin 4 → Fin 4 → E4 → ℝ) (θ : Fin 4 → E4 → ℝ) : Prop :=
  ∀ x ∈ U, ∀ a, sd (dOne θ) x a = sd α x a / N x

theorem main : ∀ (U : Set E4), IsOpen U → ∀ (N : E4 → ℝ), (∀ x ∈ U, 0 < N x) →
    (∀ (α : Fin 4 → Fin 4 → E4 → ℝ) (θ : Fin 4 → E4 → ℝ),
      (∀ i j, ContDiffOn ℝ 2 (α i j) U) → (∀ i, ContDiffOn ℝ 1 (θ i) U) → FirstEq U α θ →
      (∀ x ∈ U, dOne θ 0 1 x * α 2 3 x - dOne θ 0 2 x * α 1 3 x + dOne θ 0 3 x * α 1 2 x
        + dOne θ 1 2 x * α 0 3 x - dOne θ 1 3 x * α 0 2 x + dOne θ 2 3 x * α 0 1 x = 0) ∧
      (SecondEq U N α θ →
        (∀ x ∈ U, (∑ a, sd α x a ^ 2) / N x = ∑ a, asd (dOne θ) x a * asd α x a) ∧
        ((∀ x ∈ U, asd α x = 0) → ∀ x ∈ U, ∀ i j, i < j → α i j x = 0))) ∧
    (∀ c : Fin 4 → Fin 4 → ℝ, c 0 1 = - c 2 3 → c 0 2 = c 1 3 → c 0 3 = - c 1 2 →
      FirstEq U (fun i j _ => c i j) (fun _ _ => 0) ∧
      SecondEq U N (fun i j _ => c i j) (fun _ _ => 0)) := by sorry

end OMA.S_mo_355455_c2
