-- corrects: mo-335989-c2
import Mathlib

/-!
Source: https://mathoverflow.net/questions/335989

The source specifies both matrices as L by K with L < K and c of length L.
The display ends with subscript K. The stated row count gives L nonempty
row blocks, whose column sets partition the K columns. The constraint
x > 0 requires strict positivity in each coordinate.

The positive-grid approximation in mo-335989-c2 leaves the exact value
and the question of attainment open.

For positive regularization weight, the infimum is the
value of a nonnegative least-squares solution. Such a solution always
exists and is characterized by the coordinate complementarity conditions.
The theorem gives an exact method: enumerate the finite family of column
subsets and solve the affine feasibility system for each subset. At least
one system is feasible. Every feasible solution gives the exact infimum
and guarantees strictly positive approximants at any additive tolerance.
The criterion for attainment in the original domain is feasibility of
the normal equations with strictly positive coordinates. This determines
when there is an exact minimizer and describes all such minimizers.
The zero and negative weight cases are also included.
-/

namespace OMA.S_mo_335989_c3

noncomputable def residual {L K : ℕ} (B : Matrix (Fin L) (Fin K) ℝ)
    (c : Fin L → ℝ) (x : Fin K → ℝ) (i : Fin L) : ℝ :=
  (∑ j, B i j * x j) - c i

noncomputable def squaredError {L K : ℕ} (B : Matrix (Fin L) (Fin K) ℝ)
    (c : Fin L → ℝ) (x : Fin K → ℝ) : ℝ :=
  ∑ i, residual B c x i ^ 2

noncomputable def normal {L K : ℕ} (B : Matrix (Fin L) (Fin K) ℝ)
    (c : Fin L → ℝ) (x : Fin K → ℝ) (j : Fin K) : ℝ :=
  ∑ i, B i j * residual B c x i

def supportSystem {L K : ℕ} (B : Matrix (Fin L) (Fin K) ℝ)
    (c : Fin L → ℝ) (s : Finset (Fin K)) (x : Fin K → ℝ) : Prop :=
  (∀ j ∈ s, 0 < x j ∧ normal B c x j = 0) ∧
  (∀ j ∉ s, x j = 0 ∧ 0 ≤ normal B c x j)

noncomputable def cost {L K : ℕ} (blocks : Fin L → Finset (Fin K))
    (B : Matrix (Fin L) (Fin K) ℝ) (c : Fin L → ℝ) (α : ℝ) (x : Fin K → ℝ) : ℝ :=
  haveI := Classical.decEq ℝ
  ((Finset.univ.filter (fun i : Fin L => ∑ j ∈ blocks i, x j ≠ 0)).card : ℝ) +
    α * squaredError B c x

theorem main : ∀ (L K : ℕ), L < K →
    ∀ (blocks : Fin L → Finset (Fin K)), (∀ i, (blocks i).Nonempty) →
    (∀ j, ∃! i, j ∈ blocks i) →
    ∀ (B : Matrix (Fin L) (Fin K) ℝ) (c : Fin L → ℝ) (α : ℝ),
    let f := cost blocks B c α
    if 0 < α then
      (∃ s ∈ (Finset.univ : Finset (Fin K)).powerset, ∃ x, supportSystem B c s x) ∧
      (∀ s ∈ (Finset.univ : Finset (Fin K)).powerset, ∀ x, supportSystem B c s x →
        let v := (L : ℝ) + α * squaredError B c x
        IsGLB (f '' {y | ∀ j, 0 < y j}) v ∧
        ∀ ε : ℝ, 0 < ε → ∃ y : Fin K → ℝ, (∀ j, 0 < y j) ∧ f y < v + ε) ∧
      (∀ x : Fin K → ℝ, (∀ j, 0 ≤ x j) →
        ((∀ y : Fin K → ℝ, (∀ j, 0 ≤ y j) → squaredError B c x ≤ squaredError B c y) ↔
          ∀ j, 0 ≤ normal B c x j ∧ x j * normal B c x j = 0)) ∧
      (∀ x : Fin K → ℝ, (∀ j, 0 < x j) →
        ((∀ y : Fin K → ℝ, (∀ j, 0 < y j) → f x ≤ f y) ↔
          ∀ j, normal B c x j = 0))
    else if α = 0 ∨ B = 0 then
      ∀ x : Fin K → ℝ, (∀ j, 0 < x j) → f x = (L : ℝ) + α * ∑ i, c i ^ 2
    else
      ∀ r : ℝ, ∃ x : Fin K → ℝ, (∀ j, 0 < x j) ∧ f x < r := by
  sorry

end OMA.S_mo_335989_c3
