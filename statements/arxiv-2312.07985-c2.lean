-- corrects: arxiv-2312.07985
import Mathlib

/-!
Inverse Problems For Third-Order Nonlinear Perturbations Of Biharmonic Operators (Bhattacharyya, Krupchyk,
Kumar Sahoo, Uhlmann), https://arxiv.org/abs/2312.07985
Credit: @Harry-Jing

What the source asks. Let Ω ⊂ ℝⁿ, n ≥ 3, be a bounded open set with smooth boundary, and let
L u = (-Δ)² u + ∑ A³_{ijk}(x) D³_{ijk} u + ∑ A²_{ij}(x) D²_{ij} u + ∑ A¹_i(x) D_i u + q(x) u be a LINEAR tensorial
third-order perturbation of the biharmonic operator. Does the Dirichlet-to-Neumann map
(u, ∂_ν u) on ∂Ω ↦ (∂_ν² u, ∂_ν³ u) on ∂Ω determine the coefficients? The paper proves unique recovery for genuinely
nonlinear coefficients (Theorem 1.1) and says of the linear problem (abstract and the first remark after Theorem 1.1)
that it remains open and that, furthermore, unique recovery is not possible because of the gauge invariance of the
problem.

What this edition states: a PARTIAL ANSWER, namely the second half of that remark, in full generality. The linear
analogue of Theorem 1.1 is false, and it fails at EVERY linear perturbation: for every admissible
(A³, A², A¹, q) there is another admissible (B³, B², B¹, p), with the same values on ∂Ω, with B³ ≠ A³ somewhere in Ω,
with the same Dirichlet-to-Neumann map, and whose Dirichlet problem has uniqueness if and only if the one of
(A³, A², A¹, q) has it.

Whose result: the remark of the paper above, which refers for the gauge to Bhattacharyya and Ghosh, Math. Ann. 384
(2022), and to Sahoo and Salo, J. Differential Equations 360 (2023), https://arxiv.org/abs/2207.05803. The argument is
in Section 2 of the latter: if φ vanishes to third order on ∂Ω, then L and exp(-φ) L exp(φ) have the same Cauchy data,
and the conjugation adds a multiple of ∇φ · ∇Δ to the third-order term.

NOT covered: the part that the paper leaves open, whether the Dirichlet-to-Neumann map determines the linear
coefficients UP TO the gauge; and Theorem 1.1 itself (the nonlinear case).

What was wrong before: the earlier statement was formula (2.10), the scaling of the momentum ray transform in the
direction variable, an auxiliary change of variables that does not mention the operator or the boundary data.

Conventions. D_j = (1/i) ∂_j as in the paper. Coefficients are complex valued, symmetric, and Hölder continuous with
exponent α on the closure of Ω, 0 < α < 1, as in the paper. Solutions are in C^{4,α} of the closure, as in the paper.
Zero may be a Dirichlet eigenvalue of a linear operator, so the Dirichlet-to-Neumann map is given by its graph, the set
of all boundary data (u, ∂_ν u, ∂_ν² u, ∂_ν³ u) of solutions (the Cauchy data set); where the Dirichlet problem has
uniqueness this is the graph of the map. ν is the unit outer normal, and ∂_ν^k u (x) is the k-th derivative of u at x
applied to (ν(x), ..., ν(x)).
-/

open scoped ContDiff NNReal Topology InnerProductSpace
open Laplacian

namespace OMA.S_arxiv_2312_07985_c2

/-- The Euclidean space ℝⁿ. -/
abbrev E (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- `ρ` is a smooth defining function of `Ω` near the boundary point `x`: its gradient at `x` is not zero and, near `x`,
`Ω` is the set where `ρ` is negative. -/
def IsDefiningFunction {n : ℕ} (Ω : Set (E n)) (x : E n) (ρ : E n → ℝ) : Prop :=
  ContDiff ℝ ∞ ρ ∧ gradient ρ x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, (y ∈ Ω ↔ ρ y < 0)

/-- `Ω` has a smooth boundary: near each boundary point it has a smooth defining function. -/
def HasSmoothBoundary {n : ℕ} (Ω : Set (E n)) : Prop :=
  ∀ x ∈ frontier Ω, ∃ ρ : E n → ℝ, IsDefiningFunction Ω x ρ

/-- `ν` is the unit outer normal field of `Ω` along its boundary: the normalized gradient of a defining function. -/
def IsUnitOuterNormal {n : ℕ} (Ω : Set (E n)) (ν : E n → E n) : Prop :=
  ∀ x ∈ frontier Ω, ∃ ρ : E n → ℝ, IsDefiningFunction Ω x ρ ∧ ν x = ‖gradient ρ x‖⁻¹ • gradient ρ x

/-- The partial derivative `∂_i u`. -/
noncomputable def pd {n : ℕ} (i : Fin n) (u : E n → ℂ) : E n → ℂ :=
  fun x => fderiv ℝ u x (EuclideanSpace.single i 1)

/-- `f` is Hölder continuous with exponent `α` on the set `s`. -/
def Hol {n : ℕ} (α : ℝ≥0) (s : Set (E n)) (f : E n → ℂ) : Prop :=
  ∃ C : ℝ≥0, HolderOnWith C α f s

/-- `u` belongs to `C^{4,α}` of the closure of `Ω`: it is four times continuously differentiable up to the boundary, and
`u` and all its partial derivatives up to order four are Hölder continuous with exponent `α` on `Ω`. -/
def IsC4Holder {n : ℕ} (Ω : Set (E n)) (α : ℝ≥0) (u : E n → ℂ) : Prop :=
  ContDiffOn ℝ 4 u (closure Ω) ∧ Hol α Ω u ∧ (∀ i, Hol α Ω (pd i u)) ∧ (∀ i j, Hol α Ω (pd i (pd j u))) ∧
    (∀ i j k, Hol α Ω (pd i (pd j (pd k u)))) ∧ ∀ i j k l, Hol α Ω (pd i (pd j (pd k (pd l u))))

/-- The coefficients of a linear tensorial third-order perturbation of the biharmonic operator: a 3-tensor field, a
2-tensor field, a vector field and a function, all complex valued. -/
structure Perturbation (n : ℕ) where
  /-- the third-order coefficient `A³_{ijk}(x)` -/
  A3 : E n → Fin n → Fin n → Fin n → ℂ
  /-- the second-order coefficient `A²_{ij}(x)` -/
  A2 : E n → Fin n → Fin n → ℂ
  /-- the first-order coefficient `A¹_i(x)` -/
  A1 : E n → Fin n → ℂ
  /-- the zeroth-order coefficient `q(x)` -/
  q : E n → ℂ

/-- The coefficients are admissible: the tensors are symmetric and every component is Hölder continuous with exponent
`α` on the closure of `Ω`. -/
def Admissible {n : ℕ} (Ω : Set (E n)) (α : ℝ≥0) (A : Perturbation n) : Prop :=
  (∀ x i j k, A.A3 x i j k = A.A3 x j i k ∧ A.A3 x i j k = A.A3 x i k j) ∧
  (∀ x i j, A.A2 x i j = A.A2 x j i) ∧
  (∀ i j k, Hol α (closure Ω) (fun x => A.A3 x i j k)) ∧
  (∀ i j, Hol α (closure Ω) (fun x => A.A2 x i j)) ∧
  (∀ i, Hol α (closure Ω) (fun x => A.A1 x i)) ∧
  Hol α (closure Ω) A.q

/-- The operator `L u = (-Δ)² u + ∑ A³_{ijk} D³_{ijk} u + ∑ A²_{ij} D²_{ij} u + ∑ A¹_i D_i u + q u`, where
`D_j = (1/i) ∂_j`. -/
noncomputable def L {n : ℕ} (A : Perturbation n) (u : E n → ℂ) (x : E n) : ℂ :=
  Δ (Δ u) x
    + ∑ i, ∑ j, ∑ k, A.A3 x i j k * ((1 / Complex.I) ^ 3 * pd i (pd j (pd k u)) x)
    + ∑ i, ∑ j, A.A2 x i j * ((1 / Complex.I) ^ 2 * pd i (pd j u) x)
    + ∑ i, A.A1 x i * ((1 / Complex.I) * pd i u x)
    + A.q x * u x

/-- `u` is a solution of `L u = 0` in `Ω` in the class `C^{4,α}` of the closure of `Ω`. -/
def IsSolution {n : ℕ} (Ω : Set (E n)) (α : ℝ≥0) (A : Perturbation n) (u : E n → ℂ) : Prop :=
  IsC4Holder Ω α u ∧ ∀ x ∈ Ω, L A u x = 0

/-- The normal derivative `∂_ν^k u (x)` at a boundary point, taken from inside the closure of `Ω`. -/
noncomputable def normalDeriv {n : ℕ} (Ω : Set (E n)) (ν : E n → E n) (k : ℕ) (u : E n → ℂ) (x : E n) : ℂ :=
  iteratedFDerivWithin ℝ k u (closure Ω) x (fun _ => ν x)

/-- The Dirichlet problem for `L` has uniqueness: a solution with `u = 0` and `∂_ν u = 0` on the boundary is zero. -/
def DirichletUnique {n : ℕ} (Ω : Set (E n)) (ν : E n → E n) (α : ℝ≥0) (A : Perturbation n) : Prop :=
  ∀ u, IsSolution Ω α A u → (∀ x ∈ frontier Ω, u x = 0) → (∀ x ∈ frontier Ω, normalDeriv Ω ν 1 u x = 0) →
    ∀ x ∈ Ω, u x = 0

/-- The graph of the Dirichlet-to-Neumann map `(u, ∂_ν u) ↦ (∂_ν² u, ∂_ν³ u)` on the boundary of `Ω`: all the pairs
`((u, ∂_ν u), (∂_ν² u, ∂_ν³ u))` of functions on the boundary, for `u` a solution of `L u = 0`. -/
def dirichletToNeumann {n : ℕ} (Ω : Set (E n)) (ν : E n → E n) (α : ℝ≥0) (A : Perturbation n) :
    Set (((frontier Ω → ℂ) × (frontier Ω → ℂ)) × ((frontier Ω → ℂ) × (frontier Ω → ℂ))) :=
  {d | ∃ u, IsSolution Ω α A u ∧
    d = ((fun x : frontier Ω => u x, fun x : frontier Ω => normalDeriv Ω ν 1 u x),
      (fun x : frontier Ω => normalDeriv Ω ν 2 u x, fun x : frontier Ω => normalDeriv Ω ν 3 u x))}

/-- Unique recovery of linear tensorial third-order perturbations of the biharmonic operator from the
Dirichlet-to-Neumann map fails at every perturbation `A`, already for the third-order coefficient, and even among
perturbations with the same boundary values. -/
theorem main :
    ∀ n : ℕ, 3 ≤ n → ∀ Ω : Set (E n), IsOpen Ω → Bornology.IsBounded Ω → Ω.Nonempty → HasSmoothBoundary Ω →
    ∀ ν : E n → E n, IsUnitOuterNormal Ω ν → ∀ α : ℝ≥0, 0 < α → α < 1 →
    ∀ A : Perturbation n, Admissible Ω α A →
      ∃ B : Perturbation n, Admissible Ω α B ∧
        (∀ x ∈ frontier Ω, B.A3 x = A.A3 x ∧ B.A2 x = A.A2 x ∧ B.A1 x = A.A1 x ∧ B.q x = A.q x) ∧
        (∃ x ∈ Ω, B.A3 x ≠ A.A3 x) ∧
        (DirichletUnique Ω ν α B ↔ DirichletUnique Ω ν α A) ∧
        dirichletToNeumann Ω ν α B = dirichletToNeumann Ω ν α A := by sorry

end OMA.S_arxiv_2312_07985_c2
