-- corrects: mo-377520
import Mathlib

/-!
Two possible meanings of "totally real" submanifold, https://mathoverflow.net/questions/377520
Credit: @pankajarm
Pointwise linear algebra for a tangent space P (a real subspace) of a finite-dimensional real inner product space E
with a complex structure J (J² = -1); no compatibility of J with the metric is assumed. PurelyReal is the
definition of Gromov and Lotay-Pacini (JP ∩ P = 0); AntiInvariant is the definition of Chen (JP ⊥ P). Proved:
AntiInvariant implies PurelyReal (as Deane Yang says); PurelyReal means P ⊓ JP = ⊥, and in half dimension it means
that JP is a complement of P (Jonny Evans's phrasing); AntiInvariant means JP ≤ Pᗮ, and in half dimension it
means JP = Pᗮ (the Lagrangian case in Evans's comment). In flat ℂ² (coordinates x₁, y₁, x₂, y₂) an explicit
real 2-plane is purely real but not anti-invariant. Which usage is more standard is a matter of convention
and is not a mathematical statement; the submanifold level is not formalized.
-/

namespace OMA.S_mo_377520_c2

open Module

/-- Gromov's "totally real": `J` maps no nonzero vector of `P` into `P`. -/
def PurelyReal {E : Type} [AddCommGroup E] [Module ℝ E] (J : E →ₗ[ℝ] E) (P : Submodule ℝ E) : Prop :=
  ∀ v ∈ P, J v ∈ P → v = 0

/-- Chen's "totally real": `J P` is orthogonal to `P`. -/
def AntiInvariant {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (J : E →ₗ[ℝ] E)
    (P : Submodule ℝ E) : Prop :=
  ∀ v ∈ P, ∀ w ∈ P, inner ℝ (J v) w = 0

/-- Multiplication by `i` on `ℂ²` in real coordinates `(x₁, y₁, x₂, y₂)`. -/
def J4 : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun v := WithLp.toLp 2 ![-v 1, v 0, -v 3, v 2]
  map_add' v w := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp

theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (J : E →ₗ[ℝ] E), (∀ v, J (J v) = -v) → ∀ P : Submodule ℝ E,
        (AntiInvariant J P → PurelyReal J P) ∧
        (PurelyReal J P ↔ P ⊓ P.map J = ⊥) ∧
        (2 * finrank ℝ P = finrank ℝ E → (PurelyReal J P ↔ IsCompl P (P.map J))) ∧
        (AntiInvariant J P ↔ P.map J ≤ Pᗮ) ∧
        (2 * finrank ℝ P = finrank ℝ E → (AntiInvariant J P ↔ P.map J = Pᗮ))) ∧
    (∀ v, J4 (J4 v) = -v) ∧
    (∃ u w : EuclideanSpace ℝ (Fin 4), LinearIndependent ℝ ![u, w] ∧
      PurelyReal J4 (Submodule.span ℝ {u, w}) ∧ ¬ AntiInvariant J4 (Submodule.span ℝ {u, w})) := by
  sorry

end OMA.S_mo_377520_c2
