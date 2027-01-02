-- corrects: mo-313055
import Mathlib

open CategoryTheory
open scoped ModuleCat.Algebra

namespace OMA.S_mo_313055_c2

/-!
对 MathOverflow 313055，取通常的左 A 模 Ext，允许分次单模作任意整数次平移。
采用左凝聚性的有限自由模判据，并要求正次理想作为左理想有限生成。
第二个合取项要求在同一类分次代数中严格弱于左 Noetherian 性。
-/

def LeftCoherent (A : Type) [Ring A] : Prop :=
  ∀ (n m : ℕ) (f : (Fin n → A) →ₗ[A] (Fin m → A)), (LinearMap.ker f).FG

variable {k A : Type} [Field k] [Ring A] [Algebra k A]

def Condition (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] : Prop :=
  LeftCoherent A ∧ (RingHom.ker (GradedRing.projZeroRingHom 𝒜)).FG

/-- 分次单性用等价的生成条件表示，每个非零齐次元都生成整个模。 -/
def GradedSimple (𝒜 : ℕ → Submodule k A) (M : ModuleCat.{0} A) : Prop :=
  Nontrivial M ∧ ∃ G : ℤ → Submodule k M, Nonempty (DirectSum.Decomposition G) ∧
    (∀ (i : ℕ) (d : ℤ) (a : A) (x : M), a ∈ 𝒜 i → x ∈ G d → a • x ∈ G (i + d)) ∧
    ∀ (d : ℤ) (x : M), x ∈ G d → x ≠ 0 → ∀ y : M, ∃ a : A, a • x = y

theorem main :
    (∀ (k A : Type) [Field k] [Ring A] [Algebra k A]
      (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜],
      (∀ i, Module.Finite k (𝒜 i)) → IsSemisimpleRing (𝒜 0) →
      (IsNoetherianRing A → Condition 𝒜) ∧
      (Condition 𝒜 → ∀ L L' : ModuleCat.{0} A, GradedSimple 𝒜 L → GradedSimple 𝒜 L' →
        ∀ i : ℕ, Module.Finite k (Abelian.Ext L L' i))) ∧
    (∃ (k A : Type) (_ : Field k) (_ : Ring A) (_ : Algebra k A)
      (𝒜 : ℕ → Submodule k A) (_ : GradedAlgebra 𝒜),
      (∀ i, Module.Finite k (𝒜 i)) ∧ IsSemisimpleRing (𝒜 0) ∧
      Condition 𝒜 ∧ ¬ IsNoetherianRing A) := by
  sorry

end OMA.S_mo_313055_c2
