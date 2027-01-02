-- corrects: mo-513950
import Mathlib

/-!
# 相对切层、基变换与投影的微分

原题 https://mathoverflow.net/questions/513950

文献依据为 EGA IV₄, 16.4.5, 16.5.7, 16.5.10–12。特别地，(16.5.10.2)
给出的方向是 p* T → T'，16.5.11(ii) 给出可逆性。下面用平方零加厚上的点
定义投影的微分，证明它是这个同构的逆，并给出不加局部自由假设时的反例。
-/

namespace OMA.S_mo_513950_c2

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

noncomputable section

variable {A B : Type} [CommRing A] [CommRing B]
  {M : Type} [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]
  {N : Type} [AddCommGroup N] [Module B N] [Module Bᵐᵒᵖ N] [IsCentralScalar B N]

/-- 线性映射诱导的分裂平方零加厚之间的态射。 -/
def change [Algebra A B] [Module A N] [IsScalarTower A B N] (l : M →ₗ[A] N) :
    Spec (.of (TrivSqZeroExt B N)) ⟶ Spec (.of (TrivSqZeroExt A M)) :=
  Spec.map (CommRingCat.ofHom (show TrivSqZeroExt A M →+* TrivSqZeroExt B N from
    { toFun := fun z => (algebraMap A B z.fst, l z.snd)
      map_zero' := TrivSqZeroExt.ext (map_zero _) (map_zero _)
      map_one' := TrivSqZeroExt.ext (map_one _) (map_zero _)
      map_add' := fun x y => TrivSqZeroExt.ext (map_add _ _ _) (map_add _ _ _)
      map_mul' := fun x y => TrivSqZeroExt.ext (map_mul _ _ _) (by
        change l (x * y).snd = algebraMap A B x.fst • l y.snd +
          MulOpposite.op (algebraMap A B y.fst) • l x.snd
        simp [TrivSqZeroExt.snd_mul, algebraMap_smul]) }))

def zeroSection (A M : Type) [CommRing A] [AddCommGroup M] [Module A M]
    [Module Aᵐᵒᵖ M] [IsCentralScalar A M] :
    Spec (.of A) ⟶ Spec (.of (TrivSqZeroExt A M)) :=
  Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom A A M).toRingHom)

def retract (A M : Type) [CommRing A] [AddCommGroup M] [Module A M]
    [Module Aᵐᵒᵖ M] [IsCentralScalar A M] :
    Spec (.of (TrivSqZeroExt A M)) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom A M))

variable {X Y X' Y' : Scheme.{0}}

/-- 在 x 处取值的相对余切层 M = x*Ω，按其泛性质给出。
对每个 A-代数 B 和 B-模 N，所有相对提升唯一地由 A-线性映射 M → N 分类。 -/
def IsCotangent (f : X ⟶ Y) (x : Spec (.of A) ⟶ X)
    (u : Spec (.of (TrivSqZeroExt A M)) ⟶ X) : Prop :=
  zeroSection A M ≫ u = x ∧ u ≫ f = retract A M ≫ x ≫ f ∧
  ∀ (B : Type) [CommRing B] [Algebra A B] (N : Type) [AddCommGroup N]
    [Module B N] [Module Bᵐᵒᵖ N] [IsCentralScalar B N] [Module A N] [IsScalarTower A B N]
    (t : Spec (.of (TrivSqZeroExt B N)) ⟶ X),
    zeroSection B N ≫ t = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ x →
    t ≫ f = retract B N ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ x ≫ f →
    ∃! l : M →ₗ[A] N, change (B := B) l ≫ u = t

/-- 拉回对偶到拉回之对偶的典范映射。 -/
def dualPull (A B M : Type) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] :
    B ⊗[A] Module.Dual A M →ₗ[B] Module.Dual B (B ⊗[A] M) :=
  (LinearMap.liftBaseChangeEquiv B).toLinearMap.comp
    (IsBaseChange.linearMapRightBaseChangeHom B M (Algebra.linearMap A B))

/-- 在任意概形笛卡尔方块、任意相容的仿射测试点上，j 是投影诱导的余切映射。
有限投射正是在仿射上有限秩局部自由的条件。等式右侧是将对偶数点与 p 复合。
最后一项取 ℤ[ε]/(ε²) 沿 ℤ → 𝔽₂ 基变换，检验实际 Kähler 微分的对偶。 -/
theorem main :
    (∀ {X Y X' Y' : Scheme.{0}} (p : X' ⟶ X) (q : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y),
      IsPullback p q f g →
      ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
        (x : Spec (.of A) ⟶ X) (z : Spec (.of B) ⟶ X'),
        z ≫ p = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ x →
      ∀ (M N : Type) [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]
        [AddCommGroup N] [Module B N] [Module Bᵐᵒᵖ N] [IsCentralScalar B N]
        [Module A N] [IsScalarTower A B N]
        (u : Spec (.of (TrivSqZeroExt A M)) ⟶ X) (v : Spec (.of (TrivSqZeroExt B N)) ⟶ X'),
        IsCotangent f x u → IsCotangent q z v →
        ∃! j : M →ₗ[A] N, change (B := B) j ≫ u = v ≫ p ∧
          ∃ h : IsBaseChange B j,
            Module.Finite A M → Module.Projective A M →
            ∃ dp : Module.Dual B N ≃ₗ[B] (B ⊗[A] Module.Dual A M),
              (∀ θ, dualPull A B M (dp θ) = h.equiv.dualMap θ) ∧
              ∀ θ w, dp θ = w ↔
                change (B := B) θ ≫ v ≫ p =
                  change (B := B) (((dualPull A B M w).restrictScalars A).comp
                    (TensorProduct.mk A B M 1)) ≫ u) ∧
    (let A := DualNumber ℤ
     let S := ZMod 2
     let B := S ⊗[ℤ] A
     letI : Algebra A B := Algebra.TensorProduct.rightAlgebra
     ¬ Function.Surjective
       ((KaehlerDifferential.tensorKaehlerEquiv ℤ S A B).symm.dualMap.toLinearMap.comp
         (dualPull A B Ω[A⁄ℤ]))) := by
  sorry

end
end OMA.S_mo_513950_c2
