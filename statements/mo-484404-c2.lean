-- corrects: mo-484404
import Mathlib

/-!
MathOverflow 484404 询问在 𝒪_Y ≅ f_*𝒪_X 时，怎样保证 f_* 把向量丛送到向量丛。

这里给出一个充分条件。设 Y 为 Noetherian 仿射概形，坐标环的整体维数至多为二。
在 X 上只需能将每个向量丛嵌入有限秩平凡丛，且商仍是向量丛。对商再用一次
这个条件就得到有限个线性方程。在开浸入情形，能用这样的方程描述向量丛
也是推前保持向量丛的必要条件。第二部分把判据用于任意域上的去心仿射平面。
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules

namespace OMA.S_mo_484404_c2

noncomputable abbrev trivialBundle (X : Scheme.{0}) (n : ℕ) : X.Modules :=
  SheafOfModules.free (R := X.ringCatSheaf) (Fin n)

/-- 有限秩局部自由层，允许秩随点变化。 -/
def VectorBundle {X : Scheme.{0}} (E : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    ∃ n : ℕ, Nonempty (E.restrict U.ι ≅ trivialBundle U.toScheme n)

/-- 每个向量丛都是某个有限秩平凡丛的子丛，商丛也局部自由。 -/
def HasBundleEmbeddings (X : Scheme.{0}) : Prop :=
  ∀ E : X.Modules, VectorBundle E →
    ∃ (m : ℕ) (Q : X.Modules), VectorBundle Q ∧
      ∃ p : trivialBundle X m ⟶ Q, Epi p ∧ Nonempty (E ≅ kernel p)

/-- 左正合列 0 → E → 𝒪^m → 𝒪^n，末项无需满射。 -/
def HasEquations {X : Scheme.{0}} (E : X.Modules) : Prop :=
  ∃ (m n : ℕ) (d : trivialBundle X m ⟶ trivialBundle X n), Nonempty (E ≅ kernel d)

/-- 仿射概形上的向量丛用有限生成投射模的伴随层刻画，同构在模层范畴中给出。 -/
def AffineBundle {R : CommRingCat.{0}} (F : (Spec R).Modules) : Prop :=
  ∃ P : ModuleCat.{0} R, Module.Finite R P ∧ Module.Projective R P ∧ Nonempty (F ≅ tilde P)

/-- 任意域上仿射平面的坐标环。 -/
noncomputable abbrev planeRing (k : Type) [Field k] : CommRingCat.{0} :=
  CommRingCat.of (Polynomial (Polynomial k))

/-- Spec k[x,y] 中的开子概形 D(y) ∪ D(x)。 -/
noncomputable def punctured (k : Type) [Field k] : (Spec (planeRing k)).Opens :=
  PrimeSpectrum.basicOpen (Polynomial.X : Polynomial (Polynomial k)) ⊔
    PrimeSpectrum.basicOpen (Polynomial.C (Polynomial.X : Polynomial k))

/-- 一般态射的充分条件、开浸入时的逆命题，以及去心平面上的逐丛判据。 -/
theorem main :
    (∀ (R : CommRingCat.{0}) [IsNoetherianRing R],
      (∀ M : ModuleCat.{0} R, HasProjectiveDimensionLE M 2) →
      ∀ (X : Scheme.{0}) (f : X ⟶ Spec R),
      IsIso (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) →
      let C := ∀ E : X.Modules, VectorBundle E → HasEquations E
      let B := ∀ E : X.Modules, VectorBundle E → AffineBundle ((pushforward f).obj E)
      (HasBundleEmbeddings X → C) ∧ (C → B) ∧ (IsOpenImmersion f → (B → C))) ∧
    (∀ (k : Type) [Field k],
      let U := punctured k
      IsIso (SheafOfModules.unitToPushforwardObjUnit U.ι.toRingCatSheafHom) ∧
      ∀ E : U.toScheme.Modules, VectorBundle E →
        (AffineBundle ((pushforward U.ι).obj E) ↔ HasEquations E)) := by sorry

end OMA.S_mo_484404_c2
