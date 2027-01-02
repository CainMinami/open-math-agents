-- corrects: mo-337462
import Mathlib

/-!
MathOverflow 337462.  在固定的 R-概形 X 和可逆层 L 上比较两种 Proj 点数据。
取任意平凡化 L 的仿射开覆盖，允许无限多个开集。A i 是各开集的坐标环，
相容的 R 代数结构给出到 Spec R 的态射。过渡函数 g 把 j 坐标变到 i 坐标。
重叠区不要求仿射。

分次同态按齐次分量书写。绝对情形中，L 的 n 次张量幂的全局截面由满足
g^n 粘合条件的局部函数族表示。相对情形中，拉回的第 n 次分量在仿射片上
对应 A i ⊗[R] D n。检验粘合及乘法只需在生成元 1 ⊗ x 上检验。
一次分量的生成和满射均可在这些仿射片上判定。
求值公式逐截面保持坐标，因而也与更换标架及线丛同构相容。
-/
namespace OMA.S_mo_337462_c2
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
  {I : Type} {A : I → Type} [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]

structure Charts (R : Type) [CommRing R] (A : I → Type) [∀ i, CommRing (A i)]
    [∀ i, Algebra R (A i)] where
  X : Scheme.{0}
  U : I → X.Opens
  cover : iSup U = ⊤
  affine : ∀ i, IsAffineOpen (U i)
  coord : ∀ i, A i ≃+* Γ(X, U i)
  base : ∀ i j (r : R),
    X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op
      (coord i (algebraMap R (A i) r)) =
    X.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op
      (coord j (algebraMap R (A j) r))
  g : ∀ i j, Γ(X, U i ⊓ U j)ˣ
  cocycle : ∀ i j k (V : X.Opens) (hi : V ≤ U i) (hj : V ≤ U j) (hk : V ≤ U k),
    X.presheaf.map (homOfLE (le_inf hi hj)).op (g i j).val *
    X.presheaf.map (homOfLE (le_inf hj hk)).op (g j k).val =
    X.presheaf.map (homOfLE (le_inf hi hk)).op (g i k).val

def Section (C : Charts R A) (n : ℕ) (v : ∀ i, A i) : Prop :=
  ∀ i j, C.X.presheaf.map (homOfLE (inf_le_left : C.U i ⊓ C.U j ≤ C.U i)).op
    (C.coord i (v i)) = (C.g i j).val ^ n *
    C.X.presheaf.map (homOfLE (inf_le_right : C.U i ⊓ C.U j ≤ C.U j)).op
      (C.coord j (v j))

variable (D : ℕ → Submodule R S) [GradedAlgebra D] (C : Charts R A)

def Absolute :=
  { p : ∀ n i, D n →ₗ[R] A i //
    (∀ n (x : D n), Section C n (fun i => p n i x)) ∧
    (∀ i, p 0 i ⟨1, SetLike.GradedOne.one_mem⟩ = 1) ∧
    (∀ m n (x : D m) (y : D n) i,
      p (m+n) i ⟨x.val * y.val, SetLike.GradedMul.mul_mem x.property y.property⟩ =
        p m i x * p n i y) ∧
    (∀ i, Submodule.span (A i) (Set.range (p 1 i)) = ⊤) }

def Relative :=
  { q : ∀ n i, A i ⊗[R] D n →ₗ[A i] A i //
    (∀ n (x : D n), Section C n (fun i => q n i (1 ⊗ₜ[R] x))) ∧
    (∀ i, q 0 i (1 ⊗ₜ[R] (⟨1, SetLike.GradedOne.one_mem⟩ : D 0)) = 1) ∧
    (∀ m n (x : D m) (y : D n) i,
      q (m+n) i (1 ⊗ₜ[R] (⟨x.val * y.val,
        SetLike.GradedMul.mul_mem x.property y.property⟩ : D (m+n))) =
        q m i (1 ⊗ₜ[R] x) * q n i (1 ⊗ₜ[R] y)) ∧
    (∀ i, Function.Surjective (q 1 i)) }

theorem main :
    ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
      {I : Type} {A : I → Type} [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
      (D : ℕ → Submodule R S) [GradedAlgebra D] (C : Charts R A)
      [IsNoetherianRing R] (hR : Function.Injective (algebraMap R S))
    (hzero : ∀ s : S, s ∈ D 0 ↔ s ∈ Set.range (algebraMap R S))
    (hgen : Algebra.adjoin R (D 1 : Set S) = ⊤),
    ∃ e : Absolute D C ≃ Relative D C, ∀ p n i (a : A i) (x : D n),
      (e p).val n i (a ⊗ₜ[R] x) = a * p.val n i x := by sorry

end OMA.S_mo_337462_c2
