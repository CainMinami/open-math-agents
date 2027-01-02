-- corrects: arxiv-1904.13284
import Mathlib

/-!
# Frobenius 扩张与无界导出范畴的内射生成性

Charley Cummings, *Ring Constructions and Generation of the Unbounded Derived
Module Category*, https://arxiv.org/abs/1904.13284, Definitions 2.1, 2.5,
Theorem 1.1(ii), Lemma 5.2(i), Definition 5.3 与 Example 5.4。

取任意含幺环及右模，借助对环实现。沿 f 的限制标量函子总以余诱导为右伴随。
这里以余诱导同时也是其左伴随来刻画 Frobenius 扩张。
正向无须附加条件。反向使用 A 作为右 B 模是生成元的等价表述，
即 Hom_B(A, -) 忠实。特别地，此条件适用于非零秩自由 Frobenius 扩张。
最后的等价直接处理 Example 5.8 的 A ⋉ A，无须交换性或额外的同调维数条件。

用所有包含内射模的局部化子范畴刻画最小者。模范畴中直和正合，
故 D 中任意小直和由复形逐项直和计算。下列定义显式列出局部化子范畴
的两个标准闭包性质，依据是文中 Lemma 2.2 和 Rickard 的 *Unbounded
derived categories and the finitistic dimension conjecture* 中的
Proposition 2.1(e,g,h) 及 Proposition 2.2 的证明。
其一是对直和项封闭。其二是若 K 的各项和非负次数的循环模都在其中，则 K 也在其中。
后者因为每个 n ≥ 0 的好截断 τ≤n K 是各项在其中的上有界复形，
可由有限段取顺序同伦余极限得到，再对 n 取顺序同伦余极限即得 K。
-/

namespace OMA.S_arxiv_1904_13284_c2

open CategoryTheory CategoryTheory.Limits

abbrev RightMod (R : Type) [Ring R] := ModuleCat.{0} Rᵐᵒᵖ

section
variable (C : Type 1) [Category.{0} C] [Abelian C] [HasDerivedCategory.{1} C]

def Localising (P : ObjectProperty (DerivedCategory C)) : Prop :=
  P.IsTriangulated ∧ P.IsStableUnderRetracts ∧
  (∀ (ι : Type) (D : Discrete ι ⥤ CochainComplex C ℤ) (c : Cocone D),
    IsColimit c → (∀ i, P (DerivedCategory.Q.obj (D.obj i))) →
    P (DerivedCategory.Q.obj c.pt)) ∧
  (∀ K : CochainComplex C ℤ,
    (∀ i, P ((DerivedCategory.singleFunctor C 0).obj (K.X i))) →
    (∀ i : ℤ, 0 ≤ i →
      P ((DerivedCategory.singleFunctor C 0).obj (kernel (K.d i (i + 1))))) →
    P (DerivedCategory.Q.obj K))

def GeneratedByInjectives : Prop :=
  ∀ P : ObjectProperty (DerivedCategory C), Localising C P →
    (∀ I : C, Injective I → P ((DerivedCategory.singleFunctor C 0).obj I)) →
    ∀ X : DerivedCategory C, P X

end

def InjectivesGenerate (R : Type) [Ring R] : Prop :=
  letI := HasDerivedCategory.standard (RightMod R)
  GeneratedByInjectives (RightMod R)

theorem main :
    (∀ (B A : Type) [Ring B] [Ring A] (f : B →+* A),
      Nonempty (ModuleCat.coextendScalars.{0,0,0} f.op ⊣ ModuleCat.restrictScalars.{0} f.op) →
      (InjectivesGenerate B → InjectivesGenerate A) ∧
      ((ModuleCat.coextendScalars.{0,0,0} f.op).Faithful →
        InjectivesGenerate A → InjectivesGenerate B)) ∧
    (∀ (A : Type) [Ring A], InjectivesGenerate A ↔
      InjectivesGenerate (TrivSqZeroExt A A)) := by sorry

end OMA.S_arxiv_1904_13284_c2
