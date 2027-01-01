-- corrects: mo-343318
import Mathlib

namespace OMA.S_mo_343318_c2

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

abbrev Time := Set.Ici (0 : ℝ)
abbrev Length := Set.Ioi (0 : ℝ)

/-- 包含映射 A ↪ X 的映射路径纤维化在 x 上的纤维。Moore 路径长度为正，
取紧开拓扑。起点由路径在零处的值唯一确定，故省去冗余的起点坐标。 -/
abbrev Fiber {X : Type} [TopologicalSpace X] (A : Set X) (x : A) :=
  { p : C(Time, X) × Length //
    p.1 ⟨0, Set.mem_Ici.mpr le_rfl⟩ ∈ A ∧ ∀ t : Time, p.2.val ≤ t.val → p.1 t = x.val }

abbrev Z : AddCommGrpCat.{0} := AddCommGrpCat.of ℤ

noncomputable abbrev chains :=
  (singularChainComplexFunctor.{0} AddCommGrpCat.{0}).obj Z

noncomputable abbrev H (n : ℕ) :=
  (singularHomologyFunctor.{0} AddCommGrpCat.{0} n).obj Z

def incl {X : Type} [TopologicalSpace X] (A : Set X) : TopCat.of A ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- 整系数相对奇异同调，链复形为包含映射诱导的链映射的余核。 -/
noncomputable def relative {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ) :=
  (cokernel (chains.map (incl A))).homology n

def Comparison {X : Type} [TopologicalSpace X] (A : Set X) (x : A) (n : ℕ) : Prop :=
  Nonempty (relative A (n + 1) ≅ (H n).obj (TopCat.of (Fiber A x)))

/-!
MathOverflow 343318, https://mathoverflow.net/questions/343318

原题询问相对同调与包含映射的同伦纤维同调之间是否有降一次的同构，以及何时成立。
采用原题相对同伦群公式中的固定终点约定。以单点嵌入二维环面为例，
二阶相对同调与纤维的一阶同调不同构，两个次数均为正。

对所有 n ≥ 1，若 X 在 n 和 n+1 次的同调均为零，且纤维与 A 同伦等价，
则该同构成立。特别地，只需 X 可缩，对子空间 A 无须附加条件。
-/
theorem main :
    (¬ Comparison ({(1, 1)} : Set (Circle × Circle)) ⟨(1, 1), rfl⟩ 1) ∧
    (∀ (X : Type) [TopologicalSpace X] (A : Set X) (x : A) (n : ℕ), 0 < n →
      IsZero ((H (n + 1)).obj (TopCat.of X)) → IsZero ((H n).obj (TopCat.of X)) →
      Nonempty (ContinuousMap.HomotopyEquiv A (Fiber A x)) → Comparison A x n) ∧
    (∀ (X : Type) [TopologicalSpace X] [ContractibleSpace X]
      (A : Set X) (x : A) (n : ℕ), 0 < n → Comparison A x n) := by
  sorry

end OMA.S_mo_343318_c2
