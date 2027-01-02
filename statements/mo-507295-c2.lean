-- corrects: mo-507295
import Mathlib

/-!
# 对称不变的局部 Hodge 分解
https://mathoverflow.net/questions/507295

取定向坐标球并将其微分同胚地参数化为整个 E。以下场只在这张图中定义。
无须假定向量场完备，也不要求坐标球在群作用下整体不变。用所有局部流的
拉回不变性表达 Lie 导数为零。标架可随点变化，不假设平直性或 Maxwell 方程。

判据把问题分成单势的非齐次方程与齐次解对不变上同调的检测。
用代数对偶而非连续对偶，这样即使像不闭也能检测全部障碍。
另给出一点处两个互补分量决定不变场时的判据。规范部分同时适用于普通
标量规范、只准许不变标量的规范，以及只准许零函数时的严格唯一性。
-/
namespace OMA.S_mo_507295_c2

open scoped ContDiff
open ContinuousAlternatingMap

abbrev E := Fin 4 → ℝ
abbrev Alt (n : ℕ) := E [⋀^Fin n]→L[ℝ] ℝ
abbrev Form (n : ℕ) := E → Alt n
abbrev AlgebraOfFields := Submodule ℝ (E → E)

def FlowMap (Γ : AlgebraOfFields) (U : Set E) (f : E → E) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ ∞ f U ∧ IsPreconnected U ∧
    ∃ X ∈ Γ, ∃ (I : Set ℝ) (t : ℝ) (Φ : ℝ → E → E),
      IsOpen I ∧ Convex ℝ I ∧ 0 ∈ I ∧ t ∈ I ∧
      ∀ x ∈ U, Φ 0 x = x ∧ Φ t x = f x ∧
        ∀ s ∈ I, HasDerivAt (fun r => Φ r x) (X (Φ s x)) s

def InvariantForm (Γ : AlgebraOfFields) {n : ℕ} (η : Form n) : Prop :=
  ContDiff ℝ ∞ η ∧ ∀ U f, FlowMap Γ U f → ∀ x ∈ U,
    (η (f x)).compContinuousLinearMap (fderiv ℝ f x) = η x

abbrev Coframe := E → (E ≃L[ℝ] E)

noncomputable def metric (e : Coframe) (x u v : E) : ℝ :=
  -(e x u 0 * e x v 0) + e x u 1 * e x v 1 +
    e x u 2 * e x v 2 + e x u 3 * e x v 3

noncomputable def component (e : Coframe) (x : E) (B : Alt 2) (i j : Fin 4) : ℝ :=
  B ![(e x).symm (Pi.single i 1), (e x).symm (Pi.single j 1)]

/-- 正向正交余标架给出度量和定向。J 是该度量在二形式上的 Hodge 星。
最后两项记录局部流是等距变换及其在二形式上的自然性。 -/
structure Space where
  Γ : AlgebraOfFields
  finite : FiniteDimensional ℝ Γ
  smooth : ∀ X ∈ Γ, ContDiff ℝ ∞ X
  bracket : ∀ X ∈ Γ, ∀ Y ∈ Γ, VectorField.lieBracket ℝ X Y ∈ Γ
  e : Coframe
  regular : ContDiff ℝ ∞ (fun x => (e x).toContinuousLinearMap)
  J : E → Alt 2 →L[ℝ] Alt 2
  smoothJ : ContDiff ℝ ∞ J
  hodge : ∀ x B,
    component e x (J x B) 0 1 = component e x B 2 3 ∧
    component e x (J x B) 2 3 = -component e x B 0 1 ∧
    component e x (J x B) 0 2 = component e x B 3 1 ∧
    component e x (J x B) 3 1 = -component e x B 0 2 ∧
    component e x (J x B) 0 3 = component e x B 1 2 ∧
    component e x (J x B) 1 2 = -component e x B 0 3
  isometry : ∀ U f, FlowMap Γ U f → ∀ x ∈ U, ∀ u v,
    metric e (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) = metric e x u v
  natural : ∀ U f, FlowMap Γ U f → ∀ x ∈ U, ∀ B : Alt 2,
    (J (f x) B).compContinuousLinearMap (fderiv ℝ f x) =
      J x (B.compContinuousLinearMap (fderiv ℝ f x))

noncomputable def dual (S : Space) (F : Form 2) : Form 2 := fun x => S.J x (F x)

def Decomposition (S : Space) : Prop :=
  ∀ F : Form 2, InvariantForm S.Γ F → ∃ A C : Form 1, InvariantForm S.Γ A ∧ InvariantForm S.Γ C ∧
    F = extDeriv A + dual S (extDeriv C)

/-- 在不变复形中，d⋆d 的像覆盖全部恰当三形式。 -/
def Sources (S : Space) : Prop :=
  ∀ T : Form 3, (∃ F : Form 2, InvariantForm S.Γ F ∧ extDeriv F = T) →
    ∃ C : Form 1, InvariantForm S.Γ C ∧ extDeriv (dual S (extDeriv C)) = T

def Period (S : Space) (L : Form 2 →ₗ[ℝ] ℝ) : Prop :=
  ∀ A : Form 1, InvariantForm S.Γ A → L (extDeriv A) = 0

/-- 每个在不变二阶上同调上非零的泛函均能检测到某个齐次解的对偶场。 -/
def Detects (S : Space) : Prop :=
  ∀ L : Form 2 →ₗ[ℝ] ℝ, Period S L →
    (∃ B : Form 2, InvariantForm S.Γ B ∧ extDeriv B = 0 ∧ L B ≠ 0) →
    ∃ C : Form 1, InvariantForm S.Γ C ∧ extDeriv (dual S (extDeriv C)) = 0 ∧
      L (dual S (extDeriv C)) ≠ 0

/-- 反方向的非退化性。每个非零的齐次场都有非零的对偶上同调类。 -/
def Separated (S : Space) : Prop :=
  ∀ C : Form 1, InvariantForm S.Γ C → extDeriv (dual S (extDeriv C)) = 0 → extDeriv C ≠ 0 →
    ∃ L : Form 2 →ₗ[ℝ] ℝ, Period S L ∧ L (dual S (extDeriv C)) ≠ 0

def Gauge (P : Form 0 → Prop) (A : Form 1) : Prop :=
  ∃ φ : Form 0, ContDiff ℝ ∞ φ ∧ P φ ∧ extDeriv φ = A

def UniqueMod (S : Space) (P : Form 0 → Prop) : Prop :=
  ∀ A C B D : Form 1, InvariantForm S.Γ A → InvariantForm S.Γ C → InvariantForm S.Γ B → InvariantForm S.Γ D →
    extDeriv A + dual S (extDeriv C) = extDeriv B + dual S (extDeriv D) →
    Gauge P (A - B) ∧ Gauge P (C - D)

/-- 标量沿每个连通定义域上的局部流平移一个常数，常数可依赖于该流。 -/
def Shifts (S : Space) (φ : Form 0) : Prop :=
  ∀ U f, FlowMap S.Γ U f → ∃ c : Alt 0, Set.EqOn (φ ∘ f) (fun y => φ y + c) U

def ConstantScalar (φ : Form 0) : Prop := ∃ c : Alt 0, ∀ x, φ x = c

/-- 已知 φ 能使势 B 不变，刻画其他所有成功的规范及其模常数唯一性。 -/
def GaugeFixing (S : Space) : Prop :=
  ∀ (B : Form 1) (φ : Form 0), ContDiff ℝ ∞ φ → InvariantForm S.Γ (B + extDeriv φ) →
    (∀ ψ : Form 0, ContDiff ℝ ∞ ψ →
      (InvariantForm S.Γ (B + extDeriv ψ) ↔ Shifts S (ψ - φ))) ∧
    ((∀ ψ : Form 0, ContDiff ℝ ∞ ψ → InvariantForm S.Γ (B + extDeriv ψ) →
      ConstantScalar (ψ - φ)) ↔
     (∀ χ : Form 0, ContDiff ℝ ∞ χ → Shifts S χ → ConstantScalar χ))

def Determines (S : Space) (p : E) : Prop :=
  ∀ F : Form 2, InvariantForm S.Γ F → component S.e p (F p) 0 1 = 0 →
    component S.e p (F p) 2 3 = 0 → F = 0

theorem main : ∀ S : Space,
    (Decomposition S ↔ Sources S ∧ Detects S) ∧
    (∀ P : Form 0 → Prop, UniqueMod S P ↔
      (∀ A : Form 1, InvariantForm S.Γ A → extDeriv A = 0 → Gauge P A) ∧ Separated S) ∧
    GaugeFixing S ∧
    (∀ p : E, Determines S p → (∃ F : Form 2, InvariantForm S.Γ F ∧ F ≠ 0) →
      (Decomposition S ↔ ∃ A : Form 1, InvariantForm S.Γ A ∧ extDeriv A ≠ 0)) := by sorry

end OMA.S_mo_507295_c2
