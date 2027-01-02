-- corrects: mo-349368
import Mathlib

/-!
MathOverflow 349368，Steve Costenoble 的回答。
https://mathoverflow.net/questions/349368/equivariant-coefficient-ring-action-on-singular-cohomology

在自由作用给出可数化主丛的通常范围内讨论。单凭非紧 Lie 群作用的自由性，
不能保证轨道投影是主丛。结论适用于一般拓扑群及空间，包含流形上的主丛情形。

用整数奇异链复形到仅在 n 次处为 R 的复形的链映射同伦类表示 Hⁿ。
这样的链映射就是 n 次上闭链，链同伦恰好将相差上边缘的上闭链等同。
逐度确定系数环同态，并用奇异上闭链的 Alexander–Whitney 公式刻画杯积。
若 c 分类 X → X/G，则在 q* 的识别下，a 对 x 的作用是 c*(a) ∪ x。
-/

namespace OMA.S_mo_349368_c2

open CategoryTheory AlgebraicTopology Topology
noncomputable section

def chains : TopCat.{0} ⥤ HomotopyCategory AddCommGrpCat.{0} (ComplexShape.down ℕ) :=
  (singularChainComplexFunctor AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℤ) ⋙
    HomotopyCategory.quotient _ _

def H (R : Type) [Ring R] (n : ℕ) (Y : Type) [TopologicalSpace Y] :=
  chains.obj (TopCat.of Y) ⟶
    (HomotopyCategory.quotient AddCommGrpCat.{0} (ComplexShape.down ℕ)).obj
      ((HomologicalComplex.single _ _ n).obj (AddCommGrpCat.of R))

def pull {R : Type} [Ring R] {n : ℕ} {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Y, Z)) (a : H R n Z) : H R n Y :=
  chains.map (TopCat.ofHom f) ≫ a

section Products
open Simplicial

abbrev singular (Y : Type) [TopologicalSpace Y] := TopCat.toSSet.obj (TopCat.of Y)

abbrev ZChain (S : SSet.{0}) := S.chainComplex (AddCommGrpCat.of ℤ)

abbrev Concentrated (R : Type) [Ring R] (n : ℕ) :=
  (HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.down ℕ) n).obj (AddCommGrpCat.of R)

abbrev Cocycle (R : Type) [Ring R] (n : ℕ) (S : SSet.{0}) :=
  ZChain S ⟶ Concentrated R n

def cohomClass {R : Type} [Ring R] {n : ℕ} {Y : Type} [TopologicalSpace Y]
    (a : Cocycle R n (singular Y)) : H R n Y :=
  (HomotopyCategory.quotient _ _).map a

/-- 在奇异单形对应的自由生成元上取值。 -/
def value {R : Type} [Ring R] {n : ℕ} {S : SSet.{0}}
    (a : Cocycle R n S) (σ : S _⦋n⦌) : R :=
  (S.ιChainComplex (R := AddCommGrpCat.of ℤ) σ ≫ a.f n ≫
    (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) n (AddCommGrpCat.of R)).hom) (1 : ℤ)

/-- Alexander–Whitney 公式取前 i 维面和后 j 维面，两者共用顶点 i。 -/
def aw {R : Type} [Ring R] {S : SSet.{0}} {i j : ℕ}
    (a : S _⦋i⦌ → R) (b : S _⦋j⦌ → R) (σ : S _⦋i + j⦌) : R :=
  a (S.map (SimplexCategory.subinterval 0 i (by omega : 0 + i ≤ i + j)).op σ) *
  b (S.map (SimplexCategory.subinterval i j le_rfl).op σ)

/-- 杯积的图像。三个上同调类有满足 Alexander–Whitney 公式的上闭链代表元。 -/
def Cup {R : Type} [Ring R] {i j : ℕ} {Y : Type} [TopologicalSpace Y]
    (a : H R i Y) (b : H R j Y) (z : H R (i + j) Y) : Prop :=
  ∃ (A : Cocycle R i (singular Y)) (B : Cocycle R j (singular Y))
    (Z : Cocycle R (i + j) (singular Y)),
      cohomClass A = a ∧ cohomClass B = b ∧ cohomClass Z = z ∧
      value Z = aw (value A) (value B)

end Products

abbrev Base (G X : Type) [Group G] [MulAction G X] := Quotient (MulAction.orbitRel G X)

def proj (G : Type) [Group G] {X : Type} [TopologicalSpace X] [MulAction G X] :
    C(X, Base G X) :=
  ⟨Quotient.mk _, continuous_quot_mk⟩

def Equivariant (G : Type) [Group G] {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
    [MulAction G X] [MulAction G E] (f : C(X, E)) : Prop :=
  ∀ (g : G) (x : X), f (g • x) = g • f x

def onBase (G : Type) [Group G] {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
    [MulAction G X] [MulAction G E] (f : C(X, E)) (hf : Equivariant G f) :
    C(Base G X, Base G E) :=
  let h : ∀ a b, MulAction.orbitRel G X a b → proj G (f a) = proj G (f b) := by
    rintro _ b ⟨g, rfl⟩
    rw [hf g b]
    exact Quotient.sound ⟨g, rfl⟩
  ⟨Quotient.lift (fun a => proj G (f a)) h, continuous_quot_lift h
    ((proj G).continuous.comp f.continuous)⟩

/-- 自由作用，配备局部有限的不变余零集覆盖，每片有连续的等变群坐标。
群坐标 u 给出局部截面 [x] ↦ (u x)⁻¹ • x。 -/
def NumerablePrincipal (G X : Type) [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] : Prop :=
  (∀ x : X, Function.Injective (fun g : G => g • x)) ∧
  ∃ (ι : Type) (w : ι → C(X, ℝ)),
    (∀ i (g : G) x, w i (g • x) = w i x) ∧
    LocallyFinite (fun i => {x | w i x ≠ 0}) ∧
    (∀ x, ∃ i, w i x ≠ 0) ∧
    ∀ i, ∃ u : X → G, ContinuousOn u {x | w i x ≠ 0} ∧
      ∀ (g : G) x, w i x ≠ 0 → u (g • x) = g * u x

/-- 万有主丛的等变同伦泛性质。 -/
def Universal (G E : Type) [Group G] [TopologicalSpace G] [TopologicalSpace E]
    [MulAction G E] : Prop :=
  NumerablePrincipal G E ∧
  ∀ (Y : Type) [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y],
    NumerablePrincipal G Y →
    (∃ f : C(Y, E), Equivariant G f) ∧
    ∀ f k : C(Y, E), Equivariant G f → Equivariant G k →
      ∃ F : f.Homotopy k, ∀ t (g : G) y, F (t, g • y) = g • F (t, y)

/-- 分类映射要求 X 到拉回空间的自然等变映射是同胚。 -/
def Classifies (G X E : Type) [Group G] [TopologicalSpace X] [TopologicalSpace E]
    [MulAction G X] [MulAction G E] (c : C(Base G X, Base G E)) : Prop :=
  ∃ f : C(X, E), Equivariant G f ∧ ∃ h : ∀ x, c (proj G x) = proj G (f x),
    IsHomeomorph (fun x => (⟨(proj G x, f x), h x⟩ :
      {z : Base G X × E | c z.1 = proj G z.2}))

abbrev Borel (G X E : Type) [Group G] [MulAction G X] [MulAction G E] :=
  Base G (X × E)

def q (G X E : Type) [Group G] [TopologicalSpace X] [TopologicalSpace E]
    [MulAction G X] [MulAction G E] : C(Borel G X E, Base G X) :=
  onBase G (ContinuousMap.fst : C(X × E, X)) (fun _ _ => rfl)

def p (G X E : Type) [Group G] [TopologicalSpace X] [TopologicalSpace E]
    [MulAction G X] [MulAction G E] : C(Borel G X E, Base G E) :=
  onBase G (ContinuousMap.snd : C(X × E, E)) (fun _ _ => rfl)

theorem main :
    ∀ (G X E : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
      [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E],
      NumerablePrincipal G X → Universal G E →
      (∃ c, Classifies G X E c) ∧
      ∀ (c : C(Base G X, Base G E)), Classifies G X E c →
        ∀ (R : Type) [Ring R],
          (∀ n, Function.Bijective (pull (R := R) (n := n) (q G X E)) ∧
            ∀ a : H R n (Base G E), pull (q G X E) (pull c a) = pull (p G X E) a) ∧
          ∃ cup : ∀ {Y : Type} [TopologicalSpace Y] {i j : ℕ},
              H R i Y → H R j Y → H R (i + j) Y,
            (∀ (Y : Type) [TopologicalSpace Y] (i j : ℕ)
              (a : H R i Y) (b : H R j Y) (z : H R (i + j) Y),
              Cup a b z ↔ z = cup a b) ∧
            ∀ (i j : ℕ) (a : H R i (Base G E)) (x : H R j (Base G X)),
              pull (q G X E) (cup (pull c a) x) =
                cup (pull (p G X E) a) (pull (q G X E) x) := by sorry

end
end OMA.S_mo_349368_c2
