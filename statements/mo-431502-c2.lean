-- corrects: mo-431502
import Mathlib

namespace OMA.S_mo_431502_c2

open Set
open scoped Manifold ContDiff unitInterval Real
noncomputable section

abbrev Loop (S : Type) [TopologicalSpace S] := C(Circle, S)

variable {S : Type} [TopologicalSpace S]

def freeHomotopy (S : Type) [TopologicalSpace S] : Setoid (Loop S) where
  r := ContinuousMap.Homotopic
  iseqv := ContinuousMap.Homotopic.equivalence

abbrev FreeLoop (S : Type) [TopologicalSpace S] := Quotient (freeHomotopy S)

def loopClass (a : Loop S) : FreeLoop S := Quotient.mk _ a

def basedLoop (a : Loop S) (s : Circle) : Path (a s) (a s) where
  toFun t := a (s * Circle.exp (2 * π * (t : ℝ)))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

def closePath {p : S} (a : Path p p) : Loop S := by
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let f : ℝ → S := fun r => a (projIcc 0 1 zero_le_one r)
  let g : C(AddCircle (1 : ℝ), S) :=
    ⟨AddCircle.liftIco 1 0 f, AddCircle.liftIco_zero_continuous (by simp [f])
      (a.continuous.comp continuous_projIcc).continuousOn⟩
  let e := (AddCircle.homeomorphCircle one_ne_zero).symm
  exact g.comp ⟨e, e.continuous⟩

def joinedLoop (a b : Loop S) (s t : Circle) (h : a s = b t) : Loop S :=
  closePath ((basedLoop a s).trans ((basedLoop b t).cast h h))

variable {H : Type} [TopologicalSpace H] (M : ModelWithCorners ℝ ℂ H) [ChartedSpace H S]

def OrientedCharts (S : Type) [TopologicalSpace S] [ChartedSpace H S] : Prop :=
  ∀ i j p : S, p ∈ (chartAt H i).source → p ∈ (chartAt H j).source →
    0 < (fderivWithin ℝ (extChartAt M j ∘ (extChartAt M i).symm)
      (range M) (extChartAt M i p)).toLinearMap.det

def velocity (a : Loop S) (s : Circle) (p : S) : ℂ :=
  deriv (fun r : ℝ => extChartAt M p (a (s * Circle.exp r))) 0

def ImmersedLoop (a : Loop S) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ) M ∞ (fun r : ℝ => a (Circle.exp r)) ∧
    ∀ s, velocity M a s (a s) ≠ 0

def crossingDet (v w : ℂ) : ℝ := v.re * w.im - v.im * w.re

def IsFigureEight (a : Loop S) : Prop :=
  range a ⊆ M.interior S ∧ ImmersedLoop M a ∧ ∃ s t : Circle,
    s ≠ t ∧ a s = a t ∧ crossingDet (velocity M a s (a s)) (velocity M a t (a s)) ≠ 0 ∧
    ∀ u v : Circle, u ≠ v → a u = a v → (u = s ∧ v = t) ∨ (u = t ∧ v = s)

def intersections (a b : Loop S) : Set (Circle × Circle) := {st | a st.1 = b st.2}

def GenericPair (a b : Loop S) : Prop :=
  ImmersedLoop M a ∧ ImmersedLoop M b ∧
    range a ⊆ M.interior S ∧ range b ⊆ M.interior S ∧
    ∀ st ∈ intersections a b,
      crossingDet (velocity M a st.1 (a st.1)) (velocity M b st.2 (a st.1)) ≠ 0 ∧
      (∀ u, a u = a st.1 → u = st.1) ∧ (∀ v, b v = b st.2 → v = st.2)

def intersectionTerm (a b : Loop S) (st : intersections a b) : FreeLoop S →₀ ℤ := by
  classical
  let p := a st.val.1
  let d := crossingDet (velocity M a st.val.1 p) (velocity M b st.val.2 p)
  let c := joinedLoop a b st.val.1 st.val.2 st.property
  exact Finsupp.single (loopClass c) (if 0 < d then 1 else -1)

/-- Goldman 括号的有符号交点公式。由括号的同伦不变性，可任选一对位于曲面
内部的一般位置代表计算。两个类相同时也按同一公式计算。 -/
def GoldmanBracketZero (x y : FreeLoop S) : Prop :=
  ∃ a b : Loop S, loopClass a = x ∧ loopClass b = y ∧ GenericPair M a b ∧
    ∃ points : Finset (intersections a b), (∀ st, st ∈ points) ∧
      (∑ st ∈ points, intersectionTerm M a b st) = 0

/--
Sumanta, https://mathoverflow.net/questions/431502.
考虑原题明确提出的八字曲线情形。曲面以实二维向量空间 ℂ 为模型空间，
取定向相容的光滑坐标。即使曲面有边界，固定的八字曲线也须完全位于内部。
若其自由同伦类没有简单代表，它与任一类的 Goldman 括号为零，是否等价于
该类有一个代表避开这条固定的八字曲线？
-/
theorem main : ∀ (H : Type) [TopologicalSpace H] (M : ModelWithCorners ℝ ℂ H)
    (S : Type) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ConnectedSpace S] [ChartedSpace H S] [IsManifold M ∞ S]
    (orientation : OrientedCharts M S) (α : Loop S) (y : FreeLoop S)
    (figureEight : IsFigureEight M α)
    (noSimple : ¬ ∃ γ : Loop S, loopClass γ = loopClass α ∧ Topology.IsEmbedding γ),
    GoldmanBracketZero M (loopClass α) y ↔
      ∃ β : Loop S, loopClass β = y ∧ Disjoint (range β) (range α) := by sorry

end
end OMA.S_mo_431502_c2
