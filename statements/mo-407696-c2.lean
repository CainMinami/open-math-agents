-- corrects: mo-407696
import Mathlib

/-!
# 连通性不同的平面曲线有微分同胚的补空间

回应 https://mathoverflow.net/questions/407696 的例子族。
在 ℂ² 中，两边都删去直线 x = 0。第一边还删去共点直线 y = a x，
第二边还删去双曲线 x y = a，其中 a 遍历任意非空有限非零参数集。
被删集合的连通性不同，故任何环境自同胚都不能把一边带到另一边。
但两个补空间作为实四维光滑流形却微分同胚。
-/
namespace OMA.S_mo_407696_c2

open scoped Manifold ContDiff
open Set

def pencil (A : Set ℂ) : Set (ℂ × ℂ) :=
  {p | p.1 = 0} ∪ ⋃ a ∈ A, {p | p.2 = a * p.1}

def fibers (A : Set ℂ) : Set (ℂ × ℂ) :=
  {p | p.1 = 0} ∪ {p | p.1 * p.2 ∈ A}

def linearComplement (A : Set ℂ) (h : A.Finite) : TopologicalSpace.Opens (ℂ × ℂ) :=
  ⟨(pencil A)ᶜ, (IsClosed.union (isClosed_eq continuous_fst continuous_const)
    (h.isClosed_biUnion fun _ _ => isClosed_eq continuous_snd
      (continuous_const.mul continuous_fst))).isOpen_compl⟩

def fiberComplement (A : Set ℂ) (h : A.Finite) : TopologicalSpace.Opens (ℂ × ℂ) :=
  ⟨(fibers A)ᶜ, (IsClosed.union (isClosed_eq continuous_fst continuous_const)
    (h.isClosed.preimage (continuous_fst.mul continuous_snd))).isOpen_compl⟩

theorem main :
    ∀ (A : Set ℂ) (h : A.Finite), A.Nonempty → 0 ∉ A →
      IsConnected (pencil A) ∧ ¬ IsPreconnected (fibers A) ∧
      Nonempty (Diffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ)
        (linearComplement A h) (fiberComplement A h) ∞) := by
  sorry

end OMA.S_mo_407696_c2
