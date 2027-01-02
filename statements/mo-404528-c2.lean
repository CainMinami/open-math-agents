-- corrects: mo-404528
import Mathlib

/-!
# 有限群的缩放极限
原题 https://mathoverflow.net/questions/404528

采用题中给定标号的观点。每个有限群任取编号，等价地在 Fin n 上给出群结构。
独立均匀抽取 k 个元素，记录所有群字取值的缩放编号。自由群的同一个元素只用
一个坐标，因而不同括号的连乘、约消等恒等式在极限中仍然成立。原题的三维
乘法图测度正是二元抽样中 x、y、xy 三个坐标的边缘分布。

定理给出全部可实现极限组成的紧空间，以及任意阶数趋向无穷的群列的共同
收敛子列。极限满足生成元独立均匀、自由基变换不变、分块相容且独立。
乘法图极限的三个二维边缘分布都是均匀乘积测度。
这里允许随机极限，不要求三维测度仍支撑在单值运算的图上。
-/

namespace OMA.S_mo_404528_c2
open MeasureTheory Filter Topology
open scoped unitInterval
noncomputable section

structure Table where
  size : ℕ
  pos : 0 < size
  law : Group (Fin size)

abbrev Words (k : ℕ) := FreeGroup (Fin k)
abbrev Labels (k : ℕ) := Words k → I
abbrev Profile := (k : ℕ) → ProbabilityMeasure (Labels k)

def scale (n : ℕ) (i : Fin n) : I :=
  ⟨(i.val : ℝ) / n, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one (by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt : (0 : ℝ) < n)).2
      (by exact_mod_cast i.isLt.le)⟩

def observation (T : Table) (k : ℕ) (a : Fin k → Fin T.size) : Labels k :=
  letI := T.law
  fun w => scale T.size (FreeGroup.lift a w)

def uniformLaw (A : Type) [Fintype A] [Nonempty A] [MeasurableSpace A] :
    ProbabilityMeasure A := ⟨(PMF.uniformOfFintype A).toMeasure, by infer_instance⟩

def profile (T : Table) : Profile :=
  letI := T.law
  fun k => (uniformLaw (Fin k → Fin T.size)).map
    (measurable_of_finite (observation T k)).aemeasurable

def generators (k : ℕ) (z : Labels k) : Fin k → I := fun i => z (FreeGroup.of i)

def changeBasis (k : ℕ) (e : Words k ≃* Words k) (z : Labels k) : Labels k :=
  fun w => z (e w)

def blocks (k l : ℕ) (z : Labels (k+l)) : Labels k × Labels l :=
  (fun w => z (FreeGroup.map (Fin.castAdd l) w),
   fun w => z (FreeGroup.map (Fin.natAdd k) w))

def triple (z : Labels 2) : I × I × I :=
  (z (FreeGroup.of 0), z (FreeGroup.of 1), z (FreeGroup.of 0 * FreeGroup.of 1))

def multiplication (P : Profile) : ProbabilityMeasure (I × I × I) :=
  (P 2).map (show Continuous triple by unfold triple; fun_prop).measurable.aemeasurable

def PairProjection (p : I × I × I → I × I) : Prop :=
  p = (fun t => (t.1, t.2.1)) ∨ p = (fun t => (t.1, t.2.2)) ∨
  p = (fun t => (t.2.1, t.2.2))

def Coherent (P : Profile) : Prop :=
  (∀ k, (P k).toMeasure.map (generators k) =
    Measure.pi (fun _ : Fin k => (volume : Measure I))) ∧
  (∀ k (e : Words k ≃* Words k),
    (P k).toMeasure.map (changeBasis k e) = (P k).toMeasure) ∧
  (∀ k l, (P (k+l)).toMeasure.map (blocks k l) =
    (P k).toMeasure.prod (P l).toMeasure) ∧
  (∀ p, PairProjection p → (multiplication P).toMeasure.map p =
    (volume : Measure I).prod (volume : Measure I))

theorem main : ∃ K : Set Profile, K.Nonempty ∧ IsCompact K ∧
    (∀ P, P ∈ K ↔ ∃ u : ℕ → Table, Tendsto (fun n => (u n).size) atTop atTop ∧
      Tendsto (fun n => profile (u n)) atTop (𝓝 P)) ∧
    (∀ P ∈ K, Coherent P) ∧
    (∀ u : ℕ → Table, Tendsto (fun n => (u n).size) atTop atTop →
      ∃ P ∈ K, ∃ s : ℕ → ℕ, StrictMono s ∧
        Tendsto (fun n => profile (u (s n))) atTop (𝓝 P) ∧
        Tendsto (fun n => multiplication (profile (u (s n)))) atTop (𝓝 (multiplication P))) := by sorry

end
end OMA.S_mo_404528_c2
