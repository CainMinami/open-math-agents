-- corrects: mo-380574
import Mathlib

/-!
# Milnor 的分类空间与有限粗连接的余极限
https://mathoverflow.net/questions/380574

回答原帖关于 (colim Eₙᶜ)/G 与 E∞ᶜ/G 同伦等价的问题。
c n 是前 n 项权重之和，故第 i 项权重为 c (i+1) - c i。
累积坐标与普通权重互为有限和、差，生成相同的坐标拓扑。
-/
namespace OMA.S_mo_380574_c2

structure Rep (G : Type) where
  c : ℕ → ℝ
  start : c 0 = 0
  mono : Monotone c
  bound : ∀ n, c n ≤ 1
  full : ∃ n, c n = 1
  label : ℕ → G

variable {G : Type}

def generators (G : Type) [TopologicalSpace G] : Set (Set (Rep G)) :=
  {s | (∃ (i : ℕ) (u : Set ℝ), IsOpen u ∧ s = {x | x.c i ∈ u}) ∨
       (∃ (i : ℕ) (u : Set G), IsOpen u ∧
         s = {x | x.c i < x.c (i+1) ∧ x.label i ∈ u})}

instance [TopologicalSpace G] : TopologicalSpace (Rep G) :=
  TopologicalSpace.generateFrom (generators G)

abbrev Stage (G : Type) (n : ℕ) := {x : Rep G // x.c n = 1}

variable [Group G]

/-- 同时商去零权重处的任意标签及对角右平移。 -/
def related (x y : Rep G) : Prop :=
  x.c = y.c ∧ ∃ g : G, ∀ i, x.c i < x.c (i+1) → y.label i = x.label i * g

/-- 布尔参数区分同一轨道集上的两种拓扑。 -/
def Base (G : Type) [Group G] (_colim : Bool) := Quot (@related G _)

def project (b : Bool) (x : Rep G) : Base G b := Quot.mk related x

def fromStages (p : Σ n, Stage G n) : Base G true := project true p.2.val

/- 每个生成开集都忽略零权重标签。故代表元空间到粗连接的投影是商映射，
在每个有限阶段亦然。余极限和轨道商的复合终拓扑可直接由各阶段的
不交并给出。 -/
instance [TopologicalSpace G] (b : Bool) : TopologicalSpace (Base G b) :=
  match b with
  | false => TopologicalSpace.coinduced (project false) inferInstance
  | true => TopologicalSpace.coinduced (fromStages (G := G)) inferInstance

theorem main : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
    ∃ e : ContinuousMap.HomotopyEquiv (Base G true) (Base G false),
      ∀ x : Rep G, e.toFun (project true x) = project false x := by sorry

end OMA.S_mo_380574_c2
