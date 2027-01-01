-- corrects: mo-432230
import Mathlib

/-!
# 无标号自由树的毛毛虫删除距离
原题 https://mathoverflow.net/questions/432230 ，作者 Lluís Alemany-Puig。

左端用重心编码定义样本空间。高度按顶点数计，零层没有树。下一层的一棵有根树
就是上一层各同构类型的子树的重数向量，整树大小至多 n。每层独立表示高度不超过
该层数的所有类型，同一棵矮树不会因可用高度不同而重复计数。

自由树用两种互斥的无序分解表示。若删去一个顶点后每支都小于 n/2，就取该点的
分支多重集。若有一条边平分全树，就取两侧以边端点为根的树组成的无序对。
这是标准的重心编码。沿大于半树的分支移动时，下一步的大分支严格缩小，故必停。
停点若有半树分支就得到平分边，否则为严格重心。向任一侧离开该重心或平分边，
回看的一侧必超过半树，故编码唯一。重接一个顶点或一条边即恢复原树。

删除距离按简单路径的闭邻域定义。保留的毛毛虫必在其脊柱的闭邻域内，反过来，
整片闭邻域在树中诱导一棵毛毛虫。故最少删除数等于 n 减去最大的可保留数。
左端枚举脊柱的可能得分。右端只对三个整数构成的状态作生成函数递推。
-/

namespace OMA.S_mo_432230_c2

noncomputable section

/-- 有根分支的顶点数、从根出发的脊柱在根以外覆盖的点数集合、任意脊柱的
覆盖数集合。第三项允许覆盖相邻的外部父顶点，第二项只计分支内部。 -/
structure Profile where
  vertices : ℕ
  arms : Finset ℕ
  covers : Finset ℕ
  deriving DecidableEq

/-- 从一组子分支中任选一条延伸臂，也可停在当前顶点。 -/
def extensions (s : Multiset Profile) : Finset ℕ :=
  insert 0 (s.toFinset.biUnion Profile.arms)

/-- 把分支的各次出现分成两组，各延伸至多一臂。相同分支的两份可分别使用。 -/
def pairs (s : Multiset Profile) : Finset ℕ :=
  s.antidiagonal.toFinset.biUnion fun p =>
    (extensions p.1).biUnion fun a => (extensions p.2).image (a + ·)

/-- 脊柱在某一分支内，或经过连接处。base 是后一种情形下已覆盖的点数。
平分边的两端已贡献两个点，此时空臂也允许只保留该端点作叶子。 -/
def retained (base : ℕ) (s : Multiset Profile) : Finset ℕ :=
  s.toFinset.biUnion Profile.covers ∪ (pairs s).image (base + ·)

/-- 加上新根。经过根的脊柱还覆盖全部孩子及外部父顶点。 -/
def plant (s : Multiset Profile) : Profile :=
  ⟨(s.map Profile.vertices).sum + 1, (extensions s).image (s.card + ·),
    retained (s.card + 2) s⟩

/-- 类型本身区分所有树形，即使两种树形给出相同的覆盖数集合。 -/
structure Layer where
  Shape : Type
  [ft : Fintype Shape]
  profile : Shape → Profile

instance layerFintype (L : Layer) : Fintype L.Shape := L.ft

abbrev Forest (n : ℕ) (L : Layer) := L.Shape → Fin (n + 1)

open Classical in
def branches {n : ℕ} {L : Layer} (f : Forest n L) : Multiset Profile :=
  ∑ t, Multiset.replicate (f t).val (L.profile t)

open Classical in
def grow (n : ℕ) (L : Layer) : Layer where
  Shape := {f : Forest n L // (plant (branches f)).vertices ≤ n}
  ft := Fintype.ofFinite _
  profile f := plant (branches f.val)

def rooted (n : ℕ) : ℕ → Layer
  | 0 => { Shape := Empty, profile := Empty.elim }
  | h + 1 => grow n (rooted n h)

/-- 输入为各分支的大小。总和 n-1 表示顶点连接，总和 n 表示边连接。 -/
def central (n : ℕ) (v : Multiset ℕ) : Prop :=
  (v.sum + 1 = n ∧ ∀ x ∈ v, 2 * x < n) ∨
  (v.card = 2 ∧ v.sum = n ∧ ∀ x ∈ v, 2 * x = n)

def baseSize (n : ℕ) (v : Multiset ℕ) : ℕ :=
  if v.sum + 1 = n then v.card + 1 else 2

def deletion (n : ℕ) (s : Multiset Profile) : ℕ :=
  n - (retained (baseSize n (s.map Profile.vertices)) s).sup id

open Classical in
/-- 普通均值或在距离为正的树上取条件均值。空条件样本按原表记零。 -/
def freeMean (n : ℕ) (positiveOnly : Bool) : ℚ :=
  let S := (Finset.univ : Finset (Forest n (rooted n n))).filter fun f =>
    central n ((branches f).map Profile.vertices) ∧
    (positiveOnly = false ∨ 0 < deletion n (branches f))
  (∑ f ∈ S, (deletion n (branches f) : ℚ)) / S.card

/-! ## 用多元生成函数求值

每个状态对应一个变量，单项式的指数向量用多重集表示。若有 c 种分支处在同一
状态，其因子是 (1 + X + … + X^n)^c。求积后按新根的统计量合并系数。
只需保留总顶点数至多 n 的项，因为乘法只会增加总大小。无需生成树形或标号。
-/

structure State where
  size : ℕ
  arm : ℕ
  best : ℕ
  deriving DecidableEq

def oneArm (s : Multiset State) : ℕ := s.toFinset.sup State.arm

/-- 至多选两臂。选定第一臂后只去掉该状态的一份。 -/
def twoArms (s : Multiset State) : ℕ :=
  max (oneArm s) (s.toFinset.sup fun a => a.arm + oneArm (s.erase a))

def optimum (base : ℕ) (s : Multiset State) : ℕ :=
  max (s.toFinset.sup State.best) (base + twoArms s)

def advance (s : Multiset State) : State :=
  ⟨(s.map State.size).sum + 1, s.card + oneArm s, optimum (s.card + 2) s⟩

abbrev Series := AddMonoidAlgebra ℕ (Multiset State)

def weight (s : Multiset State) : ℕ := (s.map State.size).sum

def truncate (n : ℕ) (p : Series) : Series :=
  AddMonoidAlgebra.ofCoeff (p.coeff.filter fun s => weight s ≤ n)

def factor (n : ℕ) (a : State) : Series :=
  ∑ k : Fin (n + 1), AddMonoidAlgebra.single (Multiset.replicate k.val a) 1

/-- 以二进制快速幂计算一个状态的因子，每次乘法后按总顶点数截断。 -/
def power (n : ℕ) (p : Series) (c : ℕ) : Series :=
  c.bits.foldr (fun bit q =>
    let sq := truncate n (q * q)
    if bit then truncate n (sq * p) else sq) 1

/-- 指数为各状态的频数，幂的系数自动处理可重复的无序选取。 -/
def eulerProduct (n : ℕ) (H : State →₀ ℕ) : Series :=
  H.support.toList.foldr
    (fun a q => truncate n (power n (factor n a) (H a) * q)) 1

def histogram (n : ℕ) : ℕ → (State →₀ ℕ)
  | 0 => 0
  | h + 1 => (eulerProduct n (histogram n h)).coeff.sum fun s c =>
      if (advance s).size ≤ n then Finsupp.single (advance s) c else 0

open Classical in
/-- 最后一次连接时去掉外部父顶点的贡献，或直接连接两棵等大的半树。 -/
def moment (n : ℕ) (positiveOnly : Bool) (g : ℕ → ℚ) : ℚ :=
  (eulerProduct n (histogram n n)).coeff.sum fun s c =>
    let v := s.map State.size
    let d := n - optimum (baseSize n v) s
    if central n v ∧ (positiveOnly = false ∨ 0 < d) then (c : ℚ) * g d else 0

def expected (n : ℕ) (positiveOnly : Bool) : ℚ :=
  moment n positiveOnly (fun d => d) / moment n positiveOnly (fun _ => 1)

end

theorem main : ∀ n : ℕ, 0 < n → ∀ positiveOnly : Bool,
    freeMean n positiveOnly = expected n positiveOnly := by sorry

end OMA.S_mo_432230_c2
