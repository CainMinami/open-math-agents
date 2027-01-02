-- corrects: mo-340100
import Mathlib

/-!
# 有向循环的交错度分布
H. A. Helfgott, https://mathoverflow.net/questions/340100 (CC BY-SA 4.0).

对 n+1 个标签，从标签 1 出发，按标签顺序写下各自的访问时刻。
首项固定为 0，后面的列表恰为 1,...,n 的一个排列，每个有向循环出现一次。
轨道圆弧的指示函数在访问顺序中至多改变两次，反过来也成立（允许
不影响最大值的空集）。delta 按标签顺序统计从真到假的相邻对。
wrap 为假时末尾接假，为真时末尾接标签 1 的颜色，覆盖原帖两种约定。

按访问时刻依次填入标签空段。每一步指定空段编号和左右是否留空。
每个 Frame 保存一种区间染色的末色、变色次数、已经确定的游程终点数
及各空段两侧的颜色。每个状态汇集所有可能染色，只对填入方式计数。
证明建立了合法指令与排列的双射，并核对了所有区间的游程计数。

固定严格阈值 r 后，转移算子的维数与 n 无关。对 n+2 个标签，
把一步后的计数向量分解到广义特征空间，得到所有指数项及其系数。
保留模至少为 a 的项，计数误差为 o(a^n)，对任意 a > 0 成立。
频率由计数除以 (n+1)! 得到。最后的频率极限采用 n+1 个标签。
-/

namespace OMA.S_mo_340100_c2

abbrev Move := ℕ × Bool × Bool
abbrev Gap := Bool × Bool

def piece (b : Bool) (x : Gap) : List Gap := if b then [x] else []

def width (s : ℕ) (m : Move) : ℕ := s - 1 + m.2.1.toNat + m.2.2.toNat

def edge (b c : Bool) : ℕ := if b && !c then 1 else 0

structure Frame where
  last : Bool
  flips : ℕ
  ends : ℕ
  holes : List Gap

def put (q : Frame) (m : Move) (b : Bool) (l : List Gap) (x : Gap) (u : List Gap) :
    Frame :=
  ⟨b, q.flips + (if b = q.last then 0 else 1),
   q.ends + (if m.2.1 then 0 else edge x.1 b) + (if m.2.2 then 0 else edge b x.2),
   l ++ piece m.2.1 (x.1,b) ++ piece m.2.2 (b,x.2) ++ u⟩

def Next (q : Frame) (m : Move) (p : Frame) : Prop :=
  ∃ (l : List Gap) (x : Gap) (u : List Gap) (b : Bool),
    q.holes = l ++ x :: u ∧ l.length = m.1 ∧ p = put q m b l x u ∧ p.flips ≤ 2

def start (wrap : Bool) (n : ℕ) (b : Bool) : Frame :=
  let c := wrap && b
  if n = 0 then ⟨b,0,edge b c,[]⟩ else ⟨b,0,0,[(b,c)]⟩

/-- 前一颜色为 b，从时刻 t 起连续访问时的变色次数。 -/
def changes (f : ℕ → Bool) : Bool → ℕ → ℕ → ℕ
  | _, _, 0 => 0
  | b, t, k+1 => (if f t = b then 0 else 1) + changes f (f t) (t+1) k

/-- 按标签顺序统计属于集合而后继在集合外的标签，xs 为两边界之间的访问时刻。 -/
def delta (f : ℕ → Bool) (c : Bool) : Bool → List ℕ → ℕ
  | b, [] => edge b c
  | b, t :: xs => edge b (f t) + delta f c (f t) xs

/-- 标签 1 的访问时刻固定为 0。取满足 I < r 的所有 (n+1)-循环。 -/
def cycles (wrap : Bool) (n r : ℕ) : Set (List ℕ) :=
  {xs | xs.Perm (List.range' 1 n) ∧ ∀ f : ℕ → Bool, changes f (f 0) 1 n ≤ 2 →
         delta f (wrap && f 0) (f 0) xs < r}

noncomputable def exactCount (wrap : Bool) (n d : ℕ) : ℕ :=
  (cycles wrap n (d+1) \ cycles wrap n d).ncard

abbrev Config := ℕ × Set Frame

def initial (wrap : Bool) (n : ℕ) : Config :=
  (if n = 0 then 0 else 1, Set.range (start wrap n))

def step (v : Config) (m : Move) : Config :=
  (width v.1 m, {p | ∃ q ∈ v.2, Next q m p})

def small (r : ℕ) (v : Config) : Prop :=
  v.1 ≤ r ∧ ∀ q ∈ v.2, q.flips ≤ 2 ∧ q.ends < r ∧ q.holes.length = v.1

abbrev State (r : ℕ) := {v : Config // small r v}

open Classical in
noncomputable def readAt {r : ℕ} (f : State r → ℕ) (v : Config) : ℕ :=
  if h : small r v then f ⟨v,h⟩ else 0

def moves (s : ℕ) : Finset Move :=
  (Finset.range s) ×ˢ (Finset.univ ×ˢ Finset.univ)

noncomputable def transfer (r : ℕ) (f : State r → ℕ) (v : State r) : ℕ :=
  ∑ m ∈ moves v.val.1, readAt f (step v.val m)

noncomputable def total (wrap : Bool) (n r : ℕ) : ℕ :=
  readAt ((transfer r)^[n] (fun v => if v.val.1 = 0 then 1 else 0)) (initial wrap n)

noncomputable section
open Classical in

def view (r : ℕ) (v : Config) : (State r → ℂ) →ₗ[ℂ] ℂ :=
  if h : small r v then LinearMap.proj ⟨v,h⟩ else 0

def op (r : ℕ) : Module.End ℂ (State r → ℂ) :=
  LinearMap.pi fun v => ∑ m ∈ moves v.val.1, view r (step v.val m)

def afterOne (r : ℕ) : State r → ℂ :=
  fun x => (transfer r (fun v => if v.val.1 = 0 then 1 else 0) x : ℂ)

def coeff (wrap : Bool) (r : ℕ) (v : ℂ → State r → ℂ) (z : ℂ) (k : ℕ) : ℂ :=
  view r (initial wrap 1) (((op r - z • 1)^k) (v z))

end

def term (z : ℂ) (k n : ℕ) : ℂ := (n.choose k : ℂ) * z ^ (n-k)

open Filter Topology in
theorem main : (∀ r, Finite (State r)) ∧
    (∀ (wrap : Bool) (n d : ℕ),
      (cycles wrap n d).ncard = total wrap n d ∧
      exactCount wrap n d = total wrap n (d+1) - total wrap n d ∧
      (cycles wrap n d).ncard ≤ (4*d)^n) ∧
    (∀ (wrap : Bool) (r : ℕ), ∃ (s : Finset ℂ) (K : ℕ) (v : ℂ → State r → ℂ),
      (∑ z ∈ s, v z) = afterOne r ∧
      (∀ z ∈ s, v z ≠ 0 ∧ ((op r - z • 1)^K) (v z) = 0) ∧
      (∀ n : ℕ, ((cycles wrap (n+1) r).ncard : ℂ) =
        ∑ z ∈ s, ∑ k ∈ Finset.range K, coeff wrap r v z k * term z k n) ∧
      ∀ a : ℝ, 0 < a → Tendsto (fun n : ℕ =>
        (((cycles wrap (n+1) r).ncard : ℂ) -
          ∑ z ∈ s with a ≤ ‖z‖, ∑ k ∈ Finset.range K, coeff wrap r v z k * term z k n) /
           (a : ℂ)^n) atTop (𝓝 0)) ∧
    (∀ (wrap : Bool) (r : ℕ) (C : ℝ), 0 ≤ C → Tendsto (fun n : ℕ =>
      C^n * ((cycles wrap n r).ncard : ℝ) / (n.factorial : ℝ)) atTop (𝓝 0)) := by sorry

end OMA.S_mo_340100_c2
