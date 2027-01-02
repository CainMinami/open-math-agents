import OMAStatements.S_oeis_a261951_c2

/-!
# 从三角形的生长规则证明 A261951 的递推式和生成函数

本文件基于 Stephen Lamb 的 A261951 Lean 4 证明（Apache 2.0），原作见
https://gist.github.com/Lamb-Stephen/dcaa663fbdb6e5b875a5a852ae15e899
（版本 1f98e60d3e27cf746be709718bcc1a2af624f4d5）。原作的级数计算改编自
@Genbox 的 https://github.com/lefttosolve2/open-math-agents/pull/54442 ，
目标公式沿用 @ivillar 的形式化。许可全文附于文件末尾。

本版将几何定义移至题面，整合各模块，改用保留边界邻域的空间二分核验初始段，
用平移保持出现次数证明中心互异，
同时证明唯一存在性、各代有限性及等边性质，并将两条公式应用到唯一的几何过程。
-/

namespace OMA.S_oeis_a261951_c2

/-! 在整数中心与实数顶点集合之间建立对应，并证明碰撞判据。 -/

namespace Growth
structure P where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq
def zero : P := ⟨0,0,0⟩
def plus (p q : P) : P := ⟨p.x+q.x,p.y+q.y,p.z+q.z⟩
def sub (p q : P) : P := ⟨p.x-q.x,p.y-q.y,p.z-q.z⟩
def plane (p : P) := p.x+p.y+p.z = 0
def near (d : P) := -8 ≤ d.x ∧ d.x ≤ 8 ∧ -8 ≤ d.y ∧ d.y ≤ 8 ∧ -8 ≤ d.z ∧ d.z ≤ 8
def pos (n : Nat) : Bool := n%4 == 0 || n%4 == 3
def steps (n : Nat) : List P :=
  let t : Int := match n%4 with
    | 0 => -3
    | 1 => 4
    | 2 => 3
    | _ => -4
  [⟨2*t,-t,-t⟩,⟨-t,2*t,-t⟩,⟨-t,-t,2*t⟩]
-- d 为旧三角形中心减去候选中心。
def hit (s t : Bool) (d : P) : Bool :=
  if s == t then
    decide (-6 < d.x ∧ d.x < 6 ∧ -6 < d.y ∧ d.y < 6 ∧ -6 < d.z ∧ d.z < 6)
  else if s then decide (-4 < d.x ∧ -4 < d.y ∧ -4 < d.z)
  else decide (d.x < 4 ∧ d.y < 4 ∧ d.z < 4)
abbrev Old := List (P × Bool)
def candidates (n : Nat) (l : List P) := l.flatMap fun p => (steps n).map (plus p)
def clear (n : Nat) (h : Old) (p : P) : Bool :=
  !(h.any fun b => hit (pos n) b.2 (sub b.1 p))
def grow (n : Nat) (l : List P) (h : Old) := (candidates n l).filter (clear n h)
def tagged (n : Nat) (l : List P) := l.map fun p => (p,pos n)
/-- 第一项为当前一代，第二项记录先前所有代的中心和朝向。 -/
def process : Nat → List P × Old
  | 0 => ([zero],[])
  | n+1 =>
    let (l,h) := process n
    let b := tagged n l ++ h
    ((grow (n+1) l b).eraseDups,b)

/-- 用长度为 k+c 的等差数列描绘三角形中心所在的线段。 -/
def run (k c : Nat) (f : Int → P) := (List.range (k+c)).map fun (j : Nat) => f j
theorem mem_run {p k c f} : p ∈ run k c f ↔ ∃ j : Int, 0 ≤ j ∧ j < (k:Int)+c ∧ f j = p := by
  simp only [run,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨j,h,rfl⟩
    exact ⟨j,by omega,by omega,rfl⟩
  · rintro ⟨j,h,h',rfl⟩
    exact ⟨j.toNat,by omega,by rw [Int.toNat_of_nonneg h]⟩

/-- 对点 p 可用的平移向量 d，依 p 相对六个角及六条边的位置选择。 -/
def Far (p d : P) : Prop :=
  (d = ⟨42,-42,0⟩ ∧ p.x > 42 ∧ p.y < -42 ∧ p.x-p.z > 60 ∧ p.z-p.y > 60) ∨
  (d = ⟨42,0,-42⟩ ∧ p.x > 42 ∧ p.z < -42 ∧ p.x-p.y > 60 ∧ p.y-p.z > 60) ∨
  (d = ⟨-42,42,0⟩ ∧ p.y > 42 ∧ p.x < -42 ∧ p.y-p.z > 60 ∧ p.z-p.x > 60) ∨
  (d = ⟨0,42,-42⟩ ∧ p.y > 42 ∧ p.z < -42 ∧ p.y-p.x > 60 ∧ p.x-p.z > 60) ∨
  (d = ⟨-42,0,42⟩ ∧ p.z > 42 ∧ p.x < -42 ∧ p.z-p.y > 60 ∧ p.y-p.x > 60) ∨
  (d = ⟨0,-42,42⟩ ∧ p.z > 42 ∧ p.y < -42 ∧ p.z-p.x > 60 ∧ p.x-p.y > 60) ∨
  (d = ⟨42,-21,-21⟩ ∧ p.x > 81 ∧ p.y < -21 ∧ p.z < -21) ∨
  (d = ⟨-42,21,21⟩ ∧ p.x < -81 ∧ p.y > 21 ∧ p.z > 21) ∨
  (d = ⟨-21,42,-21⟩ ∧ p.y > 81 ∧ p.z < -21 ∧ p.x < -21) ∨
  (d = ⟨21,-42,21⟩ ∧ p.y < -81 ∧ p.z > 21 ∧ p.x > 21) ∨
  (d = ⟨-21,-21,42⟩ ∧ p.z > 81 ∧ p.x < -21 ∧ p.y < -21) ∨
  (d = ⟨21,21,-42⟩ ∧ p.z < -81 ∧ p.x > 21 ∧ p.y > 21)
def large (p : P) := p.x ≥ 159 ∨ p.y ≥ 159 ∨ p.z ≥ 159 ∨ p.x ≤ -159 ∨ p.y ≤ -159 ∨ p.z ≤ -159
def small (p : P) := -81 ≤ p.x ∧ p.x ≤ 81 ∧ -81 ≤ p.y ∧ p.y ≤ 81 ∧ -81 ≤ p.z ∧ p.z ≤ 81
end Growth

namespace Growth

/-- Open equilateral triangle in the plane x+y+z=0. For positive orientation
the three sides have equations x=p.x-2, y=p.y-2, z=p.z-2.
Negative orientation is its reflection in the centre. -/
def inside (p : P) (s : Bool) (x y z : ℝ) : Prop :=
  x+y+z = 0 ∧
  if s then (p.x:ℝ)-2 < x ∧ (p.y:ℝ)-2 < y ∧ (p.z:ℝ)-2 < z
  else x < (p.x:ℝ)+2 ∧ y < (p.y:ℝ)+2 ∧ z < (p.z:ℝ)+2

def overlaps (p q : P) (s t : Bool) :=
  ∃ x y z : ℝ, inside p s x y z ∧ inside q t x y z

private theorem max_sum (p q : P) (hp : plane p) (hq : plane q) :
    hit true true (sub q p) = true ↔
      max p.x q.x + max p.y q.y + max p.z q.z < 6 := by
  simp only [plane] at hp hq
  simp [hit,sub,max_def]
  split_ifs <;> omega

private theorem same (p q : P) (hp : plane p) (hq : plane q) :
    hit true true (sub q p) = true ↔ overlaps p q true true := by
  rw [max_sum p q hp hq]
  have cast : max p.x q.x + max p.y q.y + max p.z q.z < 6 ↔
      max (p.x:ℝ) q.x + max (p.y:ℝ) q.y + max (p.z:ℝ) q.z < 6 := by norm_cast
  rw [cast]
  simp only [overlaps,inside,if_true]
  constructor
  · intro h
    let a := max (p.x:ℝ) q.x
    let b := max (p.y:ℝ) q.y
    let c := max (p.z:ℝ) q.z
    change a+b+c < 6 at h
    let d := (6-a-b-c)/3
    have hd : 0 < d := by unfold d; linarith
    have ha : (p.x:ℝ) ≤ a ∧ (q.x:ℝ) ≤ a := ⟨le_max_left _ _, le_max_right _ _⟩
    have hb : (p.y:ℝ) ≤ b ∧ (q.y:ℝ) ≤ b := ⟨le_max_left _ _, le_max_right _ _⟩
    have hc : (p.z:ℝ) ≤ c ∧ (q.z:ℝ) ≤ c := ⟨le_max_left _ _, le_max_right _ _⟩
    have e : a-2+d+(b-2+d)+(c-2+d) = 0 := by unfold d; ring
    exact ⟨a-2+d,b-2+d,c-2+d,⟨e,by linarith,by linarith,by linarith⟩,e,by linarith,by linarith,by linarith⟩
  · rintro ⟨x,y,z,⟨e,h1,h2,h3⟩,_,g1,g2,g3⟩
    have a : max (p.x:ℝ) q.x < x+2 := max_lt (by linarith) (by linarith)
    have b : max (p.y:ℝ) q.y < y+2 := max_lt (by linarith) (by linarith)
    have c : max (p.z:ℝ) q.z < z+2 := max_lt (by linarith) (by linarith)
    linarith

private theorem opposite (p q : P) (hp : plane p) (hq : plane q) :
    hit true false (sub q p) = true ↔ overlaps p q true false := by
  have ep : (p.x:ℝ)+p.y+p.z=0 := by exact_mod_cast hp
  have eq : (q.x:ℝ)+q.y+q.z=0 := by exact_mod_cast hq
  simp [hit,sub,overlaps,inside]
  constructor
  · rintro ⟨a,b,c⟩
    have ax : (p.x:ℝ) < 4 + q.x := by exact_mod_cast a
    have ay : (p.y:ℝ) < 4 + q.y := by exact_mod_cast b
    have az : (p.z:ℝ) < 4 + q.z := by exact_mod_cast c
    refine ⟨((p.x:ℝ)+q.x)/2,((p.y:ℝ)+q.y)/2,((p.z:ℝ)+q.z)/2,?_⟩
    (repeat' apply And.intro) <;> linarith
  · rintro ⟨x,y,z,⟨_,a,b,c⟩,_,u,v,w⟩
    suffices (p.x:ℝ) < 4 + q.x ∧ (p.y:ℝ) < 4 + q.y ∧ (p.z:ℝ) < 4 + q.z by exact_mod_cast this
    exact ⟨by linarith,by linarith,by linarith⟩

theorem collision_correct (p q : P) (hp : plane p) (hq : plane q) (s t : Bool) :
    hit s t (sub q p) = true ↔ overlaps p q s t := by
  cases s <;> cases t
  · let neg (u : P) : P := ⟨-u.x,-u.y,-u.z⟩
    have aux (u : P) (h : plane u) : plane (neg u) := by simp only [neg,plane] at *; omega
    have eq : hit false false (sub q p) = true ↔ hit true true (sub (neg q) (neg p)) = true := by
      simp [hit,sub,neg]; omega
    rw [eq, same _ _ (aux p hp) (aux q hq)]
    simp [overlaps,inside,neg]
    constructor <;> rintro ⟨x,y,z,⟨e,a,b,c⟩,_,u,v,w⟩ <;>
      refine ⟨-x,-y,-z,?_⟩ <;> (repeat' apply And.intro) <;> linarith
  · have eq : hit false true (sub q p) = true ↔ hit true false (sub p q) = true := by
      simp [hit]; simp only [sub]; omega
    rw [eq,opposite q p hq hp]
    simp only [overlaps,and_comm]
  · exact opposite _ _ hp hq
  · exact same _ _ hp hq
end Growth

noncomputable section
namespace Triangles

theorem enumerate {a b c d e f : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (h : shape a b c = shape d e f) :
    (d=a ∧ e=b ∧ f=c) ∨ (d=a ∧ e=c ∧ f=b) ∨ (d=b ∧ e=a ∧ f=c) ∨
    (d=b ∧ e=c ∧ f=a) ∨ (d=c ∧ e=a ∧ f=b) ∨ (d=c ∧ e=b ∧ f=a) := by
  have ha : a ∈ shape d e f := by rw [← h]; simp [shape]
  have hb : b ∈ shape d e f := by rw [← h]; simp [shape]
  have hc : c ∈ shape d e f := by rw [← h]; simp [shape]
  simp only [shape, Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb hc
  grind

private theorem swap (a b c : V) : shape a b c = shape a c b := by
  ext x
  simp only [shape, Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto

theorem rot (a b c : V) : shape a b c = shape b c a := by
  ext x
  simp only [shape, Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto

private theorem swap_child (s : Bool) (a b c : V) :
    child s a b c = child s a c b := by
  cases s <;> simp only [child, Bool.false_eq_true, if_false, if_true]
  · rw [add_comm b c]; exact swap _ _ _
  · exact swap _ _ _

theorem proposed_iff {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (n : ℕ) (U : Triangle) :
    proposed n (shape a b c) U ↔
    U = child (n%2 == 1) a b c ∨ U = child (n%2 == 1) b c a ∨
    U = child (n%2 == 1) c a b := by
  constructor
  · rintro ⟨d,e,f,h,rfl⟩
    rcases enumerate hab hbc hac h with
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact .inl rfl
    · exact .inl (swap_child ..)
    · exact .inr (.inl (swap_child ..))
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    · exact .inr (.inr (swap_child ..))
  · rintro (h|h|h)
    · exact ⟨a,b,c,rfl,h⟩
    · exact ⟨b,c,a,rot ..,h⟩
    · exact ⟨c,a,b,(rot c a b).symm,h⟩

theorem filled_iff {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (x : V) : filled (shape a b c) x ↔
    ∃ u v w : ℝ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u+v+w = 1 ∧ u • a + v • b + w • c = x := by
  constructor
  · rintro ⟨d,e,f,h,u,v,w,hu,hv,hw,hs,rfl⟩
    rcases enumerate hab hbc hac h with
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact ⟨u,v,w,hu,hv,hw,hs,rfl⟩
    · exact ⟨u,w,v,hu,hw,hv,by linarith,by abel⟩
    · exact ⟨v,u,w,hv,hu,hw,by linarith,by abel⟩
    · exact ⟨w,u,v,hw,hu,hv,by linarith,by abel⟩
    · exact ⟨v,w,u,hv,hw,hu,by linarith,by abel⟩
    · exact ⟨w,v,u,hw,hv,hu,by linarith,by abel⟩
  · exact fun h => ⟨a,b,c,rfl,h⟩

end Triangles
end

namespace Growth
/-- The three rays are the normals (2,-1,-1) and its cyclic rotations.
Meet at a common vertex at odd steps. At even steps the new vertex
is on the old side midpoint. -/
def offsets (t : ℤ) : List P := [⟨2*t,-t,-t⟩,⟨-t,2*t,-t⟩,⟨-t,-t,2*t⟩]

theorem placements (n : ℕ) :
    let s : ℤ := if pos n then 1 else -1
    steps (n+1) = offsets (if (n+1)%2 = 1 then 4*s else -3*s) ∧
    pos (n+1) = (if (n+1)%2 = 1 then !(pos n) else pos n) := by
  have h : n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 := by omega
  rcases h with h|h|h|h
  · simp only [steps,pos,h,show (n+1)%4=1 by omega,show (n+1)%2=1 by omega]; decide
  · simp only [steps,pos,h,show (n+1)%4=2 by omega,show (n+1)%2=0 by omega]; decide
  · simp only [steps,pos,h,show (n+1)%4=3 by omega,show (n+1)%2=1 by omega]; decide
  · simp only [steps,pos,h,show (n+1)%4=0 by omega,show (n+1)%2=0 by omega]; decide

end Growth

noncomputable section
namespace Triangles
open Growth

def sign (s : Bool) : ℝ := if s then 1 else -1

def A (p : P) (s : Bool) : V :=
  (p.x + 4*sign s, p.y - 2*sign s, p.z - 2*sign s)
def B (p : P) (s : Bool) : V :=
  (p.x - 2*sign s, p.y + 4*sign s, p.z - 2*sign s)
def C (p : P) (s : Bool) : V :=
  (p.x - 2*sign s, p.y - 2*sign s, p.z + 4*sign s)
def draw (s : Bool) (p : P) : Triangle := shape (A p s) (B p s) (C p s)

theorem equilateral (p : P) (s : Bool) : Equilateral (draw s p) := by
  refine ⟨A p s,B p s,C p s,rfl,?_,?_,?_⟩ <;>
    cases s <;> simp [sqdist,A,B,C,sign] <;> ring

theorem distinct (p : P) (s : Bool) :
    A p s ≠ B p s ∧ B p s ≠ C p s ∧ A p s ≠ C p s := by
  cases s <;> simp [A,B,C,sign] <;> grind

theorem draw_injective (s : Bool) : Function.Injective (draw s) := by
  intro p q e
  have h := distinct p s
  have t : A q s + B q s + C q s = A p s + B p s + C p s := by
    rcases enumerate h.1 h.2.1 h.2.2 e with
      ⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩ <;> rw [u,v,w] <;> abel
  cases p; cases q
  simp only [A,B,C,Prod.mk_add_mk,Prod.mk.injEq] at t
  simp only [P.mk.injEq]
  obtain ⟨h1,h2,h3⟩ := t
  refine ⟨?_,?_,?_⟩ <;> apply Int.cast_injective (α := ℝ) <;> linarith

/-- Strictly positive barycentric weights are precisely the three strict side tests. -/
theorem interior (p : P) (s : Bool) (hp : plane p) (x y z : ℝ) :
    filled (draw s p) (x,y,z) ↔ inside p s x y z := by
  have h := distinct p s
  rw [draw, filled_iff h.1 h.2.1 h.2.2]
  have ep : (p.x:ℝ)+p.y+p.z=0 := by exact_mod_cast (show p.x+p.y+p.z=0 from hp)
  constructor
  · rintro ⟨u,v,w,hu,hv,hw,hs,he⟩
    simp only [A,B,C,Prod.smul_mk,smul_eq_mul,Prod.mk_add_mk,Prod.mk.injEq] at he
    obtain ⟨hx,hy,hz⟩ := he
    have ex : x = (p.x:ℝ) + (6*u-2)*sign s := by
      linear_combination -hx + ((p.x:ℝ)-2*sign s)*hs
    have ey : y = (p.y:ℝ) + (6*v-2)*sign s := by
      linear_combination -hy + ((p.y:ℝ)-2*sign s)*hs
    have ez : z = (p.z:ℝ) + (6*w-2)*sign s := by
      linear_combination -hz + ((p.z:ℝ)-2*sign s)*hs
    rw [ex,ey,ez]
    cases s <;> simp [inside,sign] <;> constructor <;> first | linarith | exact ⟨by linarith,by linarith,by linarith⟩
  · cases s
    · simp only [inside,Bool.false_eq_true,if_false]
      rintro ⟨e,hx,hy,hz⟩
      refine ⟨((p.x:ℝ)+2-x)/6,((p.y:ℝ)+2-y)/6,((p.z:ℝ)+2-z)/6,by linarith,by linarith,by linarith,by linarith,?_⟩
      simp [A,B,C,sign]
      refine ⟨?_,?_,?_⟩
      · linear_combination ((p.x:ℝ)+2)/6*ep - ((p.x:ℝ)+2)/6*e
      · linear_combination ((p.y:ℝ)+2)/6*ep - ((p.y:ℝ)+2)/6*e
      · linear_combination ((p.z:ℝ)+2)/6*ep - ((p.z:ℝ)+2)/6*e
    · simp only [inside,if_true]
      rintro ⟨e,hx,hy,hz⟩
      refine ⟨(x-(p.x:ℝ)+2)/6,(y-(p.y:ℝ)+2)/6,(z-(p.z:ℝ)+2)/6,by linarith,by linarith,by linarith,by linarith,?_⟩
      simp [A,B,C,sign]
      refine ⟨?_,?_,?_⟩
      · linear_combination ((p.x:ℝ)-2)/6*e - ((p.x:ℝ)-2)/6*ep
      · linear_combination ((p.y:ℝ)-2)/6*e - ((p.y:ℝ)-2)/6*ep
      · linear_combination ((p.z:ℝ)-2)/6*e - ((p.z:ℝ)-2)/6*ep

end Triangles
end

noncomputable section
namespace Triangles
open Growth

private theorem triple {a b c d e f : V} (h : a = d) (k : b = e) (l : c = f) :
    shape a b c = shape d e f := by rw [h,k,l]

def move (n : ℕ) : ℤ :=
  let s : ℤ := if pos n then 1 else -1
  if (n+1)%2 = 1 then 4*s else -3*s

def d0 (n : ℕ) : P := ⟨2*move n,-(move n),-(move n)⟩
private theorem child0 (n : ℕ) (p : P) :
    child ((n+1)%2 == 1) (A p (pos n)) (B p (pos n)) (C p (pos n)) =
    draw (pos (n+1)) (plus p (d0 n)) := by
  unfold draw
  rw [(placements n).2]
  by_cases e : (n+1)%2 = 1 <;> cases h : pos n <;>
    simp only [child,beq_iff_eq,e,if_true,if_false,d0,move,h] <;>
    apply triple <;> ext <;> simp [A,B,C,sign,plus] <;> ring

def d1 (n : ℕ) : P := ⟨-(move n),2*move n,-(move n)⟩
private theorem child1 (n : ℕ) (p : P) :
    child ((n+1)%2 == 1) (B p (pos n)) (C p (pos n)) (A p (pos n)) =
    draw (pos (n+1)) (plus p (d1 n)) := by
  unfold draw
  rw [rot (A _ _) (B _ _) (C _ _)]
  rw [(placements n).2]
  by_cases e : (n+1)%2 = 1 <;> cases h : pos n <;>
    simp only [child,beq_iff_eq,e,if_true,if_false,d1,move,h] <;>
    apply triple <;> ext <;> simp [A,B,C,sign,plus] <;> ring

def d2 (n : ℕ) : P := ⟨-(move n),-(move n),2*move n⟩
private theorem child2 (n : ℕ) (p : P) :
    child ((n+1)%2 == 1) (C p (pos n)) (A p (pos n)) (B p (pos n)) =
    draw (pos (n+1)) (plus p (d2 n)) := by
  unfold draw
  rw [← rot (C _ _) (A _ _) (B _ _)]
  rw [(placements n).2]
  by_cases e : (n+1)%2 = 1 <;> cases h : pos n <;>
    simp only [child,beq_iff_eq,e,if_true,if_false,d2,move,h] <;>
    apply triple <;> ext <;> simp [A,B,C,sign,plus] <;> ring

theorem correspondence (n : ℕ) (p : P) (U : Triangle) :
    proposed (n+1) (draw (pos n) p) U ↔
    ∃ d ∈ steps (n+1), U = draw (pos (n+1)) (plus p d) := by
  have h := distinct p (pos n)
  have eq : steps (n+1) = [d0 n,d1 n,d2 n] := (placements n).1
  rw [draw, proposed_iff h.1 h.2.1 h.2.2, child0,child1,child2,eq]
  simp

end Triangles
end

/-! 给出待验证的各代中心集合。将等差数列分组以证明它们两两不交。 -/

namespace Growth
def row0 (k : Nat) : List P :=
  run k 1 (fun j => ⟨-(42+42*(k:Int)),-(-9-21*j),-(9-42-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(9-42-42*(k:Int)+21*j),-(42+42*(k:Int)),-(-9-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-9-21*j),-(9-42-42*(k:Int)+21*j),-(42+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(42+42*(k:Int)),-(9-42-42*(k:Int)+21*j),-(-9-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-9-21*j),-(42+42*(k:Int)),-(9-42-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(9-42-42*(k:Int)+21*j),-(-9-21*j),-(42+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(42+42*(k:Int)),-(-21-21*j),-(21-42-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(21-42-42*(k:Int)+21*j),-(42+42*(k:Int)),-(-21-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-21-21*j),-(21-42-42*(k:Int)+21*j),-(42+42*(k:Int))⟩) ++
  run k 0 (fun j => ⟨-(42+42*(k:Int)),-(21-42-42*(k:Int)+21*j),-(-21-21*j)⟩) ++
  run k 0 (fun j => ⟨-(-21-21*j),-(42+42*(k:Int)),-(21-42-42*(k:Int)+21*j)⟩) ++
  run k 0 (fun j => ⟨-(21-42-42*(k:Int)+21*j),-(-21-21*j),-(42+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(33+42*(k:Int)),-(-9-21*j),-(9-33-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(9-33-42*(k:Int)+21*j),-(33+42*(k:Int)),-(-9-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-9-21*j),-(9-33-42*(k:Int)+21*j),-(33+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(33+42*(k:Int)),-(9-33-42*(k:Int)+21*j),-(-9-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-9-21*j),-(33+42*(k:Int)),-(9-33-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(9-33-42*(k:Int)+21*j),-(-9-21*j),-(33+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(33+42*(k:Int)),-(-12-21*j),-(12-33-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(12-33-42*(k:Int)+21*j),-(33+42*(k:Int)),-(-12-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-12-21*j),-(12-33-42*(k:Int)+21*j),-(33+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(33+42*(k:Int)),-(12-33-42*(k:Int)+21*j),-(-12-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-12-21*j),-(33+42*(k:Int)),-(12-33-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(12-33-42*(k:Int)+21*j),-(-12-21*j),-(33+42*(k:Int))⟩) ++
  run k 0 (fun j => ⟨-(33+42*(k:Int)),-(-21-21*j),-(21-33-42*(k:Int)+21*j)⟩) ++
  run k 0 (fun j => ⟨-(21-33-42*(k:Int)+21*j),-(33+42*(k:Int)),-(-21-21*j)⟩) ++
  run k 0 (fun j => ⟨-(-21-21*j),-(21-33-42*(k:Int)+21*j),-(33+42*(k:Int))⟩) ++
  run k 0 (fun j => ⟨-(33+42*(k:Int)),-(21-33-42*(k:Int)+21*j),-(-21-21*j)⟩) ++
  run k 0 (fun j => ⟨-(-21-21*j),-(33+42*(k:Int)),-(21-33-42*(k:Int)+21*j)⟩) ++
  run k 0 (fun j => ⟨-(21-33-42*(k:Int)+21*j),-(-21-21*j),-(33+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(33+42*(k:Int)),(-0-21*j),(0-33-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(0-33-42*(k:Int)+21*j),(33+42*(k:Int)),(-0-21*j)⟩) ++
  run k 1 (fun j => ⟨(-0-21*j),(0-33-42*(k:Int)+21*j),(33+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(33+42*(k:Int)),(0-33-42*(k:Int)+21*j),(-0-21*j)⟩) ++
  run k 1 (fun j => ⟨(-0-21*j),(33+42*(k:Int)),(0-33-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(0-33-42*(k:Int)+21*j),(-0-21*j),(33+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(33+42*(k:Int)),(-9-21*j),(9-33-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(9-33-42*(k:Int)+21*j),(33+42*(k:Int)),(-9-21*j)⟩) ++
  run k 1 (fun j => ⟨(-9-21*j),(9-33-42*(k:Int)+21*j),(33+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(33+42*(k:Int)),(9-33-42*(k:Int)+21*j),(-9-21*j)⟩) ++
  run k 1 (fun j => ⟨(-9-21*j),(33+42*(k:Int)),(9-33-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(9-33-42*(k:Int)+21*j),(-9-21*j),(33+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(33+42*(k:Int)),(-12-21*j),(12-33-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(12-33-42*(k:Int)+21*j),(33+42*(k:Int)),(-12-21*j)⟩) ++
  run k 1 (fun j => ⟨(-12-21*j),(12-33-42*(k:Int)+21*j),(33+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(33+42*(k:Int)),(12-33-42*(k:Int)+21*j),(-12-21*j)⟩) ++
  run k 1 (fun j => ⟨(-12-21*j),(33+42*(k:Int)),(12-33-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(12-33-42*(k:Int)+21*j),(-12-21*j),(33+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(42+42*(k:Int)),(-0-21*j),(0-42-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(0-42-42*(k:Int)+21*j),(42+42*(k:Int)),(-0-21*j)⟩) ++
  run k 2 (fun j => ⟨(-0-21*j),(0-42-42*(k:Int)+21*j),(42+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(42+42*(k:Int)),(0-42-42*(k:Int)+21*j),(-0-21*j)⟩) ++
  run k 1 (fun j => ⟨(-0-21*j),(42+42*(k:Int)),(0-42-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(0-42-42*(k:Int)+21*j),(-0-21*j),(42+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(42+42*(k:Int)),(-9-21*j),(9-42-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(9-42-42*(k:Int)+21*j),(42+42*(k:Int)),(-9-21*j)⟩) ++
  run k 1 (fun j => ⟨(-9-21*j),(9-42-42*(k:Int)+21*j),(42+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(42+42*(k:Int)),(9-42-42*(k:Int)+21*j),(-9-21*j)⟩) ++
  run k 1 (fun j => ⟨(-9-21*j),(42+42*(k:Int)),(9-42-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(9-42-42*(k:Int)+21*j),(-9-21*j),(42+42*(k:Int))⟩)
def row1 (k : Nat) : List P :=
  run k 1 (fun j => ⟨-(46+42*(k:Int)),-(-5-21*j),-(5-46-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(5-46-42*(k:Int)+21*j),-(46+42*(k:Int)),-(-5-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-5-21*j),-(5-46-42*(k:Int)+21*j),-(46+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(46+42*(k:Int)),-(5-46-42*(k:Int)+21*j),-(-5-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-5-21*j),-(46+42*(k:Int)),-(5-46-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(5-46-42*(k:Int)+21*j),-(-5-21*j),-(46+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(46+42*(k:Int)),-(-8-21*j),-(8-46-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(8-46-42*(k:Int)+21*j),-(46+42*(k:Int)),-(-8-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-8-21*j),-(8-46-42*(k:Int)+21*j),-(46+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(46+42*(k:Int)),-(8-46-42*(k:Int)+21*j),-(-8-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-8-21*j),-(46+42*(k:Int)),-(8-46-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(8-46-42*(k:Int)+21*j),-(-8-21*j),-(46+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(46+42*(k:Int)),-(-17-21*j),-(17-46-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(17-46-42*(k:Int)+21*j),-(46+42*(k:Int)),-(-17-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-17-21*j),-(17-46-42*(k:Int)+21*j),-(46+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(46+42*(k:Int)),-(17-46-42*(k:Int)+21*j),-(-17-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-17-21*j),-(46+42*(k:Int)),-(17-46-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(17-46-42*(k:Int)+21*j),-(-17-21*j),-(46+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(50+42*(k:Int)),(-4-21*j),(4-50-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(4-50-42*(k:Int)+21*j),(50+42*(k:Int)),(-4-21*j)⟩) ++
  run k 2 (fun j => ⟨(-4-21*j),(4-50-42*(k:Int)+21*j),(50+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(50+42*(k:Int)),(4-50-42*(k:Int)+21*j),(-4-21*j)⟩) ++
  run k 1 (fun j => ⟨(-4-21*j),(50+42*(k:Int)),(4-50-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(4-50-42*(k:Int)+21*j),(-4-21*j),(50+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(50+42*(k:Int)),(-13-21*j),(13-50-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(13-50-42*(k:Int)+21*j),(50+42*(k:Int)),(-13-21*j)⟩) ++
  run k 1 (fun j => ⟨(-13-21*j),(13-50-42*(k:Int)+21*j),(50+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(50+42*(k:Int)),(13-50-42*(k:Int)+21*j),(-13-21*j)⟩) ++
  run k 1 (fun j => ⟨(-13-21*j),(50+42*(k:Int)),(13-50-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(13-50-42*(k:Int)+21*j),(-13-21*j),(50+42*(k:Int))⟩)
def row2 (k : Nat) : List P :=
  run k 2 (fun j => ⟨-(49+42*(k:Int)),-(-2-21*j),-(2-49-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨-(2-49-42*(k:Int)+21*j),-(49+42*(k:Int)),-(-2-21*j)⟩) ++
  run k 2 (fun j => ⟨-(-2-21*j),-(2-49-42*(k:Int)+21*j),-(49+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨-(49+42*(k:Int)),-(2-49-42*(k:Int)+21*j),-(-2-21*j)⟩) ++
  run k 2 (fun j => ⟨-(-2-21*j),-(49+42*(k:Int)),-(2-49-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨-(2-49-42*(k:Int)+21*j),-(-2-21*j),-(49+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(49+42*(k:Int)),-(-14-21*j),-(14-49-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(14-49-42*(k:Int)+21*j),-(49+42*(k:Int)),-(-14-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-14-21*j),-(14-49-42*(k:Int)+21*j),-(49+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(49+42*(k:Int)),-(14-49-42*(k:Int)+21*j),-(-14-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-14-21*j),-(49+42*(k:Int)),-(14-49-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(14-49-42*(k:Int)+21*j),-(-14-21*j),-(49+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(40+42*(k:Int)),-(-2-21*j),-(2-40-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(2-40-42*(k:Int)+21*j),-(40+42*(k:Int)),-(-2-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-2-21*j),-(2-40-42*(k:Int)+21*j),-(40+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(40+42*(k:Int)),-(2-40-42*(k:Int)+21*j),-(-2-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-2-21*j),-(40+42*(k:Int)),-(2-40-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(2-40-42*(k:Int)+21*j),-(-2-21*j),-(40+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(40+42*(k:Int)),-(-5-21*j),-(5-40-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(5-40-42*(k:Int)+21*j),-(40+42*(k:Int)),-(-5-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-5-21*j),-(5-40-42*(k:Int)+21*j),-(40+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(40+42*(k:Int)),-(5-40-42*(k:Int)+21*j),-(-5-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-5-21*j),-(40+42*(k:Int)),-(5-40-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(5-40-42*(k:Int)+21*j),-(-5-21*j),-(40+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(40+42*(k:Int)),-(-14-21*j),-(14-40-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(14-40-42*(k:Int)+21*j),-(40+42*(k:Int)),-(-14-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-14-21*j),-(14-40-42*(k:Int)+21*j),-(40+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(40+42*(k:Int)),-(14-40-42*(k:Int)+21*j),-(-14-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-14-21*j),-(40+42*(k:Int)),-(14-40-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(14-40-42*(k:Int)+21*j),-(-14-21*j),-(40+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(47+42*(k:Int)),(-7-21*j),(7-47-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(7-47-42*(k:Int)+21*j),(47+42*(k:Int)),(-7-21*j)⟩) ++
  run k 1 (fun j => ⟨(-7-21*j),(7-47-42*(k:Int)+21*j),(47+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(47+42*(k:Int)),(7-47-42*(k:Int)+21*j),(-7-21*j)⟩) ++
  run k 1 (fun j => ⟨(-7-21*j),(47+42*(k:Int)),(7-47-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(7-47-42*(k:Int)+21*j),(-7-21*j),(47+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(47+42*(k:Int)),(-16-21*j),(16-47-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(16-47-42*(k:Int)+21*j),(47+42*(k:Int)),(-16-21*j)⟩) ++
  run k 1 (fun j => ⟨(-16-21*j),(16-47-42*(k:Int)+21*j),(47+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(47+42*(k:Int)),(16-47-42*(k:Int)+21*j),(-16-21*j)⟩) ++
  run k 1 (fun j => ⟨(-16-21*j),(47+42*(k:Int)),(16-47-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(16-47-42*(k:Int)+21*j),(-16-21*j),(47+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(47+42*(k:Int)),(-19-21*j),(19-47-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(19-47-42*(k:Int)+21*j),(47+42*(k:Int)),(-19-21*j)⟩) ++
  run k 1 (fun j => ⟨(-19-21*j),(19-47-42*(k:Int)+21*j),(47+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(47+42*(k:Int)),(19-47-42*(k:Int)+21*j),(-19-21*j)⟩) ++
  run k 1 (fun j => ⟨(-19-21*j),(47+42*(k:Int)),(19-47-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(19-47-42*(k:Int)+21*j),(-19-21*j),(47+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(56+42*(k:Int)),(-7-21*j),(7-56-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(7-56-42*(k:Int)+21*j),(56+42*(k:Int)),(-7-21*j)⟩) ++
  run k 2 (fun j => ⟨(-7-21*j),(7-56-42*(k:Int)+21*j),(56+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(56+42*(k:Int)),(7-56-42*(k:Int)+21*j),(-7-21*j)⟩) ++
  run k 1 (fun j => ⟨(-7-21*j),(56+42*(k:Int)),(7-56-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(7-56-42*(k:Int)+21*j),(-7-21*j),(56+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(56+42*(k:Int)),(-16-21*j),(16-56-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(16-56-42*(k:Int)+21*j),(56+42*(k:Int)),(-16-21*j)⟩) ++
  run k 1 (fun j => ⟨(-16-21*j),(16-56-42*(k:Int)+21*j),(56+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(56+42*(k:Int)),(16-56-42*(k:Int)+21*j),(-16-21*j)⟩) ++
  run k 1 (fun j => ⟨(-16-21*j),(56+42*(k:Int)),(16-56-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(16-56-42*(k:Int)+21*j),(-16-21*j),(56+42*(k:Int))⟩)
def row3 (k : Nat) : List P :=
  run k 2 (fun j => ⟨-(57+42*(k:Int)),-(-6-21*j),-(6-57-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨-(6-57-42*(k:Int)+21*j),-(57+42*(k:Int)),-(-6-21*j)⟩) ++
  run k 2 (fun j => ⟨-(-6-21*j),-(6-57-42*(k:Int)+21*j),-(57+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨-(57+42*(k:Int)),-(6-57-42*(k:Int)+21*j),-(-6-21*j)⟩) ++
  run k 2 (fun j => ⟨-(-6-21*j),-(57+42*(k:Int)),-(6-57-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨-(6-57-42*(k:Int)+21*j),-(-6-21*j),-(57+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(57+42*(k:Int)),-(-18-21*j),-(18-57-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(18-57-42*(k:Int)+21*j),-(57+42*(k:Int)),-(-18-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-18-21*j),-(18-57-42*(k:Int)+21*j),-(57+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(57+42*(k:Int)),-(18-57-42*(k:Int)+21*j),-(-18-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-18-21*j),-(57+42*(k:Int)),-(18-57-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(18-57-42*(k:Int)+21*j),-(-18-21*j),-(57+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(60+42*(k:Int)),(-3-21*j),(3-60-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(3-60-42*(k:Int)+21*j),(60+42*(k:Int)),(-3-21*j)⟩) ++
  run k 2 (fun j => ⟨(-3-21*j),(3-60-42*(k:Int)+21*j),(60+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(60+42*(k:Int)),(3-60-42*(k:Int)+21*j),(-3-21*j)⟩) ++
  run k 2 (fun j => ⟨(-3-21*j),(60+42*(k:Int)),(3-60-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(3-60-42*(k:Int)+21*j),(-3-21*j),(60+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(60+42*(k:Int)),(-12-21*j),(12-60-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(12-60-42*(k:Int)+21*j),(60+42*(k:Int)),(-12-21*j)⟩) ++
  run k 1 (fun j => ⟨(-12-21*j),(12-60-42*(k:Int)+21*j),(60+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(60+42*(k:Int)),(12-60-42*(k:Int)+21*j),(-12-21*j)⟩) ++
  run k 1 (fun j => ⟨(-12-21*j),(60+42*(k:Int)),(12-60-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(12-60-42*(k:Int)+21*j),(-12-21*j),(60+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(60+42*(k:Int)),(-15-21*j),(15-60-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(15-60-42*(k:Int)+21*j),(60+42*(k:Int)),(-15-21*j)⟩) ++
  run k 1 (fun j => ⟨(-15-21*j),(15-60-42*(k:Int)+21*j),(60+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(60+42*(k:Int)),(15-60-42*(k:Int)+21*j),(-15-21*j)⟩) ++
  run k 1 (fun j => ⟨(-15-21*j),(60+42*(k:Int)),(15-60-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(15-60-42*(k:Int)+21*j),(-15-21*j),(60+42*(k:Int))⟩)
def row4 (k : Nat) : List P :=
  run k 2 (fun j => ⟨-(63+42*(k:Int)),-(-9-21*j),-(9-63-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨-(9-63-42*(k:Int)+21*j),-(63+42*(k:Int)),-(-9-21*j)⟩) ++
  run k 2 (fun j => ⟨-(-9-21*j),-(9-63-42*(k:Int)+21*j),-(63+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨-(63+42*(k:Int)),-(9-63-42*(k:Int)+21*j),-(-9-21*j)⟩) ++
  run k 2 (fun j => ⟨-(-9-21*j),-(63+42*(k:Int)),-(9-63-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨-(9-63-42*(k:Int)+21*j),-(-9-21*j),-(63+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(63+42*(k:Int)),-(-21-21*j),-(21-63-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(21-63-42*(k:Int)+21*j),-(63+42*(k:Int)),-(-21-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-21-21*j),-(21-63-42*(k:Int)+21*j),-(63+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(63+42*(k:Int)),-(21-63-42*(k:Int)+21*j),-(-21-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-21-21*j),-(63+42*(k:Int)),-(21-63-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(21-63-42*(k:Int)+21*j),-(-21-21*j),-(63+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(54+42*(k:Int)),-(-9-21*j),-(9-54-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(9-54-42*(k:Int)+21*j),-(54+42*(k:Int)),-(-9-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-9-21*j),-(9-54-42*(k:Int)+21*j),-(54+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(54+42*(k:Int)),-(9-54-42*(k:Int)+21*j),-(-9-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-9-21*j),-(54+42*(k:Int)),-(9-54-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(9-54-42*(k:Int)+21*j),-(-9-21*j),-(54+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(54+42*(k:Int)),-(-12-21*j),-(12-54-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(12-54-42*(k:Int)+21*j),-(54+42*(k:Int)),-(-12-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-12-21*j),-(12-54-42*(k:Int)+21*j),-(54+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(54+42*(k:Int)),-(12-54-42*(k:Int)+21*j),-(-12-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-12-21*j),-(54+42*(k:Int)),-(12-54-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(12-54-42*(k:Int)+21*j),-(-12-21*j),-(54+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(54+42*(k:Int)),-(-21-21*j),-(21-54-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(21-54-42*(k:Int)+21*j),-(54+42*(k:Int)),-(-21-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-21-21*j),-(21-54-42*(k:Int)+21*j),-(54+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(54+42*(k:Int)),-(21-54-42*(k:Int)+21*j),-(-21-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-21-21*j),-(54+42*(k:Int)),-(21-54-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(21-54-42*(k:Int)+21*j),-(-21-21*j),-(54+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(54+42*(k:Int)),(-0-21*j),(0-54-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(0-54-42*(k:Int)+21*j),(54+42*(k:Int)),(-0-21*j)⟩) ++
  run k 2 (fun j => ⟨(-0-21*j),(0-54-42*(k:Int)+21*j),(54+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(54+42*(k:Int)),(0-54-42*(k:Int)+21*j),(-0-21*j)⟩) ++
  run k 2 (fun j => ⟨(-0-21*j),(54+42*(k:Int)),(0-54-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(0-54-42*(k:Int)+21*j),(-0-21*j),(54+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(54+42*(k:Int)),(-9-21*j),(9-54-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(9-54-42*(k:Int)+21*j),(54+42*(k:Int)),(-9-21*j)⟩) ++
  run k 1 (fun j => ⟨(-9-21*j),(9-54-42*(k:Int)+21*j),(54+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(54+42*(k:Int)),(9-54-42*(k:Int)+21*j),(-9-21*j)⟩) ++
  run k 1 (fun j => ⟨(-9-21*j),(54+42*(k:Int)),(9-54-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(9-54-42*(k:Int)+21*j),(-9-21*j),(54+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(54+42*(k:Int)),(-12-21*j),(12-54-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(12-54-42*(k:Int)+21*j),(54+42*(k:Int)),(-12-21*j)⟩) ++
  run k 1 (fun j => ⟨(-12-21*j),(12-54-42*(k:Int)+21*j),(54+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(54+42*(k:Int)),(12-54-42*(k:Int)+21*j),(-12-21*j)⟩) ++
  run k 1 (fun j => ⟨(-12-21*j),(54+42*(k:Int)),(12-54-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(12-54-42*(k:Int)+21*j),(-12-21*j),(54+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(63+42*(k:Int)),(-0-21*j),(0-63-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(0-63-42*(k:Int)+21*j),(63+42*(k:Int)),(-0-21*j)⟩) ++
  run k 2 (fun j => ⟨(-0-21*j),(0-63-42*(k:Int)+21*j),(63+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(63+42*(k:Int)),(0-63-42*(k:Int)+21*j),(-0-21*j)⟩) ++
  run k 2 (fun j => ⟨(-0-21*j),(63+42*(k:Int)),(0-63-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(0-63-42*(k:Int)+21*j),(-0-21*j),(63+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(63+42*(k:Int)),(-9-21*j),(9-63-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(9-63-42*(k:Int)+21*j),(63+42*(k:Int)),(-9-21*j)⟩) ++
  run k 2 (fun j => ⟨(-9-21*j),(9-63-42*(k:Int)+21*j),(63+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(63+42*(k:Int)),(9-63-42*(k:Int)+21*j),(-9-21*j)⟩) ++
  run k 2 (fun j => ⟨(-9-21*j),(63+42*(k:Int)),(9-63-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(9-63-42*(k:Int)+21*j),(-9-21*j),(63+42*(k:Int))⟩)
def row5 (k : Nat) : List P :=
  run k 2 (fun j => ⟨-(67+42*(k:Int)),-(-5-21*j),-(5-67-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨-(5-67-42*(k:Int)+21*j),-(67+42*(k:Int)),-(-5-21*j)⟩) ++
  run k 2 (fun j => ⟨-(-5-21*j),-(5-67-42*(k:Int)+21*j),-(67+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨-(67+42*(k:Int)),-(5-67-42*(k:Int)+21*j),-(-5-21*j)⟩) ++
  run k 2 (fun j => ⟨-(-5-21*j),-(67+42*(k:Int)),-(5-67-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨-(5-67-42*(k:Int)+21*j),-(-5-21*j),-(67+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨-(67+42*(k:Int)),-(-8-21*j),-(8-67-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨-(8-67-42*(k:Int)+21*j),-(67+42*(k:Int)),-(-8-21*j)⟩) ++
  run k 2 (fun j => ⟨-(-8-21*j),-(8-67-42*(k:Int)+21*j),-(67+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨-(67+42*(k:Int)),-(8-67-42*(k:Int)+21*j),-(-8-21*j)⟩) ++
  run k 2 (fun j => ⟨-(-8-21*j),-(67+42*(k:Int)),-(8-67-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨-(8-67-42*(k:Int)+21*j),-(-8-21*j),-(67+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(67+42*(k:Int)),-(-17-21*j),-(17-67-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(17-67-42*(k:Int)+21*j),-(67+42*(k:Int)),-(-17-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-17-21*j),-(17-67-42*(k:Int)+21*j),-(67+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(67+42*(k:Int)),-(17-67-42*(k:Int)+21*j),-(-17-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-17-21*j),-(67+42*(k:Int)),-(17-67-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(17-67-42*(k:Int)+21*j),-(-17-21*j),-(67+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(71+42*(k:Int)),(-4-21*j),(4-71-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(4-71-42*(k:Int)+21*j),(71+42*(k:Int)),(-4-21*j)⟩) ++
  run k 2 (fun j => ⟨(-4-21*j),(4-71-42*(k:Int)+21*j),(71+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(71+42*(k:Int)),(4-71-42*(k:Int)+21*j),(-4-21*j)⟩) ++
  run k 2 (fun j => ⟨(-4-21*j),(71+42*(k:Int)),(4-71-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(4-71-42*(k:Int)+21*j),(-4-21*j),(71+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(71+42*(k:Int)),(-13-21*j),(13-71-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(13-71-42*(k:Int)+21*j),(71+42*(k:Int)),(-13-21*j)⟩) ++
  run k 2 (fun j => ⟨(-13-21*j),(13-71-42*(k:Int)+21*j),(71+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(71+42*(k:Int)),(13-71-42*(k:Int)+21*j),(-13-21*j)⟩) ++
  run k 2 (fun j => ⟨(-13-21*j),(71+42*(k:Int)),(13-71-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(13-71-42*(k:Int)+21*j),(-13-21*j),(71+42*(k:Int))⟩)
def row6 (k : Nat) : List P :=
  run k 2 (fun j => ⟨-(70+42*(k:Int)),-(-2-21*j),-(2-70-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨-(2-70-42*(k:Int)+21*j),-(70+42*(k:Int)),-(-2-21*j)⟩) ++
  run k 2 (fun j => ⟨-(-2-21*j),-(2-70-42*(k:Int)+21*j),-(70+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨-(70+42*(k:Int)),-(2-70-42*(k:Int)+21*j),-(-2-21*j)⟩) ++
  run k 2 (fun j => ⟨-(-2-21*j),-(70+42*(k:Int)),-(2-70-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨-(2-70-42*(k:Int)+21*j),-(-2-21*j),-(70+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨-(70+42*(k:Int)),-(-14-21*j),-(14-70-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨-(14-70-42*(k:Int)+21*j),-(70+42*(k:Int)),-(-14-21*j)⟩) ++
  run k 2 (fun j => ⟨-(-14-21*j),-(14-70-42*(k:Int)+21*j),-(70+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(70+42*(k:Int)),-(14-70-42*(k:Int)+21*j),-(-14-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-14-21*j),-(70+42*(k:Int)),-(14-70-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(14-70-42*(k:Int)+21*j),-(-14-21*j),-(70+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨-(61+42*(k:Int)),-(-2-21*j),-(2-61-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨-(2-61-42*(k:Int)+21*j),-(61+42*(k:Int)),-(-2-21*j)⟩) ++
  run k 2 (fun j => ⟨-(-2-21*j),-(2-61-42*(k:Int)+21*j),-(61+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨-(61+42*(k:Int)),-(2-61-42*(k:Int)+21*j),-(-2-21*j)⟩) ++
  run k 2 (fun j => ⟨-(-2-21*j),-(61+42*(k:Int)),-(2-61-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨-(2-61-42*(k:Int)+21*j),-(-2-21*j),-(61+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨-(61+42*(k:Int)),-(-5-21*j),-(5-61-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨-(5-61-42*(k:Int)+21*j),-(61+42*(k:Int)),-(-5-21*j)⟩) ++
  run k 2 (fun j => ⟨-(-5-21*j),-(5-61-42*(k:Int)+21*j),-(61+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨-(61+42*(k:Int)),-(5-61-42*(k:Int)+21*j),-(-5-21*j)⟩) ++
  run k 2 (fun j => ⟨-(-5-21*j),-(61+42*(k:Int)),-(5-61-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨-(5-61-42*(k:Int)+21*j),-(-5-21*j),-(61+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(61+42*(k:Int)),-(-14-21*j),-(14-61-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(14-61-42*(k:Int)+21*j),-(61+42*(k:Int)),-(-14-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-14-21*j),-(14-61-42*(k:Int)+21*j),-(61+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(61+42*(k:Int)),-(14-61-42*(k:Int)+21*j),-(-14-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-14-21*j),-(61+42*(k:Int)),-(14-61-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(14-61-42*(k:Int)+21*j),-(-14-21*j),-(61+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(68+42*(k:Int)),(-7-21*j),(7-68-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(7-68-42*(k:Int)+21*j),(68+42*(k:Int)),(-7-21*j)⟩) ++
  run k 2 (fun j => ⟨(-7-21*j),(7-68-42*(k:Int)+21*j),(68+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(68+42*(k:Int)),(7-68-42*(k:Int)+21*j),(-7-21*j)⟩) ++
  run k 2 (fun j => ⟨(-7-21*j),(68+42*(k:Int)),(7-68-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(7-68-42*(k:Int)+21*j),(-7-21*j),(68+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(68+42*(k:Int)),(-16-21*j),(16-68-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(16-68-42*(k:Int)+21*j),(68+42*(k:Int)),(-16-21*j)⟩) ++
  run k 1 (fun j => ⟨(-16-21*j),(16-68-42*(k:Int)+21*j),(68+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(68+42*(k:Int)),(16-68-42*(k:Int)+21*j),(-16-21*j)⟩) ++
  run k 1 (fun j => ⟨(-16-21*j),(68+42*(k:Int)),(16-68-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(16-68-42*(k:Int)+21*j),(-16-21*j),(68+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(68+42*(k:Int)),(-19-21*j),(19-68-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(19-68-42*(k:Int)+21*j),(68+42*(k:Int)),(-19-21*j)⟩) ++
  run k 1 (fun j => ⟨(-19-21*j),(19-68-42*(k:Int)+21*j),(68+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(68+42*(k:Int)),(19-68-42*(k:Int)+21*j),(-19-21*j)⟩) ++
  run k 1 (fun j => ⟨(-19-21*j),(68+42*(k:Int)),(19-68-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(19-68-42*(k:Int)+21*j),(-19-21*j),(68+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(77+42*(k:Int)),(-7-21*j),(7-77-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(7-77-42*(k:Int)+21*j),(77+42*(k:Int)),(-7-21*j)⟩) ++
  run k 2 (fun j => ⟨(-7-21*j),(7-77-42*(k:Int)+21*j),(77+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(77+42*(k:Int)),(7-77-42*(k:Int)+21*j),(-7-21*j)⟩) ++
  run k 2 (fun j => ⟨(-7-21*j),(77+42*(k:Int)),(7-77-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(7-77-42*(k:Int)+21*j),(-7-21*j),(77+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(77+42*(k:Int)),(-16-21*j),(16-77-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(16-77-42*(k:Int)+21*j),(77+42*(k:Int)),(-16-21*j)⟩) ++
  run k 2 (fun j => ⟨(-16-21*j),(16-77-42*(k:Int)+21*j),(77+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(77+42*(k:Int)),(16-77-42*(k:Int)+21*j),(-16-21*j)⟩) ++
  run k 2 (fun j => ⟨(-16-21*j),(77+42*(k:Int)),(16-77-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(16-77-42*(k:Int)+21*j),(-16-21*j),(77+42*(k:Int))⟩)
def row7 (k : Nat) : List P :=
  run k 2 (fun j => ⟨-(78+42*(k:Int)),-(-6-21*j),-(6-78-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨-(6-78-42*(k:Int)+21*j),-(78+42*(k:Int)),-(-6-21*j)⟩) ++
  run k 2 (fun j => ⟨-(-6-21*j),-(6-78-42*(k:Int)+21*j),-(78+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨-(78+42*(k:Int)),-(6-78-42*(k:Int)+21*j),-(-6-21*j)⟩) ++
  run k 2 (fun j => ⟨-(-6-21*j),-(78+42*(k:Int)),-(6-78-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨-(6-78-42*(k:Int)+21*j),-(-6-21*j),-(78+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨-(78+42*(k:Int)),-(-18-21*j),-(18-78-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨-(18-78-42*(k:Int)+21*j),-(78+42*(k:Int)),-(-18-21*j)⟩) ++
  run k 2 (fun j => ⟨-(-18-21*j),-(18-78-42*(k:Int)+21*j),-(78+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(78+42*(k:Int)),-(18-78-42*(k:Int)+21*j),-(-18-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-18-21*j),-(78+42*(k:Int)),-(18-78-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(18-78-42*(k:Int)+21*j),-(-18-21*j),-(78+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(81+42*(k:Int)),(-3-21*j),(3-81-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(3-81-42*(k:Int)+21*j),(81+42*(k:Int)),(-3-21*j)⟩) ++
  run k 2 (fun j => ⟨(-3-21*j),(3-81-42*(k:Int)+21*j),(81+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(81+42*(k:Int)),(3-81-42*(k:Int)+21*j),(-3-21*j)⟩) ++
  run k 2 (fun j => ⟨(-3-21*j),(81+42*(k:Int)),(3-81-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(3-81-42*(k:Int)+21*j),(-3-21*j),(81+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(81+42*(k:Int)),(-12-21*j),(12-81-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(12-81-42*(k:Int)+21*j),(81+42*(k:Int)),(-12-21*j)⟩) ++
  run k 2 (fun j => ⟨(-12-21*j),(12-81-42*(k:Int)+21*j),(81+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(81+42*(k:Int)),(12-81-42*(k:Int)+21*j),(-12-21*j)⟩) ++
  run k 2 (fun j => ⟨(-12-21*j),(81+42*(k:Int)),(12-81-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(12-81-42*(k:Int)+21*j),(-12-21*j),(81+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(81+42*(k:Int)),(-15-21*j),(15-81-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(15-81-42*(k:Int)+21*j),(81+42*(k:Int)),(-15-21*j)⟩) ++
  run k 2 (fun j => ⟨(-15-21*j),(15-81-42*(k:Int)+21*j),(81+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(81+42*(k:Int)),(15-81-42*(k:Int)+21*j),(-15-21*j)⟩) ++
  run k 2 (fun j => ⟨(-15-21*j),(81+42*(k:Int)),(15-81-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(15-81-42*(k:Int)+21*j),(-15-21*j),(81+42*(k:Int))⟩)
/-- `layer` 是待证的几何描述。`validity` 证明它满足生长规则，`follows` 给出其与实际过程的一致性。 -/
def layer (n : Nat) : List P :=
  match n with
  | 0 => [⟨0,0,0⟩]
  | 1 => [⟨-4,-4,8⟩, ⟨-4,8,-4⟩, ⟨8,-4,-4⟩]
  | 2 => [⟨-7,-7,14⟩, ⟨-7,2,5⟩, ⟨-7,5,2⟩, ⟨-7,14,-7⟩, ⟨2,-7,5⟩, ⟨2,5,-7⟩, ⟨5,-7,2⟩, ⟨5,2,-7⟩, ⟨14,-7,-7⟩]
  | 3 => [⟨-15,-3,18⟩, ⟨-15,6,9⟩, ⟨-15,9,6⟩, ⟨-15,18,-3⟩, ⟨-3,-15,18⟩, ⟨-3,18,-15⟩, ⟨6,-15,9⟩, ⟨6,9,-15⟩, ⟨9,-15,6⟩, ⟨9,6,-15⟩, ⟨18,-15,-3⟩, ⟨18,-3,-15⟩]
  | 4 => [⟨-21,0,21⟩, ⟨-21,9,12⟩, ⟨-21,12,9⟩, ⟨-21,21,0⟩, ⟨-12,-9,21⟩, ⟨-12,0,12⟩, ⟨-12,12,0⟩, ⟨-12,21,-9⟩, ⟨-9,-12,21⟩, ⟨-9,21,-12⟩, ⟨0,-21,21⟩, ⟨0,-12,12⟩, ⟨0,12,-12⟩, ⟨0,21,-21⟩, ⟨9,-21,12⟩, ⟨9,12,-21⟩, ⟨12,-21,9⟩, ⟨12,-12,0⟩, ⟨12,0,-12⟩, ⟨12,9,-21⟩, ⟨21,-21,0⟩, ⟨21,-12,-9⟩, ⟨21,-9,-12⟩, ⟨21,0,-21⟩]
  | 5 => [⟨-25,-4,29⟩, ⟨-25,5,20⟩, ⟨-25,8,17⟩, ⟨-25,17,8⟩, ⟨-25,20,5⟩, ⟨-25,29,-4⟩, ⟨-16,-13,29⟩, ⟨-16,29,-13⟩, ⟨-13,-16,29⟩, ⟨-13,29,-16⟩, ⟨-4,-25,29⟩, ⟨-4,29,-25⟩, ⟨5,-25,20⟩, ⟨5,20,-25⟩, ⟨8,-25,17⟩, ⟨8,17,-25⟩, ⟨17,-25,8⟩, ⟨17,8,-25⟩, ⟨20,-25,5⟩, ⟨20,5,-25⟩, ⟨29,-25,-4⟩, ⟨29,-16,-13⟩, ⟨29,-13,-16⟩, ⟨29,-4,-25⟩]
  | 6 => [⟨-28,-7,35⟩, ⟨-28,2,26⟩, ⟨-28,14,14⟩, ⟨-28,26,2⟩, ⟨-28,35,-7⟩, ⟨-19,-16,35⟩, ⟨-19,-7,26⟩, ⟨-19,2,17⟩, ⟨-19,5,14⟩, ⟨-19,14,5⟩, ⟨-19,17,2⟩, ⟨-19,26,-7⟩, ⟨-19,35,-16⟩, ⟨-16,-19,35⟩, ⟨-16,35,-19⟩, ⟨-7,-28,35⟩, ⟨-7,-19,26⟩, ⟨-7,26,-19⟩, ⟨-7,35,-28⟩, ⟨2,-28,26⟩, ⟨2,-19,17⟩, ⟨2,17,-19⟩, ⟨2,26,-28⟩, ⟨5,-19,14⟩, ⟨5,14,-19⟩, ⟨14,-28,14⟩, ⟨14,-19,5⟩, ⟨14,5,-19⟩, ⟨14,14,-28⟩, ⟨17,-19,2⟩, ⟨17,2,-19⟩, ⟨26,-28,2⟩, ⟨26,-19,-7⟩, ⟨26,-7,-19⟩, ⟨26,2,-28⟩, ⟨35,-28,-7⟩, ⟨35,-19,-16⟩, ⟨35,-16,-19⟩, ⟨35,-7,-28⟩]
  | 7 => [⟨-36,-3,39⟩, ⟨-36,6,30⟩, ⟨-36,18,18⟩, ⟨-36,30,6⟩, ⟨-36,39,-3⟩, ⟨-27,-12,39⟩, ⟨-27,39,-12⟩, ⟨-24,-15,39⟩, ⟨-24,39,-15⟩, ⟨-15,-24,39⟩, ⟨-15,39,-24⟩, ⟨-12,-27,39⟩, ⟨-12,39,-27⟩, ⟨-3,-36,39⟩, ⟨-3,39,-36⟩, ⟨6,-36,30⟩, ⟨6,30,-36⟩, ⟨18,-36,18⟩, ⟨18,18,-36⟩, ⟨30,-36,6⟩, ⟨30,6,-36⟩, ⟨39,-36,-3⟩, ⟨39,-27,-12⟩, ⟨39,-24,-15⟩, ⟨39,-15,-24⟩, ⟨39,-12,-27⟩, ⟨39,-3,-36⟩]
  | m+8 =>
    match m%8 with
    | 0 => row0 (m/8)
    | 1 => row1 (m/8)
    | 2 => row2 (m/8)
    | 3 => row3 (m/8)
    | 4 => row4 (m/8)
    | 5 => row5 (m/8)
    | 6 => row6 (m/8)
    | _ => row7 (m/8)

def past : Nat → Old
  | 0 => []
  | n+1 => tagged n (layer n) ++ past n
def actual (n : Nat) := grow (n+1) (layer n) (past (n+1))
def Valid (n : Nat) := ∀ p, p ∈ actual n ↔ p ∈ layer (n+1)
end Growth

namespace Growth
def bal0 (k : Nat) : List P :=
  (((((run k 1 (fun j => ⟨-(42+42*(k:Int)),-(-9-21*j),-(9-42-42*(k:Int)+21*j)⟩) ++
  (run k 1 (fun j => ⟨-(9-42-42*(k:Int)+21*j),-(42+42*(k:Int)),-(-9-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-9-21*j),-(9-42-42*(k:Int)+21*j),-(42+42*(k:Int))⟩))) ++
  ((run k 1 (fun j => ⟨-(42+42*(k:Int)),-(9-42-42*(k:Int)+21*j),-(-9-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-9-21*j),-(42+42*(k:Int)),-(9-42-42*(k:Int)+21*j)⟩)) ++
  (run k 1 (fun j => ⟨-(9-42-42*(k:Int)+21*j),-(-9-21*j),-(42+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(42+42*(k:Int)),-(-21-21*j),-(21-42-42*(k:Int)+21*j)⟩)))) ++
  (((run k 1 (fun j => ⟨-(21-42-42*(k:Int)+21*j),-(42+42*(k:Int)),-(-21-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-21-21*j),-(21-42-42*(k:Int)+21*j),-(42+42*(k:Int))⟩)) ++
  (run k 0 (fun j => ⟨-(42+42*(k:Int)),-(21-42-42*(k:Int)+21*j),-(-21-21*j)⟩) ++
  run k 0 (fun j => ⟨-(-21-21*j),-(42+42*(k:Int)),-(21-42-42*(k:Int)+21*j)⟩))) ++
  ((run k 0 (fun j => ⟨-(21-42-42*(k:Int)+21*j),-(-21-21*j),-(42+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(33+42*(k:Int)),-(-9-21*j),-(9-33-42*(k:Int)+21*j)⟩)) ++
  (run k 1 (fun j => ⟨-(9-33-42*(k:Int)+21*j),-(33+42*(k:Int)),-(-9-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-9-21*j),-(9-33-42*(k:Int)+21*j),-(33+42*(k:Int))⟩))))) ++
  (((run k 1 (fun j => ⟨-(33+42*(k:Int)),-(9-33-42*(k:Int)+21*j),-(-9-21*j)⟩) ++
  (run k 1 (fun j => ⟨-(-9-21*j),-(33+42*(k:Int)),-(9-33-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(9-33-42*(k:Int)+21*j),-(-9-21*j),-(33+42*(k:Int))⟩))) ++
  ((run k 1 (fun j => ⟨-(33+42*(k:Int)),-(-12-21*j),-(12-33-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(12-33-42*(k:Int)+21*j),-(33+42*(k:Int)),-(-12-21*j)⟩)) ++
  (run k 1 (fun j => ⟨-(-12-21*j),-(12-33-42*(k:Int)+21*j),-(33+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(33+42*(k:Int)),-(12-33-42*(k:Int)+21*j),-(-12-21*j)⟩)))) ++
  (((run k 1 (fun j => ⟨-(-12-21*j),-(33+42*(k:Int)),-(12-33-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(12-33-42*(k:Int)+21*j),-(-12-21*j),-(33+42*(k:Int))⟩)) ++
  (run k 0 (fun j => ⟨-(33+42*(k:Int)),-(-21-21*j),-(21-33-42*(k:Int)+21*j)⟩) ++
  run k 0 (fun j => ⟨-(21-33-42*(k:Int)+21*j),-(33+42*(k:Int)),-(-21-21*j)⟩))) ++
  ((run k 0 (fun j => ⟨-(-21-21*j),-(21-33-42*(k:Int)+21*j),-(33+42*(k:Int))⟩) ++
  run k 0 (fun j => ⟨-(33+42*(k:Int)),-(21-33-42*(k:Int)+21*j),-(-21-21*j)⟩)) ++
  (run k 0 (fun j => ⟨-(-21-21*j),-(33+42*(k:Int)),-(21-33-42*(k:Int)+21*j)⟩) ++
  run k 0 (fun j => ⟨-(21-33-42*(k:Int)+21*j),-(-21-21*j),-(33+42*(k:Int))⟩)))))) ++
  ((((run k 1 (fun j => ⟨(33+42*(k:Int)),(-0-21*j),(0-33-42*(k:Int)+21*j)⟩) ++
  (run k 1 (fun j => ⟨(0-33-42*(k:Int)+21*j),(33+42*(k:Int)),(-0-21*j)⟩) ++
  run k 1 (fun j => ⟨(-0-21*j),(0-33-42*(k:Int)+21*j),(33+42*(k:Int))⟩))) ++
  ((run k 1 (fun j => ⟨(33+42*(k:Int)),(0-33-42*(k:Int)+21*j),(-0-21*j)⟩) ++
  run k 1 (fun j => ⟨(-0-21*j),(33+42*(k:Int)),(0-33-42*(k:Int)+21*j)⟩)) ++
  (run k 1 (fun j => ⟨(0-33-42*(k:Int)+21*j),(-0-21*j),(33+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(33+42*(k:Int)),(-9-21*j),(9-33-42*(k:Int)+21*j)⟩)))) ++
  (((run k 1 (fun j => ⟨(9-33-42*(k:Int)+21*j),(33+42*(k:Int)),(-9-21*j)⟩) ++
  run k 1 (fun j => ⟨(-9-21*j),(9-33-42*(k:Int)+21*j),(33+42*(k:Int))⟩)) ++
  (run k 1 (fun j => ⟨(33+42*(k:Int)),(9-33-42*(k:Int)+21*j),(-9-21*j)⟩) ++
  run k 1 (fun j => ⟨(-9-21*j),(33+42*(k:Int)),(9-33-42*(k:Int)+21*j)⟩))) ++
  ((run k 1 (fun j => ⟨(9-33-42*(k:Int)+21*j),(-9-21*j),(33+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(33+42*(k:Int)),(-12-21*j),(12-33-42*(k:Int)+21*j)⟩)) ++
  (run k 1 (fun j => ⟨(12-33-42*(k:Int)+21*j),(33+42*(k:Int)),(-12-21*j)⟩) ++
  run k 1 (fun j => ⟨(-12-21*j),(12-33-42*(k:Int)+21*j),(33+42*(k:Int))⟩))))) ++
  (((run k 1 (fun j => ⟨(33+42*(k:Int)),(12-33-42*(k:Int)+21*j),(-12-21*j)⟩) ++
  (run k 1 (fun j => ⟨(-12-21*j),(33+42*(k:Int)),(12-33-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(12-33-42*(k:Int)+21*j),(-12-21*j),(33+42*(k:Int))⟩))) ++
  ((run k 2 (fun j => ⟨(42+42*(k:Int)),(-0-21*j),(0-42-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(0-42-42*(k:Int)+21*j),(42+42*(k:Int)),(-0-21*j)⟩)) ++
  (run k 2 (fun j => ⟨(-0-21*j),(0-42-42*(k:Int)+21*j),(42+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(42+42*(k:Int)),(0-42-42*(k:Int)+21*j),(-0-21*j)⟩)))) ++
  (((run k 1 (fun j => ⟨(-0-21*j),(42+42*(k:Int)),(0-42-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(0-42-42*(k:Int)+21*j),(-0-21*j),(42+42*(k:Int))⟩)) ++
  (run k 1 (fun j => ⟨(42+42*(k:Int)),(-9-21*j),(9-42-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(9-42-42*(k:Int)+21*j),(42+42*(k:Int)),(-9-21*j)⟩))) ++
  ((run k 1 (fun j => ⟨(-9-21*j),(9-42-42*(k:Int)+21*j),(42+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(42+42*(k:Int)),(9-42-42*(k:Int)+21*j),(-9-21*j)⟩)) ++
  (run k 1 (fun j => ⟨(-9-21*j),(42+42*(k:Int)),(9-42-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(9-42-42*(k:Int)+21*j),(-9-21*j),(42+42*(k:Int))⟩)))))))
def bal1 (k : Nat) : List P :=
  ((((run k 1 (fun j => ⟨-(46+42*(k:Int)),-(-5-21*j),-(5-46-42*(k:Int)+21*j)⟩) ++
  (run k 1 (fun j => ⟨-(5-46-42*(k:Int)+21*j),-(46+42*(k:Int)),-(-5-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-5-21*j),-(5-46-42*(k:Int)+21*j),-(46+42*(k:Int))⟩))) ++
  ((run k 1 (fun j => ⟨-(46+42*(k:Int)),-(5-46-42*(k:Int)+21*j),-(-5-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-5-21*j),-(46+42*(k:Int)),-(5-46-42*(k:Int)+21*j)⟩)) ++
  (run k 1 (fun j => ⟨-(5-46-42*(k:Int)+21*j),-(-5-21*j),-(46+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(46+42*(k:Int)),-(-8-21*j),-(8-46-42*(k:Int)+21*j)⟩)))) ++
  (((run k 1 (fun j => ⟨-(8-46-42*(k:Int)+21*j),-(46+42*(k:Int)),-(-8-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-8-21*j),-(8-46-42*(k:Int)+21*j),-(46+42*(k:Int))⟩)) ++
  (run k 1 (fun j => ⟨-(46+42*(k:Int)),-(8-46-42*(k:Int)+21*j),-(-8-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-8-21*j),-(46+42*(k:Int)),-(8-46-42*(k:Int)+21*j)⟩))) ++
  ((run k 1 (fun j => ⟨-(8-46-42*(k:Int)+21*j),-(-8-21*j),-(46+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(46+42*(k:Int)),-(-17-21*j),-(17-46-42*(k:Int)+21*j)⟩)) ++
  (run k 1 (fun j => ⟨-(17-46-42*(k:Int)+21*j),-(46+42*(k:Int)),-(-17-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-17-21*j),-(17-46-42*(k:Int)+21*j),-(46+42*(k:Int))⟩))))) ++
  (((run k 1 (fun j => ⟨-(46+42*(k:Int)),-(17-46-42*(k:Int)+21*j),-(-17-21*j)⟩) ++
  (run k 1 (fun j => ⟨-(-17-21*j),-(46+42*(k:Int)),-(17-46-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(17-46-42*(k:Int)+21*j),-(-17-21*j),-(46+42*(k:Int))⟩))) ++
  ((run k 2 (fun j => ⟨(50+42*(k:Int)),(-4-21*j),(4-50-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(4-50-42*(k:Int)+21*j),(50+42*(k:Int)),(-4-21*j)⟩)) ++
  (run k 2 (fun j => ⟨(-4-21*j),(4-50-42*(k:Int)+21*j),(50+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(50+42*(k:Int)),(4-50-42*(k:Int)+21*j),(-4-21*j)⟩)))) ++
  (((run k 1 (fun j => ⟨(-4-21*j),(50+42*(k:Int)),(4-50-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(4-50-42*(k:Int)+21*j),(-4-21*j),(50+42*(k:Int))⟩)) ++
  (run k 1 (fun j => ⟨(50+42*(k:Int)),(-13-21*j),(13-50-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(13-50-42*(k:Int)+21*j),(50+42*(k:Int)),(-13-21*j)⟩))) ++
  ((run k 1 (fun j => ⟨(-13-21*j),(13-50-42*(k:Int)+21*j),(50+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(50+42*(k:Int)),(13-50-42*(k:Int)+21*j),(-13-21*j)⟩)) ++
  (run k 1 (fun j => ⟨(-13-21*j),(50+42*(k:Int)),(13-50-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(13-50-42*(k:Int)+21*j),(-13-21*j),(50+42*(k:Int))⟩))))))
def bal2 (k : Nat) : List P :=
  (((((run k 2 (fun j => ⟨-(49+42*(k:Int)),-(-2-21*j),-(2-49-42*(k:Int)+21*j)⟩) ++
  (run k 2 (fun j => ⟨-(2-49-42*(k:Int)+21*j),-(49+42*(k:Int)),-(-2-21*j)⟩) ++
  run k 2 (fun j => ⟨-(-2-21*j),-(2-49-42*(k:Int)+21*j),-(49+42*(k:Int))⟩))) ++
  ((run k 2 (fun j => ⟨-(49+42*(k:Int)),-(2-49-42*(k:Int)+21*j),-(-2-21*j)⟩) ++
  run k 2 (fun j => ⟨-(-2-21*j),-(49+42*(k:Int)),-(2-49-42*(k:Int)+21*j)⟩)) ++
  (run k 2 (fun j => ⟨-(2-49-42*(k:Int)+21*j),-(-2-21*j),-(49+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(49+42*(k:Int)),-(-14-21*j),-(14-49-42*(k:Int)+21*j)⟩)))) ++
  (((run k 1 (fun j => ⟨-(14-49-42*(k:Int)+21*j),-(49+42*(k:Int)),-(-14-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-14-21*j),-(14-49-42*(k:Int)+21*j),-(49+42*(k:Int))⟩)) ++
  (run k 1 (fun j => ⟨-(49+42*(k:Int)),-(14-49-42*(k:Int)+21*j),-(-14-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-14-21*j),-(49+42*(k:Int)),-(14-49-42*(k:Int)+21*j)⟩))) ++
  ((run k 1 (fun j => ⟨-(14-49-42*(k:Int)+21*j),-(-14-21*j),-(49+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(40+42*(k:Int)),-(-2-21*j),-(2-40-42*(k:Int)+21*j)⟩)) ++
  (run k 1 (fun j => ⟨-(2-40-42*(k:Int)+21*j),-(40+42*(k:Int)),-(-2-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-2-21*j),-(2-40-42*(k:Int)+21*j),-(40+42*(k:Int))⟩))))) ++
  (((run k 1 (fun j => ⟨-(40+42*(k:Int)),-(2-40-42*(k:Int)+21*j),-(-2-21*j)⟩) ++
  (run k 1 (fun j => ⟨-(-2-21*j),-(40+42*(k:Int)),-(2-40-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(2-40-42*(k:Int)+21*j),-(-2-21*j),-(40+42*(k:Int))⟩))) ++
  ((run k 1 (fun j => ⟨-(40+42*(k:Int)),-(-5-21*j),-(5-40-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(5-40-42*(k:Int)+21*j),-(40+42*(k:Int)),-(-5-21*j)⟩)) ++
  (run k 1 (fun j => ⟨-(-5-21*j),-(5-40-42*(k:Int)+21*j),-(40+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(40+42*(k:Int)),-(5-40-42*(k:Int)+21*j),-(-5-21*j)⟩)))) ++
  (((run k 1 (fun j => ⟨-(-5-21*j),-(40+42*(k:Int)),-(5-40-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(5-40-42*(k:Int)+21*j),-(-5-21*j),-(40+42*(k:Int))⟩)) ++
  (run k 1 (fun j => ⟨-(40+42*(k:Int)),-(-14-21*j),-(14-40-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(14-40-42*(k:Int)+21*j),-(40+42*(k:Int)),-(-14-21*j)⟩))) ++
  ((run k 1 (fun j => ⟨-(-14-21*j),-(14-40-42*(k:Int)+21*j),-(40+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(40+42*(k:Int)),-(14-40-42*(k:Int)+21*j),-(-14-21*j)⟩)) ++
  (run k 1 (fun j => ⟨-(-14-21*j),-(40+42*(k:Int)),-(14-40-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(14-40-42*(k:Int)+21*j),-(-14-21*j),-(40+42*(k:Int))⟩)))))) ++
  ((((run k 1 (fun j => ⟨(47+42*(k:Int)),(-7-21*j),(7-47-42*(k:Int)+21*j)⟩) ++
  (run k 1 (fun j => ⟨(7-47-42*(k:Int)+21*j),(47+42*(k:Int)),(-7-21*j)⟩) ++
  run k 1 (fun j => ⟨(-7-21*j),(7-47-42*(k:Int)+21*j),(47+42*(k:Int))⟩))) ++
  ((run k 1 (fun j => ⟨(47+42*(k:Int)),(7-47-42*(k:Int)+21*j),(-7-21*j)⟩) ++
  run k 1 (fun j => ⟨(-7-21*j),(47+42*(k:Int)),(7-47-42*(k:Int)+21*j)⟩)) ++
  (run k 1 (fun j => ⟨(7-47-42*(k:Int)+21*j),(-7-21*j),(47+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(47+42*(k:Int)),(-16-21*j),(16-47-42*(k:Int)+21*j)⟩)))) ++
  (((run k 1 (fun j => ⟨(16-47-42*(k:Int)+21*j),(47+42*(k:Int)),(-16-21*j)⟩) ++
  run k 1 (fun j => ⟨(-16-21*j),(16-47-42*(k:Int)+21*j),(47+42*(k:Int))⟩)) ++
  (run k 1 (fun j => ⟨(47+42*(k:Int)),(16-47-42*(k:Int)+21*j),(-16-21*j)⟩) ++
  run k 1 (fun j => ⟨(-16-21*j),(47+42*(k:Int)),(16-47-42*(k:Int)+21*j)⟩))) ++
  ((run k 1 (fun j => ⟨(16-47-42*(k:Int)+21*j),(-16-21*j),(47+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(47+42*(k:Int)),(-19-21*j),(19-47-42*(k:Int)+21*j)⟩)) ++
  (run k 1 (fun j => ⟨(19-47-42*(k:Int)+21*j),(47+42*(k:Int)),(-19-21*j)⟩) ++
  run k 1 (fun j => ⟨(-19-21*j),(19-47-42*(k:Int)+21*j),(47+42*(k:Int))⟩))))) ++
  (((run k 1 (fun j => ⟨(47+42*(k:Int)),(19-47-42*(k:Int)+21*j),(-19-21*j)⟩) ++
  (run k 1 (fun j => ⟨(-19-21*j),(47+42*(k:Int)),(19-47-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(19-47-42*(k:Int)+21*j),(-19-21*j),(47+42*(k:Int))⟩))) ++
  ((run k 2 (fun j => ⟨(56+42*(k:Int)),(-7-21*j),(7-56-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(7-56-42*(k:Int)+21*j),(56+42*(k:Int)),(-7-21*j)⟩)) ++
  (run k 2 (fun j => ⟨(-7-21*j),(7-56-42*(k:Int)+21*j),(56+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(56+42*(k:Int)),(7-56-42*(k:Int)+21*j),(-7-21*j)⟩)))) ++
  (((run k 1 (fun j => ⟨(-7-21*j),(56+42*(k:Int)),(7-56-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(7-56-42*(k:Int)+21*j),(-7-21*j),(56+42*(k:Int))⟩)) ++
  (run k 1 (fun j => ⟨(56+42*(k:Int)),(-16-21*j),(16-56-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(16-56-42*(k:Int)+21*j),(56+42*(k:Int)),(-16-21*j)⟩))) ++
  ((run k 1 (fun j => ⟨(-16-21*j),(16-56-42*(k:Int)+21*j),(56+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(56+42*(k:Int)),(16-56-42*(k:Int)+21*j),(-16-21*j)⟩)) ++
  (run k 1 (fun j => ⟨(-16-21*j),(56+42*(k:Int)),(16-56-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(16-56-42*(k:Int)+21*j),(-16-21*j),(56+42*(k:Int))⟩)))))))
def bal3 (k : Nat) : List P :=
  ((((run k 2 (fun j => ⟨-(57+42*(k:Int)),-(-6-21*j),-(6-57-42*(k:Int)+21*j)⟩) ++
  (run k 2 (fun j => ⟨-(6-57-42*(k:Int)+21*j),-(57+42*(k:Int)),-(-6-21*j)⟩) ++
  run k 2 (fun j => ⟨-(-6-21*j),-(6-57-42*(k:Int)+21*j),-(57+42*(k:Int))⟩))) ++
  ((run k 2 (fun j => ⟨-(57+42*(k:Int)),-(6-57-42*(k:Int)+21*j),-(-6-21*j)⟩) ++
  run k 2 (fun j => ⟨-(-6-21*j),-(57+42*(k:Int)),-(6-57-42*(k:Int)+21*j)⟩)) ++
  (run k 2 (fun j => ⟨-(6-57-42*(k:Int)+21*j),-(-6-21*j),-(57+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(57+42*(k:Int)),-(-18-21*j),-(18-57-42*(k:Int)+21*j)⟩)))) ++
  (((run k 1 (fun j => ⟨-(18-57-42*(k:Int)+21*j),-(57+42*(k:Int)),-(-18-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-18-21*j),-(18-57-42*(k:Int)+21*j),-(57+42*(k:Int))⟩)) ++
  (run k 1 (fun j => ⟨-(57+42*(k:Int)),-(18-57-42*(k:Int)+21*j),-(-18-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-18-21*j),-(57+42*(k:Int)),-(18-57-42*(k:Int)+21*j)⟩))) ++
  ((run k 1 (fun j => ⟨-(18-57-42*(k:Int)+21*j),-(-18-21*j),-(57+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(60+42*(k:Int)),(-3-21*j),(3-60-42*(k:Int)+21*j)⟩)) ++
  (run k 2 (fun j => ⟨(3-60-42*(k:Int)+21*j),(60+42*(k:Int)),(-3-21*j)⟩) ++
  run k 2 (fun j => ⟨(-3-21*j),(3-60-42*(k:Int)+21*j),(60+42*(k:Int))⟩))))) ++
  (((run k 2 (fun j => ⟨(60+42*(k:Int)),(3-60-42*(k:Int)+21*j),(-3-21*j)⟩) ++
  (run k 2 (fun j => ⟨(-3-21*j),(60+42*(k:Int)),(3-60-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(3-60-42*(k:Int)+21*j),(-3-21*j),(60+42*(k:Int))⟩))) ++
  ((run k 1 (fun j => ⟨(60+42*(k:Int)),(-12-21*j),(12-60-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(12-60-42*(k:Int)+21*j),(60+42*(k:Int)),(-12-21*j)⟩)) ++
  (run k 1 (fun j => ⟨(-12-21*j),(12-60-42*(k:Int)+21*j),(60+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(60+42*(k:Int)),(12-60-42*(k:Int)+21*j),(-12-21*j)⟩)))) ++
  (((run k 1 (fun j => ⟨(-12-21*j),(60+42*(k:Int)),(12-60-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(12-60-42*(k:Int)+21*j),(-12-21*j),(60+42*(k:Int))⟩)) ++
  (run k 1 (fun j => ⟨(60+42*(k:Int)),(-15-21*j),(15-60-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(15-60-42*(k:Int)+21*j),(60+42*(k:Int)),(-15-21*j)⟩))) ++
  ((run k 1 (fun j => ⟨(-15-21*j),(15-60-42*(k:Int)+21*j),(60+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(60+42*(k:Int)),(15-60-42*(k:Int)+21*j),(-15-21*j)⟩)) ++
  (run k 1 (fun j => ⟨(-15-21*j),(60+42*(k:Int)),(15-60-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(15-60-42*(k:Int)+21*j),(-15-21*j),(60+42*(k:Int))⟩))))))
def bal4 (k : Nat) : List P :=
  (((((run k 2 (fun j => ⟨-(63+42*(k:Int)),-(-9-21*j),-(9-63-42*(k:Int)+21*j)⟩) ++
  (run k 2 (fun j => ⟨-(9-63-42*(k:Int)+21*j),-(63+42*(k:Int)),-(-9-21*j)⟩) ++
  run k 2 (fun j => ⟨-(-9-21*j),-(9-63-42*(k:Int)+21*j),-(63+42*(k:Int))⟩))) ++
  ((run k 2 (fun j => ⟨-(63+42*(k:Int)),-(9-63-42*(k:Int)+21*j),-(-9-21*j)⟩) ++
  run k 2 (fun j => ⟨-(-9-21*j),-(63+42*(k:Int)),-(9-63-42*(k:Int)+21*j)⟩)) ++
  (run k 2 (fun j => ⟨-(9-63-42*(k:Int)+21*j),-(-9-21*j),-(63+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(63+42*(k:Int)),-(-21-21*j),-(21-63-42*(k:Int)+21*j)⟩)))) ++
  (((run k 1 (fun j => ⟨-(21-63-42*(k:Int)+21*j),-(63+42*(k:Int)),-(-21-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-21-21*j),-(21-63-42*(k:Int)+21*j),-(63+42*(k:Int))⟩)) ++
  (run k 1 (fun j => ⟨-(63+42*(k:Int)),-(21-63-42*(k:Int)+21*j),-(-21-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-21-21*j),-(63+42*(k:Int)),-(21-63-42*(k:Int)+21*j)⟩))) ++
  ((run k 1 (fun j => ⟨-(21-63-42*(k:Int)+21*j),-(-21-21*j),-(63+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(54+42*(k:Int)),-(-9-21*j),-(9-54-42*(k:Int)+21*j)⟩)) ++
  (run k 1 (fun j => ⟨-(9-54-42*(k:Int)+21*j),-(54+42*(k:Int)),-(-9-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-9-21*j),-(9-54-42*(k:Int)+21*j),-(54+42*(k:Int))⟩))))) ++
  (((run k 1 (fun j => ⟨-(54+42*(k:Int)),-(9-54-42*(k:Int)+21*j),-(-9-21*j)⟩) ++
  (run k 1 (fun j => ⟨-(-9-21*j),-(54+42*(k:Int)),-(9-54-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(9-54-42*(k:Int)+21*j),-(-9-21*j),-(54+42*(k:Int))⟩))) ++
  ((run k 1 (fun j => ⟨-(54+42*(k:Int)),-(-12-21*j),-(12-54-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(12-54-42*(k:Int)+21*j),-(54+42*(k:Int)),-(-12-21*j)⟩)) ++
  (run k 1 (fun j => ⟨-(-12-21*j),-(12-54-42*(k:Int)+21*j),-(54+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(54+42*(k:Int)),-(12-54-42*(k:Int)+21*j),-(-12-21*j)⟩)))) ++
  (((run k 1 (fun j => ⟨-(-12-21*j),-(54+42*(k:Int)),-(12-54-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(12-54-42*(k:Int)+21*j),-(-12-21*j),-(54+42*(k:Int))⟩)) ++
  (run k 1 (fun j => ⟨-(54+42*(k:Int)),-(-21-21*j),-(21-54-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(21-54-42*(k:Int)+21*j),-(54+42*(k:Int)),-(-21-21*j)⟩))) ++
  ((run k 1 (fun j => ⟨-(-21-21*j),-(21-54-42*(k:Int)+21*j),-(54+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(54+42*(k:Int)),-(21-54-42*(k:Int)+21*j),-(-21-21*j)⟩)) ++
  (run k 1 (fun j => ⟨-(-21-21*j),-(54+42*(k:Int)),-(21-54-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(21-54-42*(k:Int)+21*j),-(-21-21*j),-(54+42*(k:Int))⟩)))))) ++
  ((((run k 2 (fun j => ⟨(54+42*(k:Int)),(-0-21*j),(0-54-42*(k:Int)+21*j)⟩) ++
  (run k 2 (fun j => ⟨(0-54-42*(k:Int)+21*j),(54+42*(k:Int)),(-0-21*j)⟩) ++
  run k 2 (fun j => ⟨(-0-21*j),(0-54-42*(k:Int)+21*j),(54+42*(k:Int))⟩))) ++
  ((run k 2 (fun j => ⟨(54+42*(k:Int)),(0-54-42*(k:Int)+21*j),(-0-21*j)⟩) ++
  run k 2 (fun j => ⟨(-0-21*j),(54+42*(k:Int)),(0-54-42*(k:Int)+21*j)⟩)) ++
  (run k 2 (fun j => ⟨(0-54-42*(k:Int)+21*j),(-0-21*j),(54+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(54+42*(k:Int)),(-9-21*j),(9-54-42*(k:Int)+21*j)⟩)))) ++
  (((run k 1 (fun j => ⟨(9-54-42*(k:Int)+21*j),(54+42*(k:Int)),(-9-21*j)⟩) ++
  run k 1 (fun j => ⟨(-9-21*j),(9-54-42*(k:Int)+21*j),(54+42*(k:Int))⟩)) ++
  (run k 1 (fun j => ⟨(54+42*(k:Int)),(9-54-42*(k:Int)+21*j),(-9-21*j)⟩) ++
  run k 1 (fun j => ⟨(-9-21*j),(54+42*(k:Int)),(9-54-42*(k:Int)+21*j)⟩))) ++
  ((run k 1 (fun j => ⟨(9-54-42*(k:Int)+21*j),(-9-21*j),(54+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(54+42*(k:Int)),(-12-21*j),(12-54-42*(k:Int)+21*j)⟩)) ++
  (run k 1 (fun j => ⟨(12-54-42*(k:Int)+21*j),(54+42*(k:Int)),(-12-21*j)⟩) ++
  run k 1 (fun j => ⟨(-12-21*j),(12-54-42*(k:Int)+21*j),(54+42*(k:Int))⟩))))) ++
  (((run k 1 (fun j => ⟨(54+42*(k:Int)),(12-54-42*(k:Int)+21*j),(-12-21*j)⟩) ++
  (run k 1 (fun j => ⟨(-12-21*j),(54+42*(k:Int)),(12-54-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(12-54-42*(k:Int)+21*j),(-12-21*j),(54+42*(k:Int))⟩))) ++
  ((run k 2 (fun j => ⟨(63+42*(k:Int)),(-0-21*j),(0-63-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(0-63-42*(k:Int)+21*j),(63+42*(k:Int)),(-0-21*j)⟩)) ++
  (run k 2 (fun j => ⟨(-0-21*j),(0-63-42*(k:Int)+21*j),(63+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(63+42*(k:Int)),(0-63-42*(k:Int)+21*j),(-0-21*j)⟩)))) ++
  (((run k 2 (fun j => ⟨(-0-21*j),(63+42*(k:Int)),(0-63-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(0-63-42*(k:Int)+21*j),(-0-21*j),(63+42*(k:Int))⟩)) ++
  (run k 2 (fun j => ⟨(63+42*(k:Int)),(-9-21*j),(9-63-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(9-63-42*(k:Int)+21*j),(63+42*(k:Int)),(-9-21*j)⟩))) ++
  ((run k 2 (fun j => ⟨(-9-21*j),(9-63-42*(k:Int)+21*j),(63+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(63+42*(k:Int)),(9-63-42*(k:Int)+21*j),(-9-21*j)⟩)) ++
  (run k 2 (fun j => ⟨(-9-21*j),(63+42*(k:Int)),(9-63-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(9-63-42*(k:Int)+21*j),(-9-21*j),(63+42*(k:Int))⟩)))))))
def bal5 (k : Nat) : List P :=
  ((((run k 2 (fun j => ⟨-(67+42*(k:Int)),-(-5-21*j),-(5-67-42*(k:Int)+21*j)⟩) ++
  (run k 2 (fun j => ⟨-(5-67-42*(k:Int)+21*j),-(67+42*(k:Int)),-(-5-21*j)⟩) ++
  run k 2 (fun j => ⟨-(-5-21*j),-(5-67-42*(k:Int)+21*j),-(67+42*(k:Int))⟩))) ++
  ((run k 2 (fun j => ⟨-(67+42*(k:Int)),-(5-67-42*(k:Int)+21*j),-(-5-21*j)⟩) ++
  run k 2 (fun j => ⟨-(-5-21*j),-(67+42*(k:Int)),-(5-67-42*(k:Int)+21*j)⟩)) ++
  (run k 2 (fun j => ⟨-(5-67-42*(k:Int)+21*j),-(-5-21*j),-(67+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨-(67+42*(k:Int)),-(-8-21*j),-(8-67-42*(k:Int)+21*j)⟩)))) ++
  (((run k 2 (fun j => ⟨-(8-67-42*(k:Int)+21*j),-(67+42*(k:Int)),-(-8-21*j)⟩) ++
  run k 2 (fun j => ⟨-(-8-21*j),-(8-67-42*(k:Int)+21*j),-(67+42*(k:Int))⟩)) ++
  (run k 2 (fun j => ⟨-(67+42*(k:Int)),-(8-67-42*(k:Int)+21*j),-(-8-21*j)⟩) ++
  run k 2 (fun j => ⟨-(-8-21*j),-(67+42*(k:Int)),-(8-67-42*(k:Int)+21*j)⟩))) ++
  ((run k 2 (fun j => ⟨-(8-67-42*(k:Int)+21*j),-(-8-21*j),-(67+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(67+42*(k:Int)),-(-17-21*j),-(17-67-42*(k:Int)+21*j)⟩)) ++
  (run k 1 (fun j => ⟨-(17-67-42*(k:Int)+21*j),-(67+42*(k:Int)),-(-17-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-17-21*j),-(17-67-42*(k:Int)+21*j),-(67+42*(k:Int))⟩))))) ++
  (((run k 1 (fun j => ⟨-(67+42*(k:Int)),-(17-67-42*(k:Int)+21*j),-(-17-21*j)⟩) ++
  (run k 1 (fun j => ⟨-(-17-21*j),-(67+42*(k:Int)),-(17-67-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(17-67-42*(k:Int)+21*j),-(-17-21*j),-(67+42*(k:Int))⟩))) ++
  ((run k 2 (fun j => ⟨(71+42*(k:Int)),(-4-21*j),(4-71-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(4-71-42*(k:Int)+21*j),(71+42*(k:Int)),(-4-21*j)⟩)) ++
  (run k 2 (fun j => ⟨(-4-21*j),(4-71-42*(k:Int)+21*j),(71+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(71+42*(k:Int)),(4-71-42*(k:Int)+21*j),(-4-21*j)⟩)))) ++
  (((run k 2 (fun j => ⟨(-4-21*j),(71+42*(k:Int)),(4-71-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(4-71-42*(k:Int)+21*j),(-4-21*j),(71+42*(k:Int))⟩)) ++
  (run k 2 (fun j => ⟨(71+42*(k:Int)),(-13-21*j),(13-71-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(13-71-42*(k:Int)+21*j),(71+42*(k:Int)),(-13-21*j)⟩))) ++
  ((run k 2 (fun j => ⟨(-13-21*j),(13-71-42*(k:Int)+21*j),(71+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(71+42*(k:Int)),(13-71-42*(k:Int)+21*j),(-13-21*j)⟩)) ++
  (run k 2 (fun j => ⟨(-13-21*j),(71+42*(k:Int)),(13-71-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(13-71-42*(k:Int)+21*j),(-13-21*j),(71+42*(k:Int))⟩))))))
def bal6 (k : Nat) : List P :=
  (((((run k 2 (fun j => ⟨-(70+42*(k:Int)),-(-2-21*j),-(2-70-42*(k:Int)+21*j)⟩) ++
  (run k 2 (fun j => ⟨-(2-70-42*(k:Int)+21*j),-(70+42*(k:Int)),-(-2-21*j)⟩) ++
  run k 2 (fun j => ⟨-(-2-21*j),-(2-70-42*(k:Int)+21*j),-(70+42*(k:Int))⟩))) ++
  ((run k 2 (fun j => ⟨-(70+42*(k:Int)),-(2-70-42*(k:Int)+21*j),-(-2-21*j)⟩) ++
  run k 2 (fun j => ⟨-(-2-21*j),-(70+42*(k:Int)),-(2-70-42*(k:Int)+21*j)⟩)) ++
  (run k 2 (fun j => ⟨-(2-70-42*(k:Int)+21*j),-(-2-21*j),-(70+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨-(70+42*(k:Int)),-(-14-21*j),-(14-70-42*(k:Int)+21*j)⟩)))) ++
  (((run k 2 (fun j => ⟨-(14-70-42*(k:Int)+21*j),-(70+42*(k:Int)),-(-14-21*j)⟩) ++
  run k 2 (fun j => ⟨-(-14-21*j),-(14-70-42*(k:Int)+21*j),-(70+42*(k:Int))⟩)) ++
  (run k 1 (fun j => ⟨-(70+42*(k:Int)),-(14-70-42*(k:Int)+21*j),-(-14-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-14-21*j),-(70+42*(k:Int)),-(14-70-42*(k:Int)+21*j)⟩))) ++
  ((run k 1 (fun j => ⟨-(14-70-42*(k:Int)+21*j),-(-14-21*j),-(70+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨-(61+42*(k:Int)),-(-2-21*j),-(2-61-42*(k:Int)+21*j)⟩)) ++
  (run k 2 (fun j => ⟨-(2-61-42*(k:Int)+21*j),-(61+42*(k:Int)),-(-2-21*j)⟩) ++
  run k 2 (fun j => ⟨-(-2-21*j),-(2-61-42*(k:Int)+21*j),-(61+42*(k:Int))⟩))))) ++
  (((run k 2 (fun j => ⟨-(61+42*(k:Int)),-(2-61-42*(k:Int)+21*j),-(-2-21*j)⟩) ++
  (run k 2 (fun j => ⟨-(-2-21*j),-(61+42*(k:Int)),-(2-61-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨-(2-61-42*(k:Int)+21*j),-(-2-21*j),-(61+42*(k:Int))⟩))) ++
  ((run k 2 (fun j => ⟨-(61+42*(k:Int)),-(-5-21*j),-(5-61-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨-(5-61-42*(k:Int)+21*j),-(61+42*(k:Int)),-(-5-21*j)⟩)) ++
  (run k 2 (fun j => ⟨-(-5-21*j),-(5-61-42*(k:Int)+21*j),-(61+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨-(61+42*(k:Int)),-(5-61-42*(k:Int)+21*j),-(-5-21*j)⟩)))) ++
  (((run k 2 (fun j => ⟨-(-5-21*j),-(61+42*(k:Int)),-(5-61-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨-(5-61-42*(k:Int)+21*j),-(-5-21*j),-(61+42*(k:Int))⟩)) ++
  (run k 1 (fun j => ⟨-(61+42*(k:Int)),-(-14-21*j),-(14-61-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(14-61-42*(k:Int)+21*j),-(61+42*(k:Int)),-(-14-21*j)⟩))) ++
  ((run k 1 (fun j => ⟨-(-14-21*j),-(14-61-42*(k:Int)+21*j),-(61+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(61+42*(k:Int)),-(14-61-42*(k:Int)+21*j),-(-14-21*j)⟩)) ++
  (run k 1 (fun j => ⟨-(-14-21*j),-(61+42*(k:Int)),-(14-61-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨-(14-61-42*(k:Int)+21*j),-(-14-21*j),-(61+42*(k:Int))⟩)))))) ++
  ((((run k 2 (fun j => ⟨(68+42*(k:Int)),(-7-21*j),(7-68-42*(k:Int)+21*j)⟩) ++
  (run k 2 (fun j => ⟨(7-68-42*(k:Int)+21*j),(68+42*(k:Int)),(-7-21*j)⟩) ++
  run k 2 (fun j => ⟨(-7-21*j),(7-68-42*(k:Int)+21*j),(68+42*(k:Int))⟩))) ++
  ((run k 2 (fun j => ⟨(68+42*(k:Int)),(7-68-42*(k:Int)+21*j),(-7-21*j)⟩) ++
  run k 2 (fun j => ⟨(-7-21*j),(68+42*(k:Int)),(7-68-42*(k:Int)+21*j)⟩)) ++
  (run k 2 (fun j => ⟨(7-68-42*(k:Int)+21*j),(-7-21*j),(68+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(68+42*(k:Int)),(-16-21*j),(16-68-42*(k:Int)+21*j)⟩)))) ++
  (((run k 1 (fun j => ⟨(16-68-42*(k:Int)+21*j),(68+42*(k:Int)),(-16-21*j)⟩) ++
  run k 1 (fun j => ⟨(-16-21*j),(16-68-42*(k:Int)+21*j),(68+42*(k:Int))⟩)) ++
  (run k 1 (fun j => ⟨(68+42*(k:Int)),(16-68-42*(k:Int)+21*j),(-16-21*j)⟩) ++
  run k 1 (fun j => ⟨(-16-21*j),(68+42*(k:Int)),(16-68-42*(k:Int)+21*j)⟩))) ++
  ((run k 1 (fun j => ⟨(16-68-42*(k:Int)+21*j),(-16-21*j),(68+42*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(68+42*(k:Int)),(-19-21*j),(19-68-42*(k:Int)+21*j)⟩)) ++
  (run k 1 (fun j => ⟨(19-68-42*(k:Int)+21*j),(68+42*(k:Int)),(-19-21*j)⟩) ++
  run k 1 (fun j => ⟨(-19-21*j),(19-68-42*(k:Int)+21*j),(68+42*(k:Int))⟩))))) ++
  (((run k 1 (fun j => ⟨(68+42*(k:Int)),(19-68-42*(k:Int)+21*j),(-19-21*j)⟩) ++
  (run k 1 (fun j => ⟨(-19-21*j),(68+42*(k:Int)),(19-68-42*(k:Int)+21*j)⟩) ++
  run k 1 (fun j => ⟨(19-68-42*(k:Int)+21*j),(-19-21*j),(68+42*(k:Int))⟩))) ++
  ((run k 2 (fun j => ⟨(77+42*(k:Int)),(-7-21*j),(7-77-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(7-77-42*(k:Int)+21*j),(77+42*(k:Int)),(-7-21*j)⟩)) ++
  (run k 2 (fun j => ⟨(-7-21*j),(7-77-42*(k:Int)+21*j),(77+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(77+42*(k:Int)),(7-77-42*(k:Int)+21*j),(-7-21*j)⟩)))) ++
  (((run k 2 (fun j => ⟨(-7-21*j),(77+42*(k:Int)),(7-77-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(7-77-42*(k:Int)+21*j),(-7-21*j),(77+42*(k:Int))⟩)) ++
  (run k 2 (fun j => ⟨(77+42*(k:Int)),(-16-21*j),(16-77-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(16-77-42*(k:Int)+21*j),(77+42*(k:Int)),(-16-21*j)⟩))) ++
  ((run k 2 (fun j => ⟨(-16-21*j),(16-77-42*(k:Int)+21*j),(77+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(77+42*(k:Int)),(16-77-42*(k:Int)+21*j),(-16-21*j)⟩)) ++
  (run k 2 (fun j => ⟨(-16-21*j),(77+42*(k:Int)),(16-77-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(16-77-42*(k:Int)+21*j),(-16-21*j),(77+42*(k:Int))⟩)))))))
def bal7 (k : Nat) : List P :=
  ((((run k 2 (fun j => ⟨-(78+42*(k:Int)),-(-6-21*j),-(6-78-42*(k:Int)+21*j)⟩) ++
  (run k 2 (fun j => ⟨-(6-78-42*(k:Int)+21*j),-(78+42*(k:Int)),-(-6-21*j)⟩) ++
  run k 2 (fun j => ⟨-(-6-21*j),-(6-78-42*(k:Int)+21*j),-(78+42*(k:Int))⟩))) ++
  ((run k 2 (fun j => ⟨-(78+42*(k:Int)),-(6-78-42*(k:Int)+21*j),-(-6-21*j)⟩) ++
  run k 2 (fun j => ⟨-(-6-21*j),-(78+42*(k:Int)),-(6-78-42*(k:Int)+21*j)⟩)) ++
  (run k 2 (fun j => ⟨-(6-78-42*(k:Int)+21*j),-(-6-21*j),-(78+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨-(78+42*(k:Int)),-(-18-21*j),-(18-78-42*(k:Int)+21*j)⟩)))) ++
  (((run k 2 (fun j => ⟨-(18-78-42*(k:Int)+21*j),-(78+42*(k:Int)),-(-18-21*j)⟩) ++
  run k 2 (fun j => ⟨-(-18-21*j),-(18-78-42*(k:Int)+21*j),-(78+42*(k:Int))⟩)) ++
  (run k 1 (fun j => ⟨-(78+42*(k:Int)),-(18-78-42*(k:Int)+21*j),-(-18-21*j)⟩) ++
  run k 1 (fun j => ⟨-(-18-21*j),-(78+42*(k:Int)),-(18-78-42*(k:Int)+21*j)⟩))) ++
  ((run k 1 (fun j => ⟨-(18-78-42*(k:Int)+21*j),-(-18-21*j),-(78+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(81+42*(k:Int)),(-3-21*j),(3-81-42*(k:Int)+21*j)⟩)) ++
  (run k 2 (fun j => ⟨(3-81-42*(k:Int)+21*j),(81+42*(k:Int)),(-3-21*j)⟩) ++
  run k 2 (fun j => ⟨(-3-21*j),(3-81-42*(k:Int)+21*j),(81+42*(k:Int))⟩))))) ++
  (((run k 2 (fun j => ⟨(81+42*(k:Int)),(3-81-42*(k:Int)+21*j),(-3-21*j)⟩) ++
  (run k 2 (fun j => ⟨(-3-21*j),(81+42*(k:Int)),(3-81-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(3-81-42*(k:Int)+21*j),(-3-21*j),(81+42*(k:Int))⟩))) ++
  ((run k 2 (fun j => ⟨(81+42*(k:Int)),(-12-21*j),(12-81-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(12-81-42*(k:Int)+21*j),(81+42*(k:Int)),(-12-21*j)⟩)) ++
  (run k 2 (fun j => ⟨(-12-21*j),(12-81-42*(k:Int)+21*j),(81+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(81+42*(k:Int)),(12-81-42*(k:Int)+21*j),(-12-21*j)⟩)))) ++
  (((run k 2 (fun j => ⟨(-12-21*j),(81+42*(k:Int)),(12-81-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(12-81-42*(k:Int)+21*j),(-12-21*j),(81+42*(k:Int))⟩)) ++
  (run k 2 (fun j => ⟨(81+42*(k:Int)),(-15-21*j),(15-81-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(15-81-42*(k:Int)+21*j),(81+42*(k:Int)),(-15-21*j)⟩))) ++
  ((run k 2 (fun j => ⟨(-15-21*j),(15-81-42*(k:Int)+21*j),(81+42*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(81+42*(k:Int)),(15-81-42*(k:Int)+21*j),(-15-21*j)⟩)) ++
  (run k 2 (fun j => ⟨(-15-21*j),(81+42*(k:Int)),(15-81-42*(k:Int)+21*j)⟩) ++
  run k 2 (fun j => ⟨(15-81-42*(k:Int)+21*j),(-15-21*j),(81+42*(k:Int))⟩))))))
end Growth

namespace Growth
set_option maxHeartbeats 10000000 in
theorem eq0 (k : Nat) : row0 k = bal0 k := by
  delta row0 bal0
  simp only [List.append_assoc]
set_option maxHeartbeats 10000000 in
theorem eq1 (k : Nat) : row1 k = bal1 k := by
  delta row1 bal1
  simp only [List.append_assoc]
set_option maxHeartbeats 10000000 in
theorem eq2 (k : Nat) : row2 k = bal2 k := by
  delta row2 bal2
  simp only [List.append_assoc]
set_option maxHeartbeats 10000000 in
theorem eq3 (k : Nat) : row3 k = bal3 k := by
  delta row3 bal3
  simp only [List.append_assoc]
set_option maxHeartbeats 10000000 in
theorem eq4 (k : Nat) : row4 k = bal4 k := by
  delta row4 bal4
  simp only [List.append_assoc]
set_option maxHeartbeats 10000000 in
theorem eq5 (k : Nat) : row5 k = bal5 k := by
  delta row5 bal5
  simp only [List.append_assoc]
set_option maxHeartbeats 10000000 in
theorem eq6 (k : Nat) : row6 k = bal6 k := by
  delta row6 bal6
  simp only [List.append_assoc]
set_option maxHeartbeats 10000000 in
theorem eq7 (k : Nat) : row7 k = bal7 k := by
  delta row7 bal7
  simp only [List.append_assoc]
end Growth

/-! 在离原点足够远的区域，平移将每个数列的归属判定向前还原八代。 -/

namespace Growth
set_option maxHeartbeats 3000000 in
theorem shiftP0L (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (c : Nat) (ha : 0 ≤ a ∧ a ≤ 21 ∧ h-2*a-42*c ≤ 18 ∧ -42 ≤ h-2*a-42*c) (hh : 20 ≤ h ∧ h ≤ 81) :
    p ∈ run (k+1) c (fun j => ⟨(h+42*((k+1:Nat):Int)),(-a-21*j),(a-h-42*((k+1:Nat):Int)+21*j)⟩) ↔ sub p d ∈ run k c (fun j => ⟨(h+42*(k:Int)),(-a-21*j),(a-h-42*(k:Int)+21*j)⟩) := by
  rw [mem_run,mem_run]
  rcases hd with ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j-1, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j+1, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
set_option maxHeartbeats 3000000 in
theorem shiftP0R (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (c : Nat) (ha : 0 ≤ a ∧ a ≤ 21 ∧ h-2*a-42*c ≤ 18 ∧ -42 ≤ h-2*a-42*c) (hh : 20 ≤ h ∧ h ≤ 81) :
    p ∈ run (k+1) c (fun j => ⟨(h+42*((k+1:Nat):Int)),(a-h-42*((k+1:Nat):Int)+21*j),(-a-21*j)⟩) ↔ sub p d ∈ run k c (fun j => ⟨(h+42*(k:Int)),(a-h-42*(k:Int)+21*j),(-a-21*j)⟩) := by
  rw [mem_run,mem_run]
  rcases hd with ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j-1, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j+1, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
set_option maxHeartbeats 3000000 in
theorem shiftP1L (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (c : Nat) (ha : 0 ≤ a ∧ a ≤ 21 ∧ h-2*a-42*c ≤ 18 ∧ -42 ≤ h-2*a-42*c) (hh : 20 ≤ h ∧ h ≤ 81) :
    p ∈ run (k+1) c (fun j => ⟨(a-h-42*((k+1:Nat):Int)+21*j),(h+42*((k+1:Nat):Int)),(-a-21*j)⟩) ↔ sub p d ∈ run k c (fun j => ⟨(a-h-42*(k:Int)+21*j),(h+42*(k:Int)),(-a-21*j)⟩) := by
  rw [mem_run,mem_run]
  rcases hd with ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j-1, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j+1, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
set_option maxHeartbeats 3000000 in
theorem shiftP1R (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (c : Nat) (ha : 0 ≤ a ∧ a ≤ 21 ∧ h-2*a-42*c ≤ 18 ∧ -42 ≤ h-2*a-42*c) (hh : 20 ≤ h ∧ h ≤ 81) :
    p ∈ run (k+1) c (fun j => ⟨(-a-21*j),(h+42*((k+1:Nat):Int)),(a-h-42*((k+1:Nat):Int)+21*j)⟩) ↔ sub p d ∈ run k c (fun j => ⟨(-a-21*j),(h+42*(k:Int)),(a-h-42*(k:Int)+21*j)⟩) := by
  rw [mem_run,mem_run]
  rcases hd with ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j-1, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j+1, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
set_option maxHeartbeats 3000000 in
theorem shiftP2L (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (c : Nat) (ha : 0 ≤ a ∧ a ≤ 21 ∧ h-2*a-42*c ≤ 18 ∧ -42 ≤ h-2*a-42*c) (hh : 20 ≤ h ∧ h ≤ 81) :
    p ∈ run (k+1) c (fun j => ⟨(-a-21*j),(a-h-42*((k+1:Nat):Int)+21*j),(h+42*((k+1:Nat):Int))⟩) ↔ sub p d ∈ run k c (fun j => ⟨(-a-21*j),(a-h-42*(k:Int)+21*j),(h+42*(k:Int))⟩) := by
  rw [mem_run,mem_run]
  rcases hd with ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j-1, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j+1, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
set_option maxHeartbeats 3000000 in
theorem shiftP2R (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (c : Nat) (ha : 0 ≤ a ∧ a ≤ 21 ∧ h-2*a-42*c ≤ 18 ∧ -42 ≤ h-2*a-42*c) (hh : 20 ≤ h ∧ h ≤ 81) :
    p ∈ run (k+1) c (fun j => ⟨(a-h-42*((k+1:Nat):Int)+21*j),(-a-21*j),(h+42*((k+1:Nat):Int))⟩) ↔ sub p d ∈ run k c (fun j => ⟨(a-h-42*(k:Int)+21*j),(-a-21*j),(h+42*(k:Int))⟩) := by
  rw [mem_run,mem_run]
  rcases hd with ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j-1, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j+1, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
set_option maxHeartbeats 3000000 in
theorem shiftN0L (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (c : Nat) (ha : 0 ≤ a ∧ a ≤ 21 ∧ h-2*a-42*c ≤ 18 ∧ -42 ≤ h-2*a-42*c) (hh : 20 ≤ h ∧ h ≤ 81) :
    p ∈ run (k+1) c (fun j => ⟨-(h+42*((k+1:Nat):Int)),-(-a-21*j),-(a-h-42*((k+1:Nat):Int)+21*j)⟩) ↔ sub p d ∈ run k c (fun j => ⟨-(h+42*(k:Int)),-(-a-21*j),-(a-h-42*(k:Int)+21*j)⟩) := by
  rw [mem_run,mem_run]
  rcases hd with ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j-1, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j+1, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
set_option maxHeartbeats 3000000 in
theorem shiftN0R (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (c : Nat) (ha : 0 ≤ a ∧ a ≤ 21 ∧ h-2*a-42*c ≤ 18 ∧ -42 ≤ h-2*a-42*c) (hh : 20 ≤ h ∧ h ≤ 81) :
    p ∈ run (k+1) c (fun j => ⟨-(h+42*((k+1:Nat):Int)),-(a-h-42*((k+1:Nat):Int)+21*j),-(-a-21*j)⟩) ↔ sub p d ∈ run k c (fun j => ⟨-(h+42*(k:Int)),-(a-h-42*(k:Int)+21*j),-(-a-21*j)⟩) := by
  rw [mem_run,mem_run]
  rcases hd with ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j-1, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j+1, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
set_option maxHeartbeats 3000000 in
theorem shiftN1L (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (c : Nat) (ha : 0 ≤ a ∧ a ≤ 21 ∧ h-2*a-42*c ≤ 18 ∧ -42 ≤ h-2*a-42*c) (hh : 20 ≤ h ∧ h ≤ 81) :
    p ∈ run (k+1) c (fun j => ⟨-(a-h-42*((k+1:Nat):Int)+21*j),-(h+42*((k+1:Nat):Int)),-(-a-21*j)⟩) ↔ sub p d ∈ run k c (fun j => ⟨-(a-h-42*(k:Int)+21*j),-(h+42*(k:Int)),-(-a-21*j)⟩) := by
  rw [mem_run,mem_run]
  rcases hd with ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j-1, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j+1, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
set_option maxHeartbeats 3000000 in
theorem shiftN1R (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (c : Nat) (ha : 0 ≤ a ∧ a ≤ 21 ∧ h-2*a-42*c ≤ 18 ∧ -42 ≤ h-2*a-42*c) (hh : 20 ≤ h ∧ h ≤ 81) :
    p ∈ run (k+1) c (fun j => ⟨-(-a-21*j),-(h+42*((k+1:Nat):Int)),-(a-h-42*((k+1:Nat):Int)+21*j)⟩) ↔ sub p d ∈ run k c (fun j => ⟨-(-a-21*j),-(h+42*(k:Int)),-(a-h-42*(k:Int)+21*j)⟩) := by
  rw [mem_run,mem_run]
  rcases hd with ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j-1, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j+1, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
set_option maxHeartbeats 3000000 in
theorem shiftN2L (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (c : Nat) (ha : 0 ≤ a ∧ a ≤ 21 ∧ h-2*a-42*c ≤ 18 ∧ -42 ≤ h-2*a-42*c) (hh : 20 ≤ h ∧ h ≤ 81) :
    p ∈ run (k+1) c (fun j => ⟨-(-a-21*j),-(a-h-42*((k+1:Nat):Int)+21*j),-(h+42*((k+1:Nat):Int))⟩) ↔ sub p d ∈ run k c (fun j => ⟨-(-a-21*j),-(a-h-42*(k:Int)+21*j),-(h+42*(k:Int))⟩) := by
  rw [mem_run,mem_run]
  rcases hd with ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j-1, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j+1, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
set_option maxHeartbeats 3000000 in
theorem shiftN2R (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (c : Nat) (ha : 0 ≤ a ∧ a ≤ 21 ∧ h-2*a-42*c ≤ 18 ∧ -42 ≤ h-2*a-42*c) (hh : 20 ≤ h ∧ h ≤ 81) :
    p ∈ run (k+1) c (fun j => ⟨-(a-h-42*((k+1:Nat):Int)+21*j),-(-a-21*j),-(h+42*((k+1:Nat):Int))⟩) ↔ sub p d ∈ run k c (fun j => ⟨-(a-h-42*(k:Int)+21*j),-(-a-21*j),-(h+42*(k:Int))⟩) := by
  rw [mem_run,mem_run]
  rcases hd with ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
  · constructor
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j-1, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j+1, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
end Growth


namespace Growth

/-! 每条线段上的坐标随参数严格变化。用归属等价推出次数相等，
再对各段求和。即使还没有证明各段互不相交，这个等式也成立。 -/
theorem same_count {p q : P} {u v : List P} (h : p ∈ u ↔ q ∈ v)
    (hu : u.Nodup) (hv : v.Nodup) : u.count p = v.count q := by
  by_cases hp : p ∈ u
  · rw [List.count_eq_one_of_mem hu hp, List.count_eq_one_of_mem hv (h.mp hp)]
  · rw [List.count_eq_zero_of_not_mem hp, List.count_eq_zero_of_not_mem (mt h.mpr hp)]

theorem multshiftP0L (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (c : Nat) (ha : 0 ≤ a ∧ a ≤ 21 ∧ h-2*a-42*c ≤ 18 ∧ -42 ≤ h-2*a-42*c) (hh : 20 ≤ h ∧ h ≤ 81) :
    List.count p (run (k+1) c (fun j => ⟨(h+42*((k+1:Nat):Int)),(-a-21*j),(a-h-42*((k+1:Nat):Int)+21*j)⟩)) = List.count (sub p d) (run k c (fun j => ⟨(h+42*(k:Int)),(-a-21*j),(a-h-42*(k:Int)+21*j)⟩)) := by
  apply same_count (shiftP0L k p d hd h a c ha hh)
  all_goals
    rw [run,List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp _ List.nodup_range
    intro i l hil heq
    simp only [P.mk.injEq] at heq
    omega

theorem multshiftP0R (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (c : Nat) (ha : 0 ≤ a ∧ a ≤ 21 ∧ h-2*a-42*c ≤ 18 ∧ -42 ≤ h-2*a-42*c) (hh : 20 ≤ h ∧ h ≤ 81) :
    List.count p (run (k+1) c (fun j => ⟨(h+42*((k+1:Nat):Int)),(a-h-42*((k+1:Nat):Int)+21*j),(-a-21*j)⟩)) = List.count (sub p d) (run k c (fun j => ⟨(h+42*(k:Int)),(a-h-42*(k:Int)+21*j),(-a-21*j)⟩)) := by
  apply same_count (shiftP0R k p d hd h a c ha hh)
  all_goals
    rw [run,List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp _ List.nodup_range
    intro i l hil heq
    simp only [P.mk.injEq] at heq
    omega

theorem multshiftP1L (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (c : Nat) (ha : 0 ≤ a ∧ a ≤ 21 ∧ h-2*a-42*c ≤ 18 ∧ -42 ≤ h-2*a-42*c) (hh : 20 ≤ h ∧ h ≤ 81) :
    List.count p (run (k+1) c (fun j => ⟨(a-h-42*((k+1:Nat):Int)+21*j),(h+42*((k+1:Nat):Int)),(-a-21*j)⟩)) = List.count (sub p d) (run k c (fun j => ⟨(a-h-42*(k:Int)+21*j),(h+42*(k:Int)),(-a-21*j)⟩)) := by
  apply same_count (shiftP1L k p d hd h a c ha hh)
  all_goals
    rw [run,List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp _ List.nodup_range
    intro i l hil heq
    simp only [P.mk.injEq] at heq
    omega

theorem multshiftP1R (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (c : Nat) (ha : 0 ≤ a ∧ a ≤ 21 ∧ h-2*a-42*c ≤ 18 ∧ -42 ≤ h-2*a-42*c) (hh : 20 ≤ h ∧ h ≤ 81) :
    List.count p (run (k+1) c (fun j => ⟨(-a-21*j),(h+42*((k+1:Nat):Int)),(a-h-42*((k+1:Nat):Int)+21*j)⟩)) = List.count (sub p d) (run k c (fun j => ⟨(-a-21*j),(h+42*(k:Int)),(a-h-42*(k:Int)+21*j)⟩)) := by
  apply same_count (shiftP1R k p d hd h a c ha hh)
  all_goals
    rw [run,List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp _ List.nodup_range
    intro i l hil heq
    simp only [P.mk.injEq] at heq
    omega

theorem multshiftP2L (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (c : Nat) (ha : 0 ≤ a ∧ a ≤ 21 ∧ h-2*a-42*c ≤ 18 ∧ -42 ≤ h-2*a-42*c) (hh : 20 ≤ h ∧ h ≤ 81) :
    List.count p (run (k+1) c (fun j => ⟨(-a-21*j),(a-h-42*((k+1:Nat):Int)+21*j),(h+42*((k+1:Nat):Int))⟩)) = List.count (sub p d) (run k c (fun j => ⟨(-a-21*j),(a-h-42*(k:Int)+21*j),(h+42*(k:Int))⟩)) := by
  apply same_count (shiftP2L k p d hd h a c ha hh)
  all_goals
    rw [run,List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp _ List.nodup_range
    intro i l hil heq
    simp only [P.mk.injEq] at heq
    omega

theorem multshiftP2R (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (c : Nat) (ha : 0 ≤ a ∧ a ≤ 21 ∧ h-2*a-42*c ≤ 18 ∧ -42 ≤ h-2*a-42*c) (hh : 20 ≤ h ∧ h ≤ 81) :
    List.count p (run (k+1) c (fun j => ⟨(a-h-42*((k+1:Nat):Int)+21*j),(-a-21*j),(h+42*((k+1:Nat):Int))⟩)) = List.count (sub p d) (run k c (fun j => ⟨(a-h-42*(k:Int)+21*j),(-a-21*j),(h+42*(k:Int))⟩)) := by
  apply same_count (shiftP2R k p d hd h a c ha hh)
  all_goals
    rw [run,List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp _ List.nodup_range
    intro i l hil heq
    simp only [P.mk.injEq] at heq
    omega

theorem multshiftN0L (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (c : Nat) (ha : 0 ≤ a ∧ a ≤ 21 ∧ h-2*a-42*c ≤ 18 ∧ -42 ≤ h-2*a-42*c) (hh : 20 ≤ h ∧ h ≤ 81) :
    List.count p (run (k+1) c (fun j => ⟨-(h+42*((k+1:Nat):Int)),-(-a-21*j),-(a-h-42*((k+1:Nat):Int)+21*j)⟩)) = List.count (sub p d) (run k c (fun j => ⟨-(h+42*(k:Int)),-(-a-21*j),-(a-h-42*(k:Int)+21*j)⟩)) := by
  apply same_count (shiftN0L k p d hd h a c ha hh)
  all_goals
    rw [run,List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp _ List.nodup_range
    intro i l hil heq
    simp only [P.mk.injEq] at heq
    omega

theorem multshiftN0R (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (c : Nat) (ha : 0 ≤ a ∧ a ≤ 21 ∧ h-2*a-42*c ≤ 18 ∧ -42 ≤ h-2*a-42*c) (hh : 20 ≤ h ∧ h ≤ 81) :
    List.count p (run (k+1) c (fun j => ⟨-(h+42*((k+1:Nat):Int)),-(a-h-42*((k+1:Nat):Int)+21*j),-(-a-21*j)⟩)) = List.count (sub p d) (run k c (fun j => ⟨-(h+42*(k:Int)),-(a-h-42*(k:Int)+21*j),-(-a-21*j)⟩)) := by
  apply same_count (shiftN0R k p d hd h a c ha hh)
  all_goals
    rw [run,List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp _ List.nodup_range
    intro i l hil heq
    simp only [P.mk.injEq] at heq
    omega

theorem multshiftN1L (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (c : Nat) (ha : 0 ≤ a ∧ a ≤ 21 ∧ h-2*a-42*c ≤ 18 ∧ -42 ≤ h-2*a-42*c) (hh : 20 ≤ h ∧ h ≤ 81) :
    List.count p (run (k+1) c (fun j => ⟨-(a-h-42*((k+1:Nat):Int)+21*j),-(h+42*((k+1:Nat):Int)),-(-a-21*j)⟩)) = List.count (sub p d) (run k c (fun j => ⟨-(a-h-42*(k:Int)+21*j),-(h+42*(k:Int)),-(-a-21*j)⟩)) := by
  apply same_count (shiftN1L k p d hd h a c ha hh)
  all_goals
    rw [run,List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp _ List.nodup_range
    intro i l hil heq
    simp only [P.mk.injEq] at heq
    omega

theorem multshiftN1R (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (c : Nat) (ha : 0 ≤ a ∧ a ≤ 21 ∧ h-2*a-42*c ≤ 18 ∧ -42 ≤ h-2*a-42*c) (hh : 20 ≤ h ∧ h ≤ 81) :
    List.count p (run (k+1) c (fun j => ⟨-(-a-21*j),-(h+42*((k+1:Nat):Int)),-(a-h-42*((k+1:Nat):Int)+21*j)⟩)) = List.count (sub p d) (run k c (fun j => ⟨-(-a-21*j),-(h+42*(k:Int)),-(a-h-42*(k:Int)+21*j)⟩)) := by
  apply same_count (shiftN1R k p d hd h a c ha hh)
  all_goals
    rw [run,List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp _ List.nodup_range
    intro i l hil heq
    simp only [P.mk.injEq] at heq
    omega

theorem multshiftN2L (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (c : Nat) (ha : 0 ≤ a ∧ a ≤ 21 ∧ h-2*a-42*c ≤ 18 ∧ -42 ≤ h-2*a-42*c) (hh : 20 ≤ h ∧ h ≤ 81) :
    List.count p (run (k+1) c (fun j => ⟨-(-a-21*j),-(a-h-42*((k+1:Nat):Int)+21*j),-(h+42*((k+1:Nat):Int))⟩)) = List.count (sub p d) (run k c (fun j => ⟨-(-a-21*j),-(a-h-42*(k:Int)+21*j),-(h+42*(k:Int))⟩)) := by
  apply same_count (shiftN2L k p d hd h a c ha hh)
  all_goals
    rw [run,List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp _ List.nodup_range
    intro i l hil heq
    simp only [P.mk.injEq] at heq
    omega

theorem multshiftN2R (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (c : Nat) (ha : 0 ≤ a ∧ a ≤ 21 ∧ h-2*a-42*c ≤ 18 ∧ -42 ≤ h-2*a-42*c) (hh : 20 ≤ h ∧ h ≤ 81) :
    List.count p (run (k+1) c (fun j => ⟨-(a-h-42*((k+1:Nat):Int)+21*j),-(-a-21*j),-(h+42*((k+1:Nat):Int))⟩)) = List.count (sub p d) (run k c (fun j => ⟨-(a-h-42*(k:Int)+21*j),-(-a-21*j),-(h+42*(k:Int))⟩)) := by
  apply same_count (shiftN2R k p d hd h a c ha hh)
  all_goals
    rw [run,List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp _ List.nodup_range
    intro i l hil heq
    simp only [P.mk.injEq] at heq
    omega

end Growth

namespace Growth
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 8192 in
theorem count_trans0 (k : Nat) (p d : P) (hd : Far p d) :
    List.count p (bal0 (k+1)) = List.count (sub p d) (bal0 k) := by
  simp only [bal0,List.count_append,
    multshiftN0L k p d hd 42 9 1 (by decide) (by decide),
    multshiftN1L k p d hd 42 9 1 (by decide) (by decide),
    multshiftN2L k p d hd 42 9 1 (by decide) (by decide),
    multshiftN0R k p d hd 42 9 1 (by decide) (by decide),
    multshiftN1R k p d hd 42 9 1 (by decide) (by decide),
    multshiftN2R k p d hd 42 9 1 (by decide) (by decide),
    multshiftN0L k p d hd 42 21 1 (by decide) (by decide),
    multshiftN1L k p d hd 42 21 1 (by decide) (by decide),
    multshiftN2L k p d hd 42 21 1 (by decide) (by decide),
    multshiftN0R k p d hd 42 21 0 (by decide) (by decide),
    multshiftN1R k p d hd 42 21 0 (by decide) (by decide),
    multshiftN2R k p d hd 42 21 0 (by decide) (by decide),
    multshiftN0L k p d hd 33 9 1 (by decide) (by decide),
    multshiftN1L k p d hd 33 9 1 (by decide) (by decide),
    multshiftN2L k p d hd 33 9 1 (by decide) (by decide),
    multshiftN0R k p d hd 33 9 1 (by decide) (by decide),
    multshiftN1R k p d hd 33 9 1 (by decide) (by decide),
    multshiftN2R k p d hd 33 9 1 (by decide) (by decide),
    multshiftN0L k p d hd 33 12 1 (by decide) (by decide),
    multshiftN1L k p d hd 33 12 1 (by decide) (by decide),
    multshiftN2L k p d hd 33 12 1 (by decide) (by decide),
    multshiftN0R k p d hd 33 12 1 (by decide) (by decide),
    multshiftN1R k p d hd 33 12 1 (by decide) (by decide),
    multshiftN2R k p d hd 33 12 1 (by decide) (by decide),
    multshiftN0L k p d hd 33 21 0 (by decide) (by decide),
    multshiftN1L k p d hd 33 21 0 (by decide) (by decide),
    multshiftN2L k p d hd 33 21 0 (by decide) (by decide),
    multshiftN0R k p d hd 33 21 0 (by decide) (by decide),
    multshiftN1R k p d hd 33 21 0 (by decide) (by decide),
    multshiftN2R k p d hd 33 21 0 (by decide) (by decide),
    multshiftP0L k p d hd 33 0 1 (by decide) (by decide),
    multshiftP1L k p d hd 33 0 1 (by decide) (by decide),
    multshiftP2L k p d hd 33 0 1 (by decide) (by decide),
    multshiftP0R k p d hd 33 0 1 (by decide) (by decide),
    multshiftP1R k p d hd 33 0 1 (by decide) (by decide),
    multshiftP2R k p d hd 33 0 1 (by decide) (by decide),
    multshiftP0L k p d hd 33 9 1 (by decide) (by decide),
    multshiftP1L k p d hd 33 9 1 (by decide) (by decide),
    multshiftP2L k p d hd 33 9 1 (by decide) (by decide),
    multshiftP0R k p d hd 33 9 1 (by decide) (by decide),
    multshiftP1R k p d hd 33 9 1 (by decide) (by decide),
    multshiftP2R k p d hd 33 9 1 (by decide) (by decide),
    multshiftP0L k p d hd 33 12 1 (by decide) (by decide),
    multshiftP1L k p d hd 33 12 1 (by decide) (by decide),
    multshiftP2L k p d hd 33 12 1 (by decide) (by decide),
    multshiftP0R k p d hd 33 12 1 (by decide) (by decide),
    multshiftP1R k p d hd 33 12 1 (by decide) (by decide),
    multshiftP2R k p d hd 33 12 1 (by decide) (by decide),
    multshiftP0L k p d hd 42 0 2 (by decide) (by decide),
    multshiftP1L k p d hd 42 0 2 (by decide) (by decide),
    multshiftP2L k p d hd 42 0 2 (by decide) (by decide),
    multshiftP0R k p d hd 42 0 1 (by decide) (by decide),
    multshiftP1R k p d hd 42 0 1 (by decide) (by decide),
    multshiftP2R k p d hd 42 0 1 (by decide) (by decide),
    multshiftP0L k p d hd 42 9 1 (by decide) (by decide),
    multshiftP1L k p d hd 42 9 1 (by decide) (by decide),
    multshiftP2L k p d hd 42 9 1 (by decide) (by decide),
    multshiftP0R k p d hd 42 9 1 (by decide) (by decide),
    multshiftP1R k p d hd 42 9 1 (by decide) (by decide),
    multshiftP2R k p d hd 42 9 1 (by decide) (by decide)]
theorem trans0 (k : Nat) (p d : P) (hd : Far p d) :
    p ∈ bal0 (k+1) ↔ sub p d ∈ bal0 k := by
  rw [← List.count_pos_iff, ← List.count_pos_iff, count_trans0 k p d hd]

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 8192 in
theorem bounds0 (k : Nat) (p : P) (hp : p ∈ bal0 k) :
    plane p ∧ (3 ≤ k → large p) ∧ (k = 0 → small p) := by
  simp only [bal0,List.mem_append,mem_run,or_assoc] at hp
  rcases hp with ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ <;> simp only [plane,large,small] <;> omega
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 8192 in
theorem length0 (k : Nat) : (bal0 k).length = 60*k+54 := by
  simp only [bal0,List.length_append,run,List.length_map,List.length_range]; omega
end Growth

namespace Growth
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 8192 in
theorem count_trans1 (k : Nat) (p d : P) (hd : Far p d) :
    List.count p (bal1 (k+1)) = List.count (sub p d) (bal1 k) := by
  simp only [bal1,List.count_append,
    multshiftN0L k p d hd 46 5 1 (by decide) (by decide),
    multshiftN1L k p d hd 46 5 1 (by decide) (by decide),
    multshiftN2L k p d hd 46 5 1 (by decide) (by decide),
    multshiftN0R k p d hd 46 5 1 (by decide) (by decide),
    multshiftN1R k p d hd 46 5 1 (by decide) (by decide),
    multshiftN2R k p d hd 46 5 1 (by decide) (by decide),
    multshiftN0L k p d hd 46 8 1 (by decide) (by decide),
    multshiftN1L k p d hd 46 8 1 (by decide) (by decide),
    multshiftN2L k p d hd 46 8 1 (by decide) (by decide),
    multshiftN0R k p d hd 46 8 1 (by decide) (by decide),
    multshiftN1R k p d hd 46 8 1 (by decide) (by decide),
    multshiftN2R k p d hd 46 8 1 (by decide) (by decide),
    multshiftN0L k p d hd 46 17 1 (by decide) (by decide),
    multshiftN1L k p d hd 46 17 1 (by decide) (by decide),
    multshiftN2L k p d hd 46 17 1 (by decide) (by decide),
    multshiftN0R k p d hd 46 17 1 (by decide) (by decide),
    multshiftN1R k p d hd 46 17 1 (by decide) (by decide),
    multshiftN2R k p d hd 46 17 1 (by decide) (by decide),
    multshiftP0L k p d hd 50 4 2 (by decide) (by decide),
    multshiftP1L k p d hd 50 4 2 (by decide) (by decide),
    multshiftP2L k p d hd 50 4 2 (by decide) (by decide),
    multshiftP0R k p d hd 50 4 1 (by decide) (by decide),
    multshiftP1R k p d hd 50 4 1 (by decide) (by decide),
    multshiftP2R k p d hd 50 4 1 (by decide) (by decide),
    multshiftP0L k p d hd 50 13 1 (by decide) (by decide),
    multshiftP1L k p d hd 50 13 1 (by decide) (by decide),
    multshiftP2L k p d hd 50 13 1 (by decide) (by decide),
    multshiftP0R k p d hd 50 13 1 (by decide) (by decide),
    multshiftP1R k p d hd 50 13 1 (by decide) (by decide),
    multshiftP2R k p d hd 50 13 1 (by decide) (by decide)]
theorem trans1 (k : Nat) (p d : P) (hd : Far p d) :
    p ∈ bal1 (k+1) ↔ sub p d ∈ bal1 k := by
  rw [← List.count_pos_iff, ← List.count_pos_iff, count_trans1 k p d hd]

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 8192 in
theorem bounds1 (k : Nat) (p : P) (hp : p ∈ bal1 k) :
    plane p ∧ (3 ≤ k → large p) ∧ (k = 0 → small p) := by
  simp only [bal1,List.mem_append,mem_run,or_assoc] at hp
  rcases hp with ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ <;> simp only [plane,large,small] <;> omega
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 8192 in
theorem length1 (k : Nat) : (bal1 k).length = 30*k+33 := by
  simp only [bal1,List.length_append,run,List.length_map,List.length_range]; omega
end Growth

namespace Growth
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 8192 in
theorem count_trans2 (k : Nat) (p d : P) (hd : Far p d) :
    List.count p (bal2 (k+1)) = List.count (sub p d) (bal2 k) := by
  simp only [bal2,List.count_append,
    multshiftN0L k p d hd 49 2 2 (by decide) (by decide),
    multshiftN1L k p d hd 49 2 2 (by decide) (by decide),
    multshiftN2L k p d hd 49 2 2 (by decide) (by decide),
    multshiftN0R k p d hd 49 2 2 (by decide) (by decide),
    multshiftN1R k p d hd 49 2 2 (by decide) (by decide),
    multshiftN2R k p d hd 49 2 2 (by decide) (by decide),
    multshiftN0L k p d hd 49 14 1 (by decide) (by decide),
    multshiftN1L k p d hd 49 14 1 (by decide) (by decide),
    multshiftN2L k p d hd 49 14 1 (by decide) (by decide),
    multshiftN0R k p d hd 49 14 1 (by decide) (by decide),
    multshiftN1R k p d hd 49 14 1 (by decide) (by decide),
    multshiftN2R k p d hd 49 14 1 (by decide) (by decide),
    multshiftN0L k p d hd 40 2 1 (by decide) (by decide),
    multshiftN1L k p d hd 40 2 1 (by decide) (by decide),
    multshiftN2L k p d hd 40 2 1 (by decide) (by decide),
    multshiftN0R k p d hd 40 2 1 (by decide) (by decide),
    multshiftN1R k p d hd 40 2 1 (by decide) (by decide),
    multshiftN2R k p d hd 40 2 1 (by decide) (by decide),
    multshiftN0L k p d hd 40 5 1 (by decide) (by decide),
    multshiftN1L k p d hd 40 5 1 (by decide) (by decide),
    multshiftN2L k p d hd 40 5 1 (by decide) (by decide),
    multshiftN0R k p d hd 40 5 1 (by decide) (by decide),
    multshiftN1R k p d hd 40 5 1 (by decide) (by decide),
    multshiftN2R k p d hd 40 5 1 (by decide) (by decide),
    multshiftN0L k p d hd 40 14 1 (by decide) (by decide),
    multshiftN1L k p d hd 40 14 1 (by decide) (by decide),
    multshiftN2L k p d hd 40 14 1 (by decide) (by decide),
    multshiftN0R k p d hd 40 14 1 (by decide) (by decide),
    multshiftN1R k p d hd 40 14 1 (by decide) (by decide),
    multshiftN2R k p d hd 40 14 1 (by decide) (by decide),
    multshiftP0L k p d hd 47 7 1 (by decide) (by decide),
    multshiftP1L k p d hd 47 7 1 (by decide) (by decide),
    multshiftP2L k p d hd 47 7 1 (by decide) (by decide),
    multshiftP0R k p d hd 47 7 1 (by decide) (by decide),
    multshiftP1R k p d hd 47 7 1 (by decide) (by decide),
    multshiftP2R k p d hd 47 7 1 (by decide) (by decide),
    multshiftP0L k p d hd 47 16 1 (by decide) (by decide),
    multshiftP1L k p d hd 47 16 1 (by decide) (by decide),
    multshiftP2L k p d hd 47 16 1 (by decide) (by decide),
    multshiftP0R k p d hd 47 16 1 (by decide) (by decide),
    multshiftP1R k p d hd 47 16 1 (by decide) (by decide),
    multshiftP2R k p d hd 47 16 1 (by decide) (by decide),
    multshiftP0L k p d hd 47 19 1 (by decide) (by decide),
    multshiftP1L k p d hd 47 19 1 (by decide) (by decide),
    multshiftP2L k p d hd 47 19 1 (by decide) (by decide),
    multshiftP0R k p d hd 47 19 1 (by decide) (by decide),
    multshiftP1R k p d hd 47 19 1 (by decide) (by decide),
    multshiftP2R k p d hd 47 19 1 (by decide) (by decide),
    multshiftP0L k p d hd 56 7 2 (by decide) (by decide),
    multshiftP1L k p d hd 56 7 2 (by decide) (by decide),
    multshiftP2L k p d hd 56 7 2 (by decide) (by decide),
    multshiftP0R k p d hd 56 7 1 (by decide) (by decide),
    multshiftP1R k p d hd 56 7 1 (by decide) (by decide),
    multshiftP2R k p d hd 56 7 1 (by decide) (by decide),
    multshiftP0L k p d hd 56 16 1 (by decide) (by decide),
    multshiftP1L k p d hd 56 16 1 (by decide) (by decide),
    multshiftP2L k p d hd 56 16 1 (by decide) (by decide),
    multshiftP0R k p d hd 56 16 1 (by decide) (by decide),
    multshiftP1R k p d hd 56 16 1 (by decide) (by decide),
    multshiftP2R k p d hd 56 16 1 (by decide) (by decide)]
theorem trans2 (k : Nat) (p d : P) (hd : Far p d) :
    p ∈ bal2 (k+1) ↔ sub p d ∈ bal2 k := by
  rw [← List.count_pos_iff, ← List.count_pos_iff, count_trans2 k p d hd]

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 8192 in
theorem bounds2 (k : Nat) (p : P) (hp : p ∈ bal2 k) :
    plane p ∧ (3 ≤ k → large p) ∧ (k = 0 → small p) := by
  simp only [bal2,List.mem_append,mem_run,or_assoc] at hp
  rcases hp with ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ <;> simp only [plane,large,small] <;> omega
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 8192 in
theorem length2 (k : Nat) : (bal2 k).length = 60*k+69 := by
  simp only [bal2,List.length_append,run,List.length_map,List.length_range]; omega
end Growth

namespace Growth
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 8192 in
theorem count_trans3 (k : Nat) (p d : P) (hd : Far p d) :
    List.count p (bal3 (k+1)) = List.count (sub p d) (bal3 k) := by
  simp only [bal3,List.count_append,
    multshiftN0L k p d hd 57 6 2 (by decide) (by decide),
    multshiftN1L k p d hd 57 6 2 (by decide) (by decide),
    multshiftN2L k p d hd 57 6 2 (by decide) (by decide),
    multshiftN0R k p d hd 57 6 2 (by decide) (by decide),
    multshiftN1R k p d hd 57 6 2 (by decide) (by decide),
    multshiftN2R k p d hd 57 6 2 (by decide) (by decide),
    multshiftN0L k p d hd 57 18 1 (by decide) (by decide),
    multshiftN1L k p d hd 57 18 1 (by decide) (by decide),
    multshiftN2L k p d hd 57 18 1 (by decide) (by decide),
    multshiftN0R k p d hd 57 18 1 (by decide) (by decide),
    multshiftN1R k p d hd 57 18 1 (by decide) (by decide),
    multshiftN2R k p d hd 57 18 1 (by decide) (by decide),
    multshiftP0L k p d hd 60 3 2 (by decide) (by decide),
    multshiftP1L k p d hd 60 3 2 (by decide) (by decide),
    multshiftP2L k p d hd 60 3 2 (by decide) (by decide),
    multshiftP0R k p d hd 60 3 2 (by decide) (by decide),
    multshiftP1R k p d hd 60 3 2 (by decide) (by decide),
    multshiftP2R k p d hd 60 3 2 (by decide) (by decide),
    multshiftP0L k p d hd 60 12 1 (by decide) (by decide),
    multshiftP1L k p d hd 60 12 1 (by decide) (by decide),
    multshiftP2L k p d hd 60 12 1 (by decide) (by decide),
    multshiftP0R k p d hd 60 12 1 (by decide) (by decide),
    multshiftP1R k p d hd 60 12 1 (by decide) (by decide),
    multshiftP2R k p d hd 60 12 1 (by decide) (by decide),
    multshiftP0L k p d hd 60 15 1 (by decide) (by decide),
    multshiftP1L k p d hd 60 15 1 (by decide) (by decide),
    multshiftP2L k p d hd 60 15 1 (by decide) (by decide),
    multshiftP0R k p d hd 60 15 1 (by decide) (by decide),
    multshiftP1R k p d hd 60 15 1 (by decide) (by decide),
    multshiftP2R k p d hd 60 15 1 (by decide) (by decide)]
theorem trans3 (k : Nat) (p d : P) (hd : Far p d) :
    p ∈ bal3 (k+1) ↔ sub p d ∈ bal3 k := by
  rw [← List.count_pos_iff, ← List.count_pos_iff, count_trans3 k p d hd]

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 8192 in
theorem bounds3 (k : Nat) (p : P) (hp : p ∈ bal3 k) :
    plane p ∧ (3 ≤ k → large p) ∧ (k = 0 → small p) := by
  simp only [bal3,List.mem_append,mem_run,or_assoc] at hp
  rcases hp with ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ <;> simp only [plane,large,small] <;> omega
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 8192 in
theorem length3 (k : Nat) : (bal3 k).length = 30*k+42 := by
  simp only [bal3,List.length_append,run,List.length_map,List.length_range]; omega
end Growth

namespace Growth
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 8192 in
theorem count_trans4 (k : Nat) (p d : P) (hd : Far p d) :
    List.count p (bal4 (k+1)) = List.count (sub p d) (bal4 k) := by
  simp only [bal4,List.count_append,
    multshiftN0L k p d hd 63 9 2 (by decide) (by decide),
    multshiftN1L k p d hd 63 9 2 (by decide) (by decide),
    multshiftN2L k p d hd 63 9 2 (by decide) (by decide),
    multshiftN0R k p d hd 63 9 2 (by decide) (by decide),
    multshiftN1R k p d hd 63 9 2 (by decide) (by decide),
    multshiftN2R k p d hd 63 9 2 (by decide) (by decide),
    multshiftN0L k p d hd 63 21 1 (by decide) (by decide),
    multshiftN1L k p d hd 63 21 1 (by decide) (by decide),
    multshiftN2L k p d hd 63 21 1 (by decide) (by decide),
    multshiftN0R k p d hd 63 21 1 (by decide) (by decide),
    multshiftN1R k p d hd 63 21 1 (by decide) (by decide),
    multshiftN2R k p d hd 63 21 1 (by decide) (by decide),
    multshiftN0L k p d hd 54 9 1 (by decide) (by decide),
    multshiftN1L k p d hd 54 9 1 (by decide) (by decide),
    multshiftN2L k p d hd 54 9 1 (by decide) (by decide),
    multshiftN0R k p d hd 54 9 1 (by decide) (by decide),
    multshiftN1R k p d hd 54 9 1 (by decide) (by decide),
    multshiftN2R k p d hd 54 9 1 (by decide) (by decide),
    multshiftN0L k p d hd 54 12 1 (by decide) (by decide),
    multshiftN1L k p d hd 54 12 1 (by decide) (by decide),
    multshiftN2L k p d hd 54 12 1 (by decide) (by decide),
    multshiftN0R k p d hd 54 12 1 (by decide) (by decide),
    multshiftN1R k p d hd 54 12 1 (by decide) (by decide),
    multshiftN2R k p d hd 54 12 1 (by decide) (by decide),
    multshiftN0L k p d hd 54 21 1 (by decide) (by decide),
    multshiftN1L k p d hd 54 21 1 (by decide) (by decide),
    multshiftN2L k p d hd 54 21 1 (by decide) (by decide),
    multshiftN0R k p d hd 54 21 1 (by decide) (by decide),
    multshiftN1R k p d hd 54 21 1 (by decide) (by decide),
    multshiftN2R k p d hd 54 21 1 (by decide) (by decide),
    multshiftP0L k p d hd 54 0 2 (by decide) (by decide),
    multshiftP1L k p d hd 54 0 2 (by decide) (by decide),
    multshiftP2L k p d hd 54 0 2 (by decide) (by decide),
    multshiftP0R k p d hd 54 0 2 (by decide) (by decide),
    multshiftP1R k p d hd 54 0 2 (by decide) (by decide),
    multshiftP2R k p d hd 54 0 2 (by decide) (by decide),
    multshiftP0L k p d hd 54 9 1 (by decide) (by decide),
    multshiftP1L k p d hd 54 9 1 (by decide) (by decide),
    multshiftP2L k p d hd 54 9 1 (by decide) (by decide),
    multshiftP0R k p d hd 54 9 1 (by decide) (by decide),
    multshiftP1R k p d hd 54 9 1 (by decide) (by decide),
    multshiftP2R k p d hd 54 9 1 (by decide) (by decide),
    multshiftP0L k p d hd 54 12 1 (by decide) (by decide),
    multshiftP1L k p d hd 54 12 1 (by decide) (by decide),
    multshiftP2L k p d hd 54 12 1 (by decide) (by decide),
    multshiftP0R k p d hd 54 12 1 (by decide) (by decide),
    multshiftP1R k p d hd 54 12 1 (by decide) (by decide),
    multshiftP2R k p d hd 54 12 1 (by decide) (by decide),
    multshiftP0L k p d hd 63 0 2 (by decide) (by decide),
    multshiftP1L k p d hd 63 0 2 (by decide) (by decide),
    multshiftP2L k p d hd 63 0 2 (by decide) (by decide),
    multshiftP0R k p d hd 63 0 2 (by decide) (by decide),
    multshiftP1R k p d hd 63 0 2 (by decide) (by decide),
    multshiftP2R k p d hd 63 0 2 (by decide) (by decide),
    multshiftP0L k p d hd 63 9 2 (by decide) (by decide),
    multshiftP1L k p d hd 63 9 2 (by decide) (by decide),
    multshiftP2L k p d hd 63 9 2 (by decide) (by decide),
    multshiftP0R k p d hd 63 9 2 (by decide) (by decide),
    multshiftP1R k p d hd 63 9 2 (by decide) (by decide),
    multshiftP2R k p d hd 63 9 2 (by decide) (by decide)]
theorem trans4 (k : Nat) (p d : P) (hd : Far p d) :
    p ∈ bal4 (k+1) ↔ sub p d ∈ bal4 k := by
  rw [← List.count_pos_iff, ← List.count_pos_iff, count_trans4 k p d hd]

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 8192 in
theorem bounds4 (k : Nat) (p : P) (hp : p ∈ bal4 k) :
    plane p ∧ (3 ≤ k → large p) ∧ (k = 0 → small p) := by
  simp only [bal4,List.mem_append,mem_run,or_assoc] at hp
  rcases hp with ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ <;> simp only [plane,large,small] <;> omega
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 8192 in
theorem length4 (k : Nat) : (bal4 k).length = 60*k+84 := by
  simp only [bal4,List.length_append,run,List.length_map,List.length_range]; omega
end Growth

namespace Growth
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 8192 in
theorem count_trans5 (k : Nat) (p d : P) (hd : Far p d) :
    List.count p (bal5 (k+1)) = List.count (sub p d) (bal5 k) := by
  simp only [bal5,List.count_append,
    multshiftN0L k p d hd 67 5 2 (by decide) (by decide),
    multshiftN1L k p d hd 67 5 2 (by decide) (by decide),
    multshiftN2L k p d hd 67 5 2 (by decide) (by decide),
    multshiftN0R k p d hd 67 5 2 (by decide) (by decide),
    multshiftN1R k p d hd 67 5 2 (by decide) (by decide),
    multshiftN2R k p d hd 67 5 2 (by decide) (by decide),
    multshiftN0L k p d hd 67 8 2 (by decide) (by decide),
    multshiftN1L k p d hd 67 8 2 (by decide) (by decide),
    multshiftN2L k p d hd 67 8 2 (by decide) (by decide),
    multshiftN0R k p d hd 67 8 2 (by decide) (by decide),
    multshiftN1R k p d hd 67 8 2 (by decide) (by decide),
    multshiftN2R k p d hd 67 8 2 (by decide) (by decide),
    multshiftN0L k p d hd 67 17 1 (by decide) (by decide),
    multshiftN1L k p d hd 67 17 1 (by decide) (by decide),
    multshiftN2L k p d hd 67 17 1 (by decide) (by decide),
    multshiftN0R k p d hd 67 17 1 (by decide) (by decide),
    multshiftN1R k p d hd 67 17 1 (by decide) (by decide),
    multshiftN2R k p d hd 67 17 1 (by decide) (by decide),
    multshiftP0L k p d hd 71 4 2 (by decide) (by decide),
    multshiftP1L k p d hd 71 4 2 (by decide) (by decide),
    multshiftP2L k p d hd 71 4 2 (by decide) (by decide),
    multshiftP0R k p d hd 71 4 2 (by decide) (by decide),
    multshiftP1R k p d hd 71 4 2 (by decide) (by decide),
    multshiftP2R k p d hd 71 4 2 (by decide) (by decide),
    multshiftP0L k p d hd 71 13 2 (by decide) (by decide),
    multshiftP1L k p d hd 71 13 2 (by decide) (by decide),
    multshiftP2L k p d hd 71 13 2 (by decide) (by decide),
    multshiftP0R k p d hd 71 13 2 (by decide) (by decide),
    multshiftP1R k p d hd 71 13 2 (by decide) (by decide),
    multshiftP2R k p d hd 71 13 2 (by decide) (by decide)]
theorem trans5 (k : Nat) (p d : P) (hd : Far p d) :
    p ∈ bal5 (k+1) ↔ sub p d ∈ bal5 k := by
  rw [← List.count_pos_iff, ← List.count_pos_iff, count_trans5 k p d hd]

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 8192 in
theorem bounds5 (k : Nat) (p : P) (hp : p ∈ bal5 k) :
    plane p ∧ (3 ≤ k → large p) ∧ (k = 0 → small p) := by
  simp only [bal5,List.mem_append,mem_run,or_assoc] at hp
  rcases hp with ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ <;> simp only [plane,large,small] <;> omega
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 8192 in
theorem length5 (k : Nat) : (bal5 k).length = 30*k+54 := by
  simp only [bal5,List.length_append,run,List.length_map,List.length_range]; omega
end Growth

namespace Growth
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 8192 in
theorem count_trans6 (k : Nat) (p d : P) (hd : Far p d) :
    List.count p (bal6 (k+1)) = List.count (sub p d) (bal6 k) := by
  simp only [bal6,List.count_append,
    multshiftN0L k p d hd 70 2 2 (by decide) (by decide),
    multshiftN1L k p d hd 70 2 2 (by decide) (by decide),
    multshiftN2L k p d hd 70 2 2 (by decide) (by decide),
    multshiftN0R k p d hd 70 2 2 (by decide) (by decide),
    multshiftN1R k p d hd 70 2 2 (by decide) (by decide),
    multshiftN2R k p d hd 70 2 2 (by decide) (by decide),
    multshiftN0L k p d hd 70 14 2 (by decide) (by decide),
    multshiftN1L k p d hd 70 14 2 (by decide) (by decide),
    multshiftN2L k p d hd 70 14 2 (by decide) (by decide),
    multshiftN0R k p d hd 70 14 1 (by decide) (by decide),
    multshiftN1R k p d hd 70 14 1 (by decide) (by decide),
    multshiftN2R k p d hd 70 14 1 (by decide) (by decide),
    multshiftN0L k p d hd 61 2 2 (by decide) (by decide),
    multshiftN1L k p d hd 61 2 2 (by decide) (by decide),
    multshiftN2L k p d hd 61 2 2 (by decide) (by decide),
    multshiftN0R k p d hd 61 2 2 (by decide) (by decide),
    multshiftN1R k p d hd 61 2 2 (by decide) (by decide),
    multshiftN2R k p d hd 61 2 2 (by decide) (by decide),
    multshiftN0L k p d hd 61 5 2 (by decide) (by decide),
    multshiftN1L k p d hd 61 5 2 (by decide) (by decide),
    multshiftN2L k p d hd 61 5 2 (by decide) (by decide),
    multshiftN0R k p d hd 61 5 2 (by decide) (by decide),
    multshiftN1R k p d hd 61 5 2 (by decide) (by decide),
    multshiftN2R k p d hd 61 5 2 (by decide) (by decide),
    multshiftN0L k p d hd 61 14 1 (by decide) (by decide),
    multshiftN1L k p d hd 61 14 1 (by decide) (by decide),
    multshiftN2L k p d hd 61 14 1 (by decide) (by decide),
    multshiftN0R k p d hd 61 14 1 (by decide) (by decide),
    multshiftN1R k p d hd 61 14 1 (by decide) (by decide),
    multshiftN2R k p d hd 61 14 1 (by decide) (by decide),
    multshiftP0L k p d hd 68 7 2 (by decide) (by decide),
    multshiftP1L k p d hd 68 7 2 (by decide) (by decide),
    multshiftP2L k p d hd 68 7 2 (by decide) (by decide),
    multshiftP0R k p d hd 68 7 2 (by decide) (by decide),
    multshiftP1R k p d hd 68 7 2 (by decide) (by decide),
    multshiftP2R k p d hd 68 7 2 (by decide) (by decide),
    multshiftP0L k p d hd 68 16 1 (by decide) (by decide),
    multshiftP1L k p d hd 68 16 1 (by decide) (by decide),
    multshiftP2L k p d hd 68 16 1 (by decide) (by decide),
    multshiftP0R k p d hd 68 16 1 (by decide) (by decide),
    multshiftP1R k p d hd 68 16 1 (by decide) (by decide),
    multshiftP2R k p d hd 68 16 1 (by decide) (by decide),
    multshiftP0L k p d hd 68 19 1 (by decide) (by decide),
    multshiftP1L k p d hd 68 19 1 (by decide) (by decide),
    multshiftP2L k p d hd 68 19 1 (by decide) (by decide),
    multshiftP0R k p d hd 68 19 1 (by decide) (by decide),
    multshiftP1R k p d hd 68 19 1 (by decide) (by decide),
    multshiftP2R k p d hd 68 19 1 (by decide) (by decide),
    multshiftP0L k p d hd 77 7 2 (by decide) (by decide),
    multshiftP1L k p d hd 77 7 2 (by decide) (by decide),
    multshiftP2L k p d hd 77 7 2 (by decide) (by decide),
    multshiftP0R k p d hd 77 7 2 (by decide) (by decide),
    multshiftP1R k p d hd 77 7 2 (by decide) (by decide),
    multshiftP2R k p d hd 77 7 2 (by decide) (by decide),
    multshiftP0L k p d hd 77 16 2 (by decide) (by decide),
    multshiftP1L k p d hd 77 16 2 (by decide) (by decide),
    multshiftP2L k p d hd 77 16 2 (by decide) (by decide),
    multshiftP0R k p d hd 77 16 2 (by decide) (by decide),
    multshiftP1R k p d hd 77 16 2 (by decide) (by decide),
    multshiftP2R k p d hd 77 16 2 (by decide) (by decide)]
theorem trans6 (k : Nat) (p d : P) (hd : Far p d) :
    p ∈ bal6 (k+1) ↔ sub p d ∈ bal6 k := by
  rw [← List.count_pos_iff, ← List.count_pos_iff, count_trans6 k p d hd]

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 8192 in
theorem bounds6 (k : Nat) (p : P) (hp : p ∈ bal6 k) :
    plane p ∧ (3 ≤ k → large p) ∧ (k = 0 → small p) := by
  simp only [bal6,List.mem_append,mem_run,or_assoc] at hp
  rcases hp with ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ <;> simp only [plane,large,small] <;> omega
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 8192 in
theorem length6 (k : Nat) : (bal6 k).length = 60*k+99 := by
  simp only [bal6,List.length_append,run,List.length_map,List.length_range]; omega
end Growth

namespace Growth
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 8192 in
theorem count_trans7 (k : Nat) (p d : P) (hd : Far p d) :
    List.count p (bal7 (k+1)) = List.count (sub p d) (bal7 k) := by
  simp only [bal7,List.count_append,
    multshiftN0L k p d hd 78 6 2 (by decide) (by decide),
    multshiftN1L k p d hd 78 6 2 (by decide) (by decide),
    multshiftN2L k p d hd 78 6 2 (by decide) (by decide),
    multshiftN0R k p d hd 78 6 2 (by decide) (by decide),
    multshiftN1R k p d hd 78 6 2 (by decide) (by decide),
    multshiftN2R k p d hd 78 6 2 (by decide) (by decide),
    multshiftN0L k p d hd 78 18 2 (by decide) (by decide),
    multshiftN1L k p d hd 78 18 2 (by decide) (by decide),
    multshiftN2L k p d hd 78 18 2 (by decide) (by decide),
    multshiftN0R k p d hd 78 18 1 (by decide) (by decide),
    multshiftN1R k p d hd 78 18 1 (by decide) (by decide),
    multshiftN2R k p d hd 78 18 1 (by decide) (by decide),
    multshiftP0L k p d hd 81 3 2 (by decide) (by decide),
    multshiftP1L k p d hd 81 3 2 (by decide) (by decide),
    multshiftP2L k p d hd 81 3 2 (by decide) (by decide),
    multshiftP0R k p d hd 81 3 2 (by decide) (by decide),
    multshiftP1R k p d hd 81 3 2 (by decide) (by decide),
    multshiftP2R k p d hd 81 3 2 (by decide) (by decide),
    multshiftP0L k p d hd 81 12 2 (by decide) (by decide),
    multshiftP1L k p d hd 81 12 2 (by decide) (by decide),
    multshiftP2L k p d hd 81 12 2 (by decide) (by decide),
    multshiftP0R k p d hd 81 12 2 (by decide) (by decide),
    multshiftP1R k p d hd 81 12 2 (by decide) (by decide),
    multshiftP2R k p d hd 81 12 2 (by decide) (by decide),
    multshiftP0L k p d hd 81 15 2 (by decide) (by decide),
    multshiftP1L k p d hd 81 15 2 (by decide) (by decide),
    multshiftP2L k p d hd 81 15 2 (by decide) (by decide),
    multshiftP0R k p d hd 81 15 2 (by decide) (by decide),
    multshiftP1R k p d hd 81 15 2 (by decide) (by decide),
    multshiftP2R k p d hd 81 15 2 (by decide) (by decide)]
theorem trans7 (k : Nat) (p d : P) (hd : Far p d) :
    p ∈ bal7 (k+1) ↔ sub p d ∈ bal7 k := by
  rw [← List.count_pos_iff, ← List.count_pos_iff, count_trans7 k p d hd]

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 8192 in
theorem bounds7 (k : Nat) (p : P) (hp : p ∈ bal7 k) :
    plane p ∧ (3 ≤ k → large p) ∧ (k = 0 → small p) := by
  simp only [bal7,List.mem_append,mem_run,or_assoc] at hp
  rcases hp with ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ <;> simp only [plane,large,small] <;> omega
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 8192 in
theorem length7 (k : Nat) : (bal7 k).length = 30*k+57 := by
  simp only [bal7,List.length_append,run,List.length_map,List.length_range]; omega
end Growth

/-! 对一个候选、它的父代以及可能阻挡它的所有旧三角形，使用同一个平移。 -/

namespace Growth
def Safe (p d : P) : Prop := Far p d ∧ ¬small p ∧ ¬small (sub p d)

set_option maxHeartbeats 5000000 in
theorem bounds (n : Nat) (p : P) (hp : p ∈ layer n) :
    plane p ∧ (32 ≤ n → large p) ∧ (n < 16 → small p) := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    simp only [layer,List.mem_cons,List.not_mem_nil,or_false] at hp
    repeat' (apply Or.elim hp <;> intro hp)
    all_goals subst p; unfold plane large small; decide
  | m+8 =>
    simp only [eq0,eq1,eq2,eq3,eq4,eq5,eq6,eq7,layer] at hp
    split at hp
    · have h := bounds0 _ _ hp; exact ⟨h.1, fun _ => h.2.1 (by omega),fun _ => h.2.2 (by omega)⟩
    · have h := bounds1 _ _ hp; exact ⟨h.1, fun _ => h.2.1 (by omega),fun _ => h.2.2 (by omega)⟩
    · have h := bounds2 _ _ hp; exact ⟨h.1, fun _ => h.2.1 (by omega),fun _ => h.2.2 (by omega)⟩
    · have h := bounds3 _ _ hp; exact ⟨h.1, fun _ => h.2.1 (by omega),fun _ => h.2.2 (by omega)⟩
    · have h := bounds4 _ _ hp; exact ⟨h.1, fun _ => h.2.1 (by omega),fun _ => h.2.2 (by omega)⟩
    · have h := bounds5 _ _ hp; exact ⟨h.1, fun _ => h.2.1 (by omega),fun _ => h.2.2 (by omega)⟩
    · have h := bounds6 _ _ hp; exact ⟨h.1, fun _ => h.2.1 (by omega),fun _ => h.2.2 (by omega)⟩
    · have h := bounds7 _ _ hp; exact ⟨h.1, fun _ => h.2.1 (by omega),fun _ => h.2.2 (by omega)⟩

set_option maxHeartbeats 5000000 in
theorem trans (n : Nat) (p d : P) (hd : Safe p d) :
    p ∈ layer (n+8) ↔ sub p d ∈ layer n := by
  by_cases h : n < 8
  · exact iff_of_false (fun hp => hd.2.1 ((bounds _ _ hp).2.2 (by omega)))
      (fun hp => hd.2.2 ((bounds _ _ hp).2.2 (by omega)))
  obtain ⟨m,rfl⟩ : ∃ m, n = m+8 := ⟨n-8,by omega⟩
  simp only [eq0,eq1,eq2,eq3,eq4,eq5,eq6,eq7,layer, show (m+8)%8 = m%8 by omega, show (m+8)/8 = m/8+1 by omega]
  split
  · exact trans0 _ _ _ hd.1
  · exact trans1 _ _ _ hd.1
  · exact trans2 _ _ _ hd.1
  · exact trans3 _ _ _ hd.1
  · exact trans4 _ _ _ hd.1
  · exact trans5 _ _ _ hd.1
  · exact trans6 _ _ _ hd.1
  · exact trans7 _ _ _ hd.1
set_option maxHeartbeats 5000000 in
theorem step_bound (n : Nat) (d : P) (h : d ∈ steps n) : near d ∧ plane d := by
  unfold steps at h
  split at h <;> simp at h <;> rcases h with rfl|rfl|rfl <;> unfold near plane <;> decide

set_option maxHeartbeats 5000000 in
theorem periodic (n : Nat) : steps (n+8) = steps n ∧ pos (n+8) = pos n := by
  simp only [steps,pos,show (n+8)%4 = n%4 by omega,and_self]

set_option maxHeartbeats 5000000 in
theorem hit_near (s t : Bool) (d : P) (h : hit s t d = true) (e : plane d) : near d := by
  unfold plane at e
  cases s <;> cases t <;> simp [hit] at h <;> unfold near <;> omega

set_option maxHeartbeats 5000000 in
theorem choose_shift (p : P) (e : plane p)
    (h : ∃ q, large q ∧ near (sub p q)) :
    ∃ d, ∀ u, near (sub u p) → Safe u d := by
  obtain ⟨q,hq,hn⟩ := h
  simp only [large,near,sub] at hq hn
  unfold plane at e
  have big : p.x ≥ 151 ∨ p.y ≥ 151 ∨ p.z ≥ 151 ∨ p.x ≤ -151 ∨ p.y ≤ -151 ∨ p.z ≤ -151 := by omega
  clear hq hn
  have hh : (p.x ≥ 51 ∧ p.y ≤ -51 ∧ p.x-p.z ≥ 77 ∧ p.z-p.y ≥ 77) ∨
      (p.x ≥ 51 ∧ p.z ≤ -51 ∧ p.x-p.y ≥ 77 ∧ p.y-p.z ≥ 77) ∨
      (p.y ≥ 51 ∧ p.x ≤ -51 ∧ p.y-p.z ≥ 77 ∧ p.z-p.x ≥ 77) ∨
      (p.y ≥ 51 ∧ p.z ≤ -51 ∧ p.y-p.x ≥ 77 ∧ p.x-p.z ≥ 77) ∨
      (p.z ≥ 51 ∧ p.x ≤ -51 ∧ p.z-p.y ≥ 77 ∧ p.y-p.x ≥ 77) ∨
      (p.z ≥ 51 ∧ p.y ≤ -51 ∧ p.z-p.x ≥ 77 ∧ p.x-p.y ≥ 77) ∨
      (p.x ≥ 90 ∧ p.y ≤ -30 ∧ p.z ≤ -30) ∨
      (p.x ≤ -90 ∧ p.y ≥ 30 ∧ p.z ≥ 30) ∨
      (p.y ≥ 90 ∧ p.z ≤ -30 ∧ p.x ≤ -30) ∨
      (p.y ≤ -90 ∧ p.z ≥ 30 ∧ p.x ≥ 30) ∨
      (p.z ≥ 90 ∧ p.x ≤ -30 ∧ p.y ≤ -30) ∨
      (p.z ≤ -90 ∧ p.x ≥ 30 ∧ p.y ≥ 30) := by
    rcases big with h|h|h|h|h|h
    · by_cases a : p.y ≥ 30
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (?_))))))))))); omega
      by_cases c : p.y ≥ -29
      · refine Or.inr (Or.inl ?_); omega
      by_cases f : p.z ≥ 30
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))); omega
      by_cases g : p.z ≥ -29
      · refine Or.inl ?_; omega
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))); omega
    · by_cases a : p.z ≥ 30
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))); omega
      by_cases c : p.z ≥ -29
      · refine Or.inr (Or.inr (Or.inl ?_)); omega
      by_cases f : p.x ≥ 30
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (?_))))))))))); omega
      by_cases g : p.x ≥ -29
      · refine Or.inr (Or.inr (Or.inr (Or.inl ?_))); omega
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))); omega
    · by_cases a : p.x ≥ 30
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))); omega
      by_cases c : p.x ≥ -29
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))); omega
      by_cases f : p.y ≥ 30
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))); omega
      by_cases g : p.y ≥ -29
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))); omega
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))); omega
    · by_cases a : -p.y ≥ 30
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))); omega
      by_cases c : -p.y ≥ -29
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))); omega
      by_cases f : -p.z ≥ 30
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))); omega
      by_cases g : -p.z ≥ -29
      · refine Or.inr (Or.inr (Or.inl ?_)); omega
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))); omega
    · by_cases a : -p.z ≥ 30
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))); omega
      by_cases c : -p.z ≥ -29
      · refine Or.inl ?_; omega
      by_cases f : -p.x ≥ 30
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))); omega
      by_cases g : -p.x ≥ -29
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))); omega
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))); omega
    · by_cases a : -p.x ≥ 30
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))); omega
      by_cases c : -p.x ≥ -29
      · refine Or.inr (Or.inr (Or.inr (Or.inl ?_))); omega
      by_cases f : -p.y ≥ 30
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))); omega
      by_cases g : -p.y ≥ -29
      · refine Or.inr (Or.inl ?_); omega
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (?_))))))))))); omega
  rcases hh with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh
  · refine ⟨⟨42,-42,0⟩,fun u hu => ⟨Or.inl ⟨rfl,?_⟩,?_,?_⟩⟩ <;> simp only [near,sub,small] at * <;> omega
  · refine ⟨⟨42,0,-42⟩,fun u hu => ⟨Or.inr (Or.inl ⟨rfl,?_⟩),?_,?_⟩⟩ <;> simp only [near,sub,small] at * <;> omega
  · refine ⟨⟨-42,42,0⟩,fun u hu => ⟨Or.inr (Or.inr (Or.inl ⟨rfl,?_⟩)),?_,?_⟩⟩ <;> simp only [near,sub,small] at * <;> omega
  · refine ⟨⟨0,42,-42⟩,fun u hu => ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,?_⟩))),?_,?_⟩⟩ <;> simp only [near,sub,small] at * <;> omega
  · refine ⟨⟨-42,0,42⟩,fun u hu => ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,?_⟩)))),?_,?_⟩⟩ <;> simp only [near,sub,small] at * <;> omega
  · refine ⟨⟨0,-42,42⟩,fun u hu => ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,?_⟩))))),?_,?_⟩⟩ <;> simp only [near,sub,small] at * <;> omega
  · refine ⟨⟨42,-21,-21⟩,fun u hu => ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,?_⟩)))))),?_,?_⟩⟩ <;> simp only [near,sub,small] at * <;> omega
  · refine ⟨⟨-42,21,21⟩,fun u hu => ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,?_⟩))))))),?_,?_⟩⟩ <;> simp only [near,sub,small] at * <;> omega
  · refine ⟨⟨-21,42,-21⟩,fun u hu => ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,?_⟩)))))))),?_,?_⟩⟩ <;> simp only [near,sub,small] at * <;> omega
  · refine ⟨⟨21,-42,21⟩,fun u hu => ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,?_⟩))))))))),?_,?_⟩⟩ <;> simp only [near,sub,small] at * <;> omega
  · refine ⟨⟨-21,-21,42⟩,fun u hu => ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,?_⟩)))))))))),?_,?_⟩⟩ <;> simp only [near,sub,small] at * <;> omega
  · refine ⟨⟨21,21,-42⟩,fun u hu => ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl,?_⟩))))))))))),?_,?_⟩⟩ <;> simp only [near,sub,small] at * <;> omega
end Growth

namespace Growth

set_option maxHeartbeats 1000000 in
theorem past_mem (n : Nat) (q : P) (s : Bool) :
    (q,s) ∈ past n ↔ ∃ m, m < n ∧ q ∈ layer m ∧ pos m = s := by
  induction n with
  | zero => simp [past]
  | succ n ih =>
    simp only [past,List.mem_append,tagged,List.mem_map,Prod.mk.injEq,ih]
    constructor
    · rintro (⟨p,h,rfl,rfl⟩|⟨m,h,u,v⟩)
      · exact ⟨n,by omega,h,rfl⟩
      · exact ⟨m,by omega,u,v⟩
    · rintro ⟨m,h,u,v⟩
      by_cases e : m = n
      · subst m; exact .inl ⟨q,u,rfl,v⟩
      · exact .inr ⟨m,by omega,u,v⟩

def blocked (n : Nat) (p : P) :=
  ∃ m, m < n ∧ ∃ q ∈ layer m, hit (pos n) (pos m) (sub q p) = true

set_option maxHeartbeats 1000000 in
theorem clear_iff (n : Nat) (p : P) :
    clear n (past n) p = true ↔ ¬blocked n p := by
  have eq : (past n).any (fun b => hit (pos n) b.2 (sub b.1 p)) = true ↔ blocked n p := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨⟨q,s⟩,h,g⟩
      obtain ⟨m,u,v,rfl⟩ := (past_mem _ _ _).mp h
      exact ⟨m,u,q,v,g⟩
    · rintro ⟨m,u,q,v,g⟩
      exact ⟨(q,pos m),(past_mem _ _ _).mpr ⟨m,u,v,rfl⟩,g⟩
  rw [← eq]; simp [clear]

set_option maxHeartbeats 1000000 in
theorem moved (p d : P) : ∀ q, sub (sub q d) (sub p d) = sub q p := by
  intro q; simp only [sub,P.mk.injEq]; omega

set_option maxHeartbeats 1000000 in
theorem blockers (n : Nat) (p d : P) (e : plane p)
    (hd : ∀ q, near (sub q p) → Safe q d) :
    blocked (n+8) p ↔ blocked n (sub p d) := by
  constructor
  · rintro ⟨m,h,q,hq,b⟩
    have hpl := (bounds _ _ hq).1
    have f := hd q (hit_near _ _ _ b (by simp only [plane,sub] at *; omega))
    have hm : 8 ≤ m := by
      apply Classical.byContradiction; intro ht
      have sm := (bounds _ _ hq).2.2 (by omega)
      exact f.2.1 sm
    obtain ⟨j,rfl⟩ : ∃ j, m = j+8 := ⟨m-8,by omega⟩
    refine ⟨j,by omega,sub q d,(trans j q d f).mp hq,?_⟩
    rw [moved]
    rwa [(periodic n).2,(periodic j).2] at b
  · rintro ⟨m,h,q,hq,b⟩
    have hpl := (bounds _ _ hq).1
    have fd := hd p (by simp [near,sub])
    have ed : plane d := by
      rcases fd.1 with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> unfold plane <;> decide
    have hn := hit_near _ _ _ b (by simp only [plane,sub] at *; omega)
    have he : sub (plus q d) p = sub q (sub p d) := by simp only [sub,plus,P.mk.injEq]; omega
    have f := hd (plus q d) (he.symm ▸ hn)
    refine ⟨m+8,by omega,plus q d,(trans m _ _ f).mpr ?_,?_⟩
    · have : sub (plus q d) d = q := by cases q; simp [sub,plus]
      rwa [this]
    · rwa [he,(periodic n).2,(periodic m).2]

set_option maxHeartbeats 1000000 in
theorem cand (n : Nat) (p : P) :
    p ∈ candidates (n+1) (layer n) ↔ ∃ u ∈ steps (n+1), sub p u ∈ layer n := by
  simp only [candidates,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨q,h,u,g,rfl⟩
    refine ⟨u,g,?_⟩
    have : sub (plus q u) u = q := by cases q; simp [sub,plus]
    rwa [this]
  · rintro ⟨u,g,h⟩
    refine ⟨_,h,u,g,?_⟩
    cases p; simp [plus,sub]

set_option maxHeartbeats 1000000 in
theorem local_step (n : Nat) (p d : P) (e : plane p)
    (hd : ∀ q, near (sub q p) → Safe q d) :
    p ∈ actual (n+8) ↔ sub p d ∈ actual n := by
  simp only [actual,grow,List.mem_filter,clear_iff,cand,
    show n+8+1 = n+1+8 by omega,(periodic (n+1)).1,blockers (n+1) p d e hd]
  apply and_congr_left
  intro _
  apply exists_congr
  intro u
  apply and_congr_right
  intro g
  have hn := (step_bound _ _ g).1
  have f := hd (sub p u) (by simp only [near,sub] at *; omega)
  rw [trans n _ _ f]
  have eq : sub (sub p u) d = sub (sub p d) u := by simp only [sub,P.mk.injEq]; omega
  rw [eq]
end Growth

namespace Growth
/-- 对足够大的代数，在局部平移后应用八代前的转移等式。 -/
theorem validity (init : ∀ n, n < 32 → Valid n) (n : Nat) : Valid n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 32
    · exact init _ h
    obtain ⟨k,rfl⟩ : ∃ k, n = k+8 := ⟨n-8,by omega⟩
    intro p
    have reduce (t : p ∈ candidates (k+8+1) (layer (k+8)) ∨ p ∈ layer (k+8+1)) :
        p ∈ actual (k+8) ↔ p ∈ layer (k+8+1) := by
      have he : plane p ∧ ∃ q, large q ∧ near (sub p q) := by
        rcases t with u|u
        · obtain ⟨v,g,hv⟩ := (cand _ _).mp u
          obtain ⟨u1,u2,_⟩ := bounds _ _ hv
          obtain ⟨w1,w2⟩ := step_bound _ _ g
          refine ⟨?_,_,u2 (by omega),?_⟩ <;> simp only [near,sub,plane] at * <;> omega
        · obtain ⟨u1,u2,_⟩ := bounds _ _ u
          exact ⟨u1,_,u2 (by omega),by simp [near,sub]⟩
      obtain ⟨d,hd⟩ := choose_shift _ he.1 he.2
      rw [local_step k p d he.1 hd,ih k (by omega) (sub p d)]
      exact (trans (k+1) p d (hd p (by simp [near,sub]))).symm
    constructor
    · intro g; exact (reduce (.inl (List.mem_filter.mp g).1)).mp g
    · intro g; exact (reduce (.inr g)).mpr g

theorem follows (v : ∀ n, Valid n) (n : Nat) :
    (∀ p, p ∈ (process n).1 ↔ p ∈ layer n) ∧
    (∀ b, b ∈ (process n).2 ↔ b ∈ past n) := by
  induction n with
  | zero => exact ⟨fun _ => Iff.rfl,fun _ => Iff.rfl⟩
  | succ n ih =>
    have hist : ∀ b, b ∈ tagged n (process n).1 ++ (process n).2 ↔ b ∈ past (n+1) := by
      intro b
      simp only [past,List.mem_append,tagged,List.mem_map,ih.1,ih.2]
    refine ⟨?_,hist⟩
    intro p
    rw [← v n p]
    simp only [process,List.mem_eraseDups,actual,grow,List.mem_filter,candidates,
      List.mem_flatMap,ih.1,clear,Bool.not_eq_true',List.any_eq_false,hist]
end Growth


namespace Growth

/-- 前三个区块之后，若某中心出现两次，平移就会得到前一区块的重复中心。 -/
theorem nodup_of_shift (L : Nat → List P)
    (bd : ∀ k p, p ∈ L k → plane p ∧ (3 ≤ k → large p) ∧ (k = 0 → small p))
    (tr : ∀ k p d, Far p d → List.count p (L (k+1)) = List.count (sub p d) (L k))
    (init : ∀ k, k < 3 → (L k).Nodup) (k : Nat) : (L k).Nodup := by
  induction k with
  | zero => exact init 0 (by decide)
  | succ k ih =>
    by_cases hs : k+1 < 3
    · exact init _ hs
    rw [List.nodup_iff_count_le_one] at ih ⊢
    intro p
    by_cases hp : p ∈ L (k+1)
    · obtain ⟨he,hl,_⟩ := bd _ _ hp
      have hn : near (sub p p) := by simp [near,sub]
      obtain ⟨d,hd⟩ := choose_shift p he ⟨p,hl (by omega),hn⟩
      rw [tr k p d (hd p hn).1]
      exact ih _
    · rw [List.count_eq_zero_of_not_mem hp]
      exact Nat.zero_le _

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem nodup0 (k : Nat) : (bal0 k).Nodup := by
  refine nodup_of_shift bal0 bounds0 count_trans0 ?_ k
  intro j hj
  interval_cases j <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem nodup1 (k : Nat) : (bal1 k).Nodup := by
  refine nodup_of_shift bal1 bounds1 count_trans1 ?_ k
  intro j hj
  interval_cases j <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem nodup2 (k : Nat) : (bal2 k).Nodup := by
  refine nodup_of_shift bal2 bounds2 count_trans2 ?_ k
  intro j hj
  interval_cases j <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem nodup3 (k : Nat) : (bal3 k).Nodup := by
  refine nodup_of_shift bal3 bounds3 count_trans3 ?_ k
  intro j hj
  interval_cases j <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem nodup4 (k : Nat) : (bal4 k).Nodup := by
  refine nodup_of_shift bal4 bounds4 count_trans4 ?_ k
  intro j hj
  interval_cases j <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem nodup5 (k : Nat) : (bal5 k).Nodup := by
  refine nodup_of_shift bal5 bounds5 count_trans5 ?_ k
  intro j hj
  interval_cases j <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem nodup6 (k : Nat) : (bal6 k).Nodup := by
  refine nodup_of_shift bal6 bounds6 count_trans6 ?_ k
  intro j hj
  interval_cases j <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem nodup7 (k : Nat) : (bal7 k).Nodup := by
  refine nodup_of_shift bal7 bounds7 count_trans7 ?_ k
  intro j hj
  interval_cases j <;> decide +kernel

end Growth

/-! 核验从第 0 代到第 32 代的所有转移。 -/

/-! 先用坐标界排除全部足够早的旧代，只需逐项检查剩余的近期位置。 -/
namespace Growth.Fast
def outer (r : Int) (p : P) : Bool :=
  decide (p.x+p.y+p.z = 0 ∧
    (p.x ≥ r+7 ∨ p.x ≤ -r-7 ∨ p.y ≥ r+7 ∨ p.y ≤ -r-7 ∨ p.z ≥ r+7 ∨ p.z ≤ -r-7))

def inner (r : Int) (p : P) : Bool :=
  decide (p.x+p.y+p.z = 0 ∧ -r ≤ p.x ∧ p.x ≤ r ∧ -r ≤ p.y ∧ p.y ≤ r ∧ -r ≤ p.z ∧ p.z ≤ r)

def separated (n k : Nat) (r : Int) : Bool :=
  (layer (n+1)).all (outer r) && ((past (n+1)).drop k).all fun b => inner r b.1

theorem noninterference (s t : Bool) (p q : P) (r : Int)
    (hp : outer r p = true) (hq : inner r q = true) :
    ¬ hit s t (sub q p) = true := by
  simp only [outer,inner,decide_eq_true_eq] at hp hq
  intro hx; cases s <;> cases t <;> simp [hit] at hx <;> simp only [sub] at hx <;> omega

end Growth.Fast

/-!
有限初始段按两个坐标交替二分。每个叶节点双向核对候选与预测集合。
旧代名单在分割线两侧各保留宽度 8 的区域，所以不会漏掉跨区的阻挡者。
-/
namespace Growth.Partition

def axis (b : Bool) (p : P) : Int := if b then p.x else p.y

def checkLeaf (n : Nat) (cs v : List P) (old : Old) : Bool :=
  (cs.all fun p => v.contains p || !(clear n old p)) &&
  (v.all fun p => cs.contains p && clear n old p)

def Correct (n : Nat) (cs v : List P) (old : Old) : Prop :=
  ∀ p, p ∈ cs ∧ clear n old p = true ↔ p ∈ v

theorem leaf_ok (n : Nat) (cs v : List P) (old : Old) (h : checkLeaf n cs v old = true) :
    Correct n cs v old := by
  simp only [checkLeaf, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    Bool.or_eq_true, Bool.not_eq_true'] at h
  intro p
  constructor
  · rintro ⟨hp, hu⟩
    exact (h.1 p hp).resolve_right (by simp [hu])
  · exact h.2 p

def check (n : Nat) : Nat → Bool → Int → Int → Int → List P → List P → Old → Bool
  | 0, _, _, _, _, cs, v, old => checkLeaf n cs v old
  | i+1, b, x, y, d, cs, v, old =>
    if cs.isEmpty && v.isEmpty then true else
    let d' := if b then d else d/2
    check n i (!b) y (x-d) d'
        (cs.filter fun p => decide (axis b p < x))
        (v.filter fun p => decide (axis b p < x))
        (old.filter fun q => decide (axis b q.1 < x+8)) &&
    check n i (!b) y (x+d) d'
        (cs.filter fun p => decide (x ≤ axis b p))
        (v.filter fun p => decide (x ≤ axis b p))
        (old.filter fun q => decide (x-8 ≤ axis b q.1))

theorem part_ok {n : Nat} {cs v : List P} {old : Old}
    (hv : ∀ p ∈ v, plane p) (ho : ∀ q ∈ old, plane q.1)
    (sel keep : P → Bool)
    (close : ∀ p q, sel p = true → near (sub q p) → keep q = true)
    (h : Correct n (cs.filter sel) (v.filter sel) (old.filter fun q => keep q.1))
    (p : P) (hp : sel p = true) : p ∈ cs ∧ clear n old p = true ↔ p ∈ v := by
  specialize h p
  simp only [List.mem_filter, hp, and_true] at h
  constructor
  · rintro ⟨hc, hu⟩
    apply h.mp
    refine ⟨hc, ?_⟩
    simp only [clear, Bool.not_eq_true', List.any_eq_false] at hu ⊢
    exact fun q hq => hu q (List.mem_filter.mp hq).1
  · intro hmem
    obtain ⟨hc, hu⟩ := h.mpr hmem
    refine ⟨hc, ?_⟩
    simp only [clear, Bool.not_eq_true', List.any_eq_false] at hu ⊢
    intro q hq
    by_contra! ht
    have e : plane (sub q.1 p) := by
      have h1 := hv p hmem
      have h2 := ho q hq
      simp only [plane, sub] at h1 h2 ⊢
      omega
    have hk := close p q.1 hp (hit_near _ _ _ ht e)
    have hf := hu q (List.mem_filter.mpr ⟨hq, hk⟩)
    simp [ht] at hf

theorem check_ok (n i : Nat) (b : Bool) (x y d : Int) (cs v : List P) (old : Old)
    (hv : ∀ p ∈ v, plane p) (ho : ∀ q ∈ old, plane q.1)
    (h : check n i b x y d cs v old = true) : Correct n cs v old := by
  induction i generalizing b x y d cs v old with
  | zero => exact leaf_ok n cs v old h
  | succ i ih =>
    rw [check] at h
    split at h
    · rename_i hem
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hem
      simp [Correct, hem.1, hem.2]
    · obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
      intro p
      rcases lt_or_ge (axis b p) x with hlt|hle
      · refine part_ok hv ho (fun t => decide (axis b t < x)) (fun t => decide (axis b t < x+8))
          ?_ (ih _ _ _ _ _ _ _ ?_ ?_ hl) p (decide_eq_true hlt)
        · intro u w hs hn
          cases b <;> simp [near, sub, axis] at hs hn ⊢ <;> omega
        · exact fun u hu => hv u (List.mem_filter.mp hu).1
        · exact fun u hu => ho u (List.mem_filter.mp hu).1
      · refine part_ok hv ho (fun t => decide (x ≤ axis b t)) (fun t => decide (x-8 ≤ axis b t))
          ?_ (ih _ _ _ _ _ _ _ ?_ ?_ hr) p (decide_eq_true hle)
        · intro u w hs hn
          cases b <;> simp [near, sub, axis] at hs hn ⊢ <;> omega
        · exact fun u hu => hv u (List.mem_filter.mp hu).1
        · exact fun u hu => ho u (List.mem_filter.mp hu).1

def cert (n k : Nat) := check (n+1) 8 true 0 0 96
    (candidates (n+1) (layer n)) (layer (n+1)) ((past (n+1)).take k)

theorem certify (n k : Nat) (r : Int) (sep : Fast.separated n k r = true)
    (ok : cert n k = true) : Valid n := by
  have hv : ∀ p ∈ layer (n+1), plane p := fun p hp => (bounds _ _ hp).1
  have ho : ∀ q ∈ (past (n+1)).take k, plane q.1 := by
    rintro ⟨q,s⟩ hq
    obtain ⟨m,_,hm,_⟩ := (past_mem _ _ _).mp (List.mem_of_mem_take hq)
    exact (bounds m q hm).1
  have hc := check_ok (n+1) 8 true 0 0 96 (candidates (n+1) (layer n)) _ _ hv ho ok
  simp only [Fast.separated, Bool.and_eq_true, List.all_eq_true] at sep
  intro p
  have cut : clear (n+1) (past (n+1)) p =
      (clear (n+1) ((past (n+1)).take k) p &&
       clear (n+1) ((past (n+1)).drop k) p) := by
    unfold clear
    conv => lhs; rw [← List.take_append_drop k (past (n+1)), List.any_append]
    simp
  simp only [actual,grow,List.mem_filter,cut,Bool.and_eq_true]
  constructor
  · rintro ⟨h1,h2,_⟩
    exact (hc p).mp ⟨h1,h2⟩
  · intro hp
    obtain ⟨h1,h2⟩ := (hc p).mpr hp
    refine ⟨h1,h2,?_⟩
    simp only [clear,Bool.not_eq_true',List.any_eq_false]
    exact fun b hb => Fast.noninterference _ _ _ _ r (sep.1 p hp) (sep.2 b hb)
end Growth.Partition

namespace Growth
set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem base0 : Valid 0 :=
  Partition.certify 0 1 1 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem base1 : Valid 1 :=
  Partition.certify 1 3 0 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem base2 : Valid 2 :=
  Partition.certify 2 13 8 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem base3 : Valid 3 :=
  Partition.certify 3 24 5 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem base4 : Valid 4 :=
  Partition.certify 4 48 18 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem base5 : Valid 5 :=
  Partition.certify 5 69 12 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem base6 : Valid 6 :=
  Partition.certify 6 99 29 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem base7 : Valid 7 :=
  Partition.certify 7 90 26 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem base8 : Valid 8 :=
  Partition.certify 8 144 39 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem base9 : Valid 9 :=
  Partition.certify 9 153 33 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem base10 : Valid 10 :=
  Partition.certify 10 183 50 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem base11 : Valid 11 :=
  Partition.certify 11 144 47 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem base12 : Valid 12 :=
  Partition.certify 12 228 60 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem base13 : Valid 13 :=
  Partition.certify 13 249 54 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem base14 : Valid 14 :=
  Partition.certify 14 279 71 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem base15 : Valid 15 :=
  Partition.certify 15 210 68 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem base16 : Valid 16 :=
  Partition.certify 16 324 81 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem base17 : Valid 17 :=
  Partition.certify 17 333 75 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem base18 : Valid 18 :=
  Partition.certify 18 363 92 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem base19 : Valid 19 :=
  Partition.certify 19 264 89 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem base20 : Valid 20 :=
  Partition.certify 20 408 102 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem base21 : Valid 21 :=
  Partition.certify 21 429 96 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem base22 : Valid 22 :=
  Partition.certify 22 459 113 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem base23 : Valid 23 :=
  Partition.certify 23 330 110 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem base24 : Valid 24 :=
  Partition.certify 24 504 123 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem base25 : Valid 25 :=
  Partition.certify 25 513 117 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem base26 : Valid 26 :=
  Partition.certify 26 543 134 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem base27 : Valid 27 :=
  Partition.certify 27 384 131 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem base28 : Valid 28 :=
  Partition.certify 28 588 144 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem base29 : Valid 29 :=
  Partition.certify 29 609 138 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem base30 : Valid 30 :=
  Partition.certify 30 639 155 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem base31 : Valid 31 :=
  Partition.certify 31 450 152 (by decide +kernel) (by decide +kernel)

end Growth

namespace Growth
set_option maxHeartbeats 1000000 in
theorem initial (n : Nat) (h : n < 32) : Valid n := by
  have hs : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 := by omega
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact base0
  · exact base1
  · exact base2
  · exact base3
  · exact base4
  · exact base5
  · exact base6
  · exact base7
  · exact base8
  · exact base9
  · exact base10
  · exact base11
  · exact base12
  · exact base13
  · exact base14
  · exact base15
  · exact base16
  · exact base17
  · exact base18
  · exact base19
  · exact base20
  · exact base21
  · exact base22
  · exact base23
  · exact base24
  · exact base25
  · exact base26
  · exact base27
  · exact base28
  · exact base29
  · exact base30
  · exact base31
end Growth

/-! 从已经证明的逐代等式计算基数，再回到无序的实数顶点集合。 -/

/- Adapted from the power series calculation in open-math-agents PR 54442.
   Here a is arbitrary and all coefficients and recurrence are hypotheses. -/
namespace Barker
open PowerSeries
theorem series_eq (a : ℕ → ℤ)
    (recurrent : ∀ n : ℕ, 10 < n → a n = a (n-2) + a (n-8) - a (n-10))
    (h0 : a 0 = 1)
    (h1 : a 1 = 3)
    (h2 : a 2 = 9)
    (h3 : a 3 = 12)
    (h4 : a 4 = 24)
    (h5 : a 5 = 24)
    (h6 : a 6 = 39)
    (h7 : a 7 = 27)
    (h8 : a 8 = 54)
    (h9 : a 9 = 33)
    (h10 : a 10 = 69) :
    PowerSeries.mk a *
      ((X - 1)^2 * (X + 1)^2 * (X^2+1) * (X^4+1)) =
    7 * X ^ 10 + 3 * X ^ 9 + 14 * X ^ 8 + 3 * X ^ 7 + 15 * X ^ 6 + 12 * X ^ 5 + 15 * X ^ 4 +
        9 * X ^ 3 + 8 * X ^ 2 + 3 * X + 1 := by
  have den : ((X - 1)^2 * (X + 1)^2 * (X^2+1) * (X^4+1) : PowerSeries ℤ) =
      1 - X^2 - X^8 + X^10 := by ring
  have num : (7 * X ^ 10 + 3 * X ^ 9 + 14 * X ^ 8 + 3 * X ^ 7 + 15 * X ^ 6 + 12 * X ^ 5 + 15 * X ^ 4 +
        9 * X ^ 3 + 8 * X ^ 2 + 3 * X + 1 : PowerSeries ℤ) =
    C (1 : ℤ) * (X : PowerSeries ℤ)^0 + C (3 : ℤ) * (X : PowerSeries ℤ)^1 + C (8 : ℤ) * (X : PowerSeries ℤ)^2 + C (9 : ℤ) * (X : PowerSeries ℤ)^3 + C (15 : ℤ) * (X : PowerSeries ℤ)^4 + C (12 : ℤ) * (X : PowerSeries ℤ)^5 + C (15 : ℤ) * (X : PowerSeries ℤ)^6 + C (3 : ℤ) * (X : PowerSeries ℤ)^7 + C (14 : ℤ) * (X : PowerSeries ℤ)^8 + C (3 : ℤ) * (X : PowerSeries ℤ)^9 + C (7 : ℤ) * (X : PowerSeries ℤ)^10 := by simp; ring
  rw [den,num]
  refine PowerSeries.ext fun n => ?_
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_C]
  by_cases h : n ≤ 10
  · interval_cases n <;> norm_num [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10]
  · have hr := recurrent n (by omega)
    have h2 : 2 ≤ n := by omega
    have h8 : 8 ≤ n := by omega
    have h10 : 10 ≤ n := by omega
    simp only [if_pos h2, if_pos h8, if_pos h10]
    have hb : ∀ k ≤ 10, n-k ≠ 0 := by omega
    simp (disch := omega) only [hb, if_false, add_zero, if_pos]
    omega

end Barker

namespace Growth
theorem exact_layer (n : ℕ) : (process n).1.toFinset = (layer n).toFinset := by
  ext p
  simp only [List.mem_toFinset, (follows (validity initial) n).1]

set_option maxHeartbeats 2000000 in
theorem distinct (n : ℕ) : (layer n).Nodup := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide +kernel
  | m+8 =>
    simp only [layer,eq0,eq1,eq2,eq3,eq4,eq5,eq6,eq7]
    split
    · exact nodup0 _
    · exact nodup1 _
    · exact nodup2 _
    · exact nodup3 _

    · exact nodup4 _
    · exact nodup5 _
    · exact nodup6 _
    · exact nodup7 _

end Growth
namespace A261951
open Growth PowerSeries

/-- 这一代中互异的新三角形的数量。 -/
def a (n : ℕ) : ℤ := (process n).1.toFinset.card

theorem count (n : ℕ) : a n = ((layer n).length : ℤ) := by
  unfold a
  rw [exact_layer,List.toFinset_card_of_nodup (distinct n)]

set_option maxHeartbeats 2000000 in
theorem eight (n : ℕ) (hn : 1 ≤ n) :
    a (n+8) = a n + if n%2 = 0 then 60 else 30 := by
  rw [count,count]
  by_cases h : n < 8
  · interval_cases n <;> decide +kernel
  obtain ⟨m,rfl⟩ : ∃ m, n = m+8 := ⟨n-8,by omega⟩
  have hs : m%8 = 0 ∨ m%8 = 1 ∨ m%8 = 2 ∨ m%8 = 3 ∨ m%8 = 4 ∨ m%8 = 5 ∨ m%8 = 6 ∨ m%8 = 7 := by omega
  rcases hs with e|e|e|e|e|e|e|e
  · simp only [layer,show (m+8)%8 = m%8 by omega,show (m+8)/8 = m/8+1 by omega,e,
      eq0,length0,show (m+8)%2 = 0 by omega]
    norm_num; omega
  · simp only [layer,show (m+8)%8 = m%8 by omega,show (m+8)/8 = m/8+1 by omega,e,
      eq1,length1,show (m+8)%2 = 1 by omega]
    norm_num; omega
  · simp only [layer,show (m+8)%8 = m%8 by omega,show (m+8)/8 = m/8+1 by omega,e,
      eq2,length2,show (m+8)%2 = 0 by omega]
    norm_num; omega
  · simp only [layer,show (m+8)%8 = m%8 by omega,show (m+8)/8 = m/8+1 by omega,e,
      eq3,length3,show (m+8)%2 = 1 by omega]
    norm_num; omega
  · simp only [layer,show (m+8)%8 = m%8 by omega,show (m+8)/8 = m/8+1 by omega,e,
      eq4,length4,show (m+8)%2 = 0 by omega]
    norm_num; omega
  · simp only [layer,show (m+8)%8 = m%8 by omega,show (m+8)/8 = m/8+1 by omega,e,
      eq5,length5,show (m+8)%2 = 1 by omega]
    norm_num; omega
  · simp only [layer,show (m+8)%8 = m%8 by omega,show (m+8)/8 = m/8+1 by omega,e,
      eq6,length6,show (m+8)%2 = 0 by omega]
    norm_num; omega
  · simp only [layer,show (m+8)%8 = m%8 by omega,show (m+8)/8 = m/8+1 by omega,e,
      eq7,length7,show (m+8)%2 = 1 by omega]
    norm_num; omega

theorem recurrent (n : ℕ) (hn : 10 < n) :
    a n = a (n-2) + a (n-8) - a (n-10) := by
  have u := eight (n-8) (by omega)
  have v := eight (n-10) (by omega)
  rw [show n-8+8=n by omega,show (n-8)%2=(n-10)%2 by omega] at u
  rw [show n-10+8=n-2 by omega] at v
  omega

/-- 中心集合的计数满足两条猜想。 -/
theorem main :
    (∀ n : ℕ, 10 < n → a n = a (n - 2) + a (n - 8) - a (n - 10)) ∧
    PowerSeries.mk a * ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) * (X ^ 4 + 1)) =
      7 * X ^ 10 + 3 * X ^ 9 + 14 * X ^ 8 + 3 * X ^ 7 + 15 * X ^ 6 + 12 * X ^ 5 + 15 * X ^ 4 +
        9 * X ^ 3 + 8 * X ^ 2 + 3 * X + 1 := by
  refine ⟨recurrent,?_⟩
  apply Barker.series_eq a recurrent <;> rw [count] <;> decide +kernel

end A261951

namespace Growth


def born (n : ℕ) (p : P) : Prop := p ∈ (process n).1

theorem born_iff (n : ℕ) (p : P) : born n p ↔ p ∈ layer n :=
  (follows (validity initial) n).1 p

theorem in_plane {n : ℕ} {p : P} (h : born n p) : plane p :=
  (bounds n p ((born_iff n p).mp h)).1

theorem seed (p : P) : born 0 p ↔ p = zero := by simp [born,process]

/-- The count is of simultaneous births. Only earlier generations can block. -/
theorem geometric_rule (n : ℕ) (p : P) :
    born (n+1) p ↔
      (∃ q, born n q ∧ ∃ d ∈ steps (n+1), plus q d = p) ∧
      ¬ ∃ m, m ≤ n ∧ ∃ b, born m b ∧ overlaps p b (pos (n+1)) (pos m) := by
  simp only [born_iff, ← validity initial n p, actual,grow,List.mem_filter,
    candidates,List.mem_flatMap,List.mem_map,clear_iff]
  apply and_congr_right
  rintro ⟨q,hq,d,hd,rfl⟩
  have eq := (bounds _ _ hq).1
  have ed := (step_bound _ _ hd).2
  have ep : plane (plus q d) := by simp only [plane,plus] at *; omega
  apply not_congr
  unfold blocked
  apply exists_congr
  intro m
  rw [Nat.lt_succ_iff]
  apply and_congr_right
  intro _
  apply exists_congr
  intro b
  apply and_congr_right
  intro hb
  exact collision_correct _ _ ep (bounds m b hb).1 _ _

end Growth

noncomputable section
namespace Triangles
open Growth

def triangles (n : ℕ) := draw (pos n) '' {p | born n p}

private theorem candidates_real (n : ℕ) (U : Triangle) :
    (∃ T ∈ triangles n, proposed (n+1) T U) ↔
    ∃ p, (∃ q, born n q ∧ ∃ d ∈ steps (n+1), plus q d = p) ∧
      draw (pos (n+1)) p = U := by
  constructor
  · rintro ⟨_,⟨q,hq,rfl⟩,h⟩
    obtain ⟨d,hd,hu⟩ := (correspondence _ _ _).mp h
    exact ⟨_,⟨q,hq,d,hd,rfl⟩,hu.symm⟩
  · rintro ⟨_,⟨q,hq,d,hd,rfl⟩,rfl⟩
    exact ⟨_,⟨q,hq,rfl⟩,(correspondence _ _ _).mpr ⟨d,hd,rfl⟩⟩

private theorem blocked_real (n : ℕ) (p : P) (hp : plane p) :
    (∃ m, m ≤ n ∧ ∃ T ∈ triangles m, ∃ x, filled (draw (pos (n+1)) p) x ∧ filled T x) ↔
    ∃ m, m ≤ n ∧ ∃ b, born m b ∧ overlaps p b (pos (n+1)) (pos m) := by
  constructor
  · rintro ⟨m,hm,_,⟨b,hb,rfl⟩,⟨x,y,z⟩,u,v⟩
    exact ⟨m,hm,b,hb,x,y,z,(interior _ _ hp _ _ _).mp u,
      (interior _ _ (in_plane hb) _ _ _).mp v⟩
  · rintro ⟨m,hm,b,hb,x,y,z,u,v⟩
    exact ⟨m,hm,_,⟨b,hb,rfl⟩,(x,y,z),(interior _ _ hp _ _ _).mpr u,
      (interior _ _ (in_plane hb) _ _ _).mpr v⟩

theorem satisfies : law triangles := by
  constructor
  · ext U
    have h : draw (pos 0) zero = seed := by
      norm_num [draw,A,B,C,sign,pos,zero,seed]
    simp only [triangles,Set.mem_image,Set.mem_ofPred_eq,Growth.seed,Set.mem_singleton_iff]
    simp [h,eq_comm]
  · intro n U
    rw [candidates_real]
    constructor
    · rintro ⟨p,hp,rfl⟩
      have t := (geometric_rule n p).mp hp
      exact ⟨⟨p,t.1,rfl⟩,fun h => t.2 ((blocked_real _ _ (in_plane hp)).mp h)⟩
    · rintro ⟨⟨p,hp,rfl⟩,hb⟩
      have e : plane p := by
        obtain ⟨q,hq,d,hd,rfl⟩ := hp
        have hq' := in_plane hq
        have hd' := (step_bound _ _ hd).2
        simp only [plane,plus] at *
        omega
      exact ⟨p,(geometric_rule n p).mpr ⟨hp,fun h => hb ((blocked_real n p e).mpr h)⟩,rfl⟩

theorem unique {F : ℕ → Set Triangle} (h : law F) (n : ℕ) : F n = triangles n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact h.1.trans satisfies.1.symm
    | succ n =>
      ext U
      rw [h.2,satisfies.2,ih n (by omega)]
      apply and_congr_right
      intro _
      apply not_congr
      apply exists_congr
      intro m
      apply and_congr_right
      intro hm
      rw [ih m (by omega)]

theorem well_formed {F : ℕ → Set Triangle} (h : law F) (n : ℕ) :
    (F n).Finite ∧ ∀ T ∈ F n, Equilateral T := by
  rw [unique h n]
  constructor
  · exact (List.finite_toSet (process n).1).image _
  · rintro _ ⟨p,_,rfl⟩
    exact equilateral _ _

theorem card_eq {F : ℕ → Set Triangle} (h : law F) (n : ℕ) :
    ((F n).ncard : ℤ) = A261951.a n := by
  have e : {p | born n p} = ((process n).1.toFinset : Set P) := by
    ext p; simp [born]
  rw [unique h n,triangles,Set.ncard_image_of_injective _ (draw_injective _),e,Set.ncard_coe_finset]
  rfl

end Triangles
end

end OMA.S_oeis_a261951_c2

open OMA.S_oeis_a261951_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a261951_c2.main := by
  refine ⟨⟨Triangles.triangles, Triangles.satisfies, ?_⟩, ?_⟩
  · intro F h
    exact funext (Triangles.unique h)
  · intro F h
    refine ⟨Triangles.well_formed h, ?_⟩
    have heq : Triangles.count F = A261951.a := funext (Triangles.card_eq h)
    rw [heq]
    exact A261951.main

/-
Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
