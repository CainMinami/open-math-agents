import OMAStatements.S_oeis_a261956_c2

/-!
# A261956 的几何证明

本文件改编自 Lamb-Stephen 公开的 Lean 4 证明，按 Apache License 2.0 分发。
https://gist.github.com/Lamb-Stephen/1957421b5bf5403185c5be14065ae1a8
版本 35f446468f8c471d6cad6ad050bdc2187807143a 。保留原作对 A261954 平移论证
https://github.com/lefttosolve2/open-math-agents/issues/183779#issuecomment-7458854931
以及 @marcusbuffett 与 @Genbox 在 PR 54442 中的公式和幂级数计算的致谢。
本版将各模块合并，改用题面的实数几何过程，并在 realization 中证明它与各层
中心表相符。所有表格只在证明中出现，初始转移与一般转移都经过核验。
-/

namespace OMA.S_oeis_a261956_c2
namespace Growth

def sub (p q : P) : P := ⟨p.x-q.x,p.y-q.y,p.z-q.z⟩
def plane (p : P) := p.x+p.y+p.z = 0
def near (d : P) := -6 ≤ d.x ∧ d.x ≤ 6 ∧ -6 ≤ d.y ∧ d.y ≤ 6 ∧ -6 ≤ d.z ∧ d.z ≤ 6
def steps (n : Nat) : List P :=
  let t : Int := match n%4 with
    | 0 => 2
    | 1 => 3
    | 2 => -2
    | _ => -3
  [⟨2*t,-t,-t⟩,⟨-t,2*t,-t⟩,⟨-t,-t,2*t⟩]
/- d 为旧中心减去候选中心。下文的 collision_correct 证明此判定等价于两开三角形相交。 -/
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

set_option maxHeartbeats 10000000 in
theorem placements (n : ℕ) :
    let s : ℤ := if pos n then 1 else -1
    steps (n+1) = offsets (if (n+1)%2 = 1 then 3*s else -2*s) ∧
    pos (n+1) = (if (n+1)%2 = 1 then pos n else !(pos n)) := by
  have h : n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 := by omega
  rcases h with h|h|h|h
  · simp only [steps,pos,h,show (n+1)%4=1 by omega,show (n+1)%2=1 by omega]; decide
  · simp only [steps,pos,h,show (n+1)%4=2 by omega,show (n+1)%2=0 by omega]; decide
  · simp only [steps,pos,h,show (n+1)%4=3 by omega,show (n+1)%2=1 by omega]; decide
  · simp only [steps,pos,h,show (n+1)%4=0 by omega,show (n+1)%2=0 by omega]; decide

set_option maxHeartbeats 10000000 in
private theorem max_sum (p q : P) (hp : plane p) (hq : plane q) :
    hit true true (sub q p) = true ↔
      max p.x q.x + max p.y q.y + max p.z q.z < 6 := by
  simp only [plane] at hp hq
  simp [hit,sub,max_def]
  split_ifs <;> omega

set_option maxHeartbeats 10000000 in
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

set_option maxHeartbeats 10000000 in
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

set_option maxHeartbeats 10000000 in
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

def run (k c : Nat) (f : Int → P) := (List.range (k+c)).map fun (j : Nat) => f j
set_option maxHeartbeats 10000000 in
theorem mem_run {p k c f} : p ∈ run k c f ↔ ∃ j : Int, 0 ≤ j ∧ j < (k:Int)+c ∧ f j = p := by
  simp only [run,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨j,h,rfl⟩
    exact ⟨j,by omega,by omega,rfl⟩
  · rintro ⟨j,h,h',rfl⟩
    exact ⟨j.toNat,by omega,by rw [Int.toNat_of_nonneg h]⟩

/- Far 指定可用平移的区域。平移量为 (30,-30,0) 的排列或
±(30,-15,-15) 的排列。各不等式给局部邻域留出余量。 -/
def Far (p d : P) : Prop :=
  (d = ⟨30,-30,0⟩ ∧ p.x > 30 ∧ p.y < -30 ∧ p.x-p.z > 42 ∧ p.z-p.y > 42) ∨
  (d = ⟨30,0,-30⟩ ∧ p.x > 30 ∧ p.z < -30 ∧ p.x-p.y > 42 ∧ p.y-p.z > 42) ∨
  (d = ⟨-30,30,0⟩ ∧ p.y > 30 ∧ p.x < -30 ∧ p.y-p.z > 42 ∧ p.z-p.x > 42) ∨
  (d = ⟨0,30,-30⟩ ∧ p.y > 30 ∧ p.z < -30 ∧ p.y-p.x > 42 ∧ p.x-p.z > 42) ∨
  (d = ⟨-30,0,30⟩ ∧ p.z > 30 ∧ p.x < -30 ∧ p.z-p.y > 42 ∧ p.y-p.x > 42) ∨
  (d = ⟨0,-30,30⟩ ∧ p.z > 30 ∧ p.y < -30 ∧ p.z-p.x > 42 ∧ p.x-p.y > 42) ∨
  (d = ⟨30,-15,-15⟩ ∧ p.x > 58 ∧ p.y < -15 ∧ p.z < -15) ∨
  (d = ⟨-30,15,15⟩ ∧ p.x < -58 ∧ p.y > 15 ∧ p.z > 15) ∨
  (d = ⟨-15,30,-15⟩ ∧ p.y > 58 ∧ p.z < -15 ∧ p.x < -15) ∨
  (d = ⟨15,-30,15⟩ ∧ p.y < -58 ∧ p.z > 15 ∧ p.x > 15) ∨
  (d = ⟨-15,-15,30⟩ ∧ p.z > 58 ∧ p.x < -15 ∧ p.y < -15) ∨
  (d = ⟨15,15,-30⟩ ∧ p.z < -58 ∧ p.x > 15 ∧ p.y > 15)
def large (p : P) := p.x ≥ 111 ∨ p.y ≥ 111 ∨ p.z ≥ 111 ∨ p.x ≤ -111 ∨ p.y ≤ -111 ∨ p.z ≤ -111
def small (p : P) := -58 ≤ p.x ∧ p.x ≤ 58 ∧ -58 ≤ p.y ∧ p.y ≤ 58 ∧ -58 ≤ p.z ∧ p.z ≤ 58

/- 由等差点列描述每一层，先给出具体中心列表，再按平衡括号重排以证明无重复。 -/
def row0 (k : Nat) : List P :=
  run k 1 (fun j => ⟨-(30+30*(k:Int)),-(-6-15*j),-(6-30-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(6-30-30*(k:Int)+15*j),-(30+30*(k:Int)),-(-6-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-6-15*j),-(6-30-30*(k:Int)+15*j),-(30+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(30+30*(k:Int)),-(6-30-30*(k:Int)+15*j),-(-6-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-6-15*j),-(30+30*(k:Int)),-(6-30-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(6-30-30*(k:Int)+15*j),-(-6-15*j),-(30+30*(k:Int))⟩) ++
  run k 0 (fun j => ⟨-(30+30*(k:Int)),-(-15-15*j),-(15-30-30*(k:Int)+15*j)⟩) ++
  run k 0 (fun j => ⟨-(15-30-30*(k:Int)+15*j),-(30+30*(k:Int)),-(-15-15*j)⟩) ++
  run k 0 (fun j => ⟨-(-15-15*j),-(15-30-30*(k:Int)+15*j),-(30+30*(k:Int))⟩) ++
  run k 0 (fun j => ⟨-(30+30*(k:Int)),-(15-30-30*(k:Int)+15*j),-(-15-15*j)⟩) ++
  run k 0 (fun j => ⟨-(-15-15*j),-(30+30*(k:Int)),-(15-30-30*(k:Int)+15*j)⟩) ++
  run k 0 (fun j => ⟨-(15-30-30*(k:Int)+15*j),-(-15-15*j),-(30+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(21+30*(k:Int)),-(-6-15*j),-(6-21-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(6-21-30*(k:Int)+15*j),-(21+30*(k:Int)),-(-6-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-6-15*j),-(6-21-30*(k:Int)+15*j),-(21+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(21+30*(k:Int)),-(6-21-30*(k:Int)+15*j),-(-6-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-6-15*j),-(21+30*(k:Int)),-(6-21-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(6-21-30*(k:Int)+15*j),-(-6-15*j),-(21+30*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(30+30*(k:Int)),(-0-15*j),(0-30-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨(0-30-30*(k:Int)+15*j),(30+30*(k:Int)),(-0-15*j)⟩) ++
  run k 2 (fun j => ⟨(-0-15*j),(0-30-30*(k:Int)+15*j),(30+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(30+30*(k:Int)),(0-30-30*(k:Int)+15*j),(-0-15*j)⟩) ++
  run k 1 (fun j => ⟨(-0-15*j),(30+30*(k:Int)),(0-30-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨(0-30-30*(k:Int)+15*j),(-0-15*j),(30+30*(k:Int))⟩)
def row1 (k : Nat) : List P :=
  run k 1 (fun j => ⟨-(33+30*(k:Int)),-(-12-15*j),-(12-33-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(12-33-30*(k:Int)+15*j),-(33+30*(k:Int)),-(-12-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-12-15*j),-(12-33-30*(k:Int)+15*j),-(33+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(33+30*(k:Int)),-(12-33-30*(k:Int)+15*j),-(-12-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-12-15*j),-(33+30*(k:Int)),-(12-33-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(12-33-30*(k:Int)+15*j),-(-12-15*j),-(33+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(24+30*(k:Int)),-(-3-15*j),-(3-24-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(3-24-30*(k:Int)+15*j),-(24+30*(k:Int)),-(-3-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-3-15*j),-(3-24-30*(k:Int)+15*j),-(24+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(24+30*(k:Int)),-(3-24-30*(k:Int)+15*j),-(-3-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-3-15*j),-(24+30*(k:Int)),-(3-24-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(3-24-30*(k:Int)+15*j),-(-3-15*j),-(24+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(24+30*(k:Int)),-(-12-15*j),-(12-24-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(12-24-30*(k:Int)+15*j),-(24+30*(k:Int)),-(-12-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-12-15*j),-(12-24-30*(k:Int)+15*j),-(24+30*(k:Int))⟩) ++
  run k 0 (fun j => ⟨-(24+30*(k:Int)),-(12-24-30*(k:Int)+15*j),-(-12-15*j)⟩) ++
  run k 0 (fun j => ⟨-(-12-15*j),-(24+30*(k:Int)),-(12-24-30*(k:Int)+15*j)⟩) ++
  run k 0 (fun j => ⟨-(12-24-30*(k:Int)+15*j),-(-12-15*j),-(24+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(27+30*(k:Int)),(-3-15*j),(3-27-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨(3-27-30*(k:Int)+15*j),(27+30*(k:Int)),(-3-15*j)⟩) ++
  run k 1 (fun j => ⟨(-3-15*j),(3-27-30*(k:Int)+15*j),(27+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(27+30*(k:Int)),(3-27-30*(k:Int)+15*j),(-3-15*j)⟩) ++
  run k 1 (fun j => ⟨(-3-15*j),(27+30*(k:Int)),(3-27-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨(3-27-30*(k:Int)+15*j),(-3-15*j),(27+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(27+30*(k:Int)),(-9-15*j),(9-27-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨(9-27-30*(k:Int)+15*j),(27+30*(k:Int)),(-9-15*j)⟩) ++
  run k 1 (fun j => ⟨(-9-15*j),(9-27-30*(k:Int)+15*j),(27+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(27+30*(k:Int)),(9-27-30*(k:Int)+15*j),(-9-15*j)⟩) ++
  run k 1 (fun j => ⟨(-9-15*j),(27+30*(k:Int)),(9-27-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨(9-27-30*(k:Int)+15*j),(-9-15*j),(27+30*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(36+30*(k:Int)),(-3-15*j),(3-36-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨(3-36-30*(k:Int)+15*j),(36+30*(k:Int)),(-3-15*j)⟩) ++
  run k 2 (fun j => ⟨(-3-15*j),(3-36-30*(k:Int)+15*j),(36+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(36+30*(k:Int)),(3-36-30*(k:Int)+15*j),(-3-15*j)⟩) ++
  run k 1 (fun j => ⟨(-3-15*j),(36+30*(k:Int)),(3-36-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨(3-36-30*(k:Int)+15*j),(-3-15*j),(36+30*(k:Int))⟩)
def row2 (k : Nat) : List P :=
  run k 1 (fun j => ⟨-(37+30*(k:Int)),-(-14-15*j),-(14-37-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(14-37-30*(k:Int)+15*j),-(37+30*(k:Int)),-(-14-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-14-15*j),-(14-37-30*(k:Int)+15*j),-(37+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(37+30*(k:Int)),-(14-37-30*(k:Int)+15*j),-(-14-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-14-15*j),-(37+30*(k:Int)),-(14-37-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(14-37-30*(k:Int)+15*j),-(-14-15*j),-(37+30*(k:Int))⟩) ++
  run 0 1 (fun j => ⟨-(31+30*(k:Int)),-(-14-15*(k:Int)+j),-(14-31-15*(k:Int)-j)⟩) ++
  run 0 1 (fun j => ⟨-(14-31-15*(k:Int)-j),-(31+30*(k:Int)),-(-14-15*(k:Int)+j)⟩) ++
  run 0 1 (fun j => ⟨-(-14-15*(k:Int)+j),-(14-31-15*(k:Int)-j),-(31+30*(k:Int))⟩) ++
  run 0 1 (fun j => ⟨-(31+30*(k:Int)),-(-17-15*(k:Int)+j),-(17-31-15*(k:Int)-j)⟩) ++
  run 0 1 (fun j => ⟨-(17-31-15*(k:Int)-j),-(31+30*(k:Int)),-(-17-15*(k:Int)+j)⟩) ++
  run 0 1 (fun j => ⟨-(-17-15*(k:Int)+j),-(17-31-15*(k:Int)-j),-(31+30*(k:Int))⟩) ++
  run 0 1 (fun j => ⟨-(28+30*(k:Int)),-(-14-15*(k:Int)+j),-(14-28-15*(k:Int)-j)⟩) ++
  run 0 1 (fun j => ⟨-(14-28-15*(k:Int)-j),-(28+30*(k:Int)),-(-14-15*(k:Int)+j)⟩) ++
  run 0 1 (fun j => ⟨-(-14-15*(k:Int)+j),-(14-28-15*(k:Int)-j),-(28+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(29+30*(k:Int)),(-7-15*j),(7-29-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨(7-29-30*(k:Int)+15*j),(29+30*(k:Int)),(-7-15*j)⟩) ++
  run k 1 (fun j => ⟨(-7-15*j),(7-29-30*(k:Int)+15*j),(29+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(29+30*(k:Int)),(7-29-30*(k:Int)+15*j),(-7-15*j)⟩) ++
  run k 1 (fun j => ⟨(-7-15*j),(29+30*(k:Int)),(7-29-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨(7-29-30*(k:Int)+15*j),(-7-15*j),(29+30*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(38+30*(k:Int)),(-1-15*j),(1-38-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨(1-38-30*(k:Int)+15*j),(38+30*(k:Int)),(-1-15*j)⟩) ++
  run k 2 (fun j => ⟨(-1-15*j),(1-38-30*(k:Int)+15*j),(38+30*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(38+30*(k:Int)),(1-38-30*(k:Int)+15*j),(-1-15*j)⟩) ++
  run k 2 (fun j => ⟨(-1-15*j),(38+30*(k:Int)),(1-38-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨(1-38-30*(k:Int)+15*j),(-1-15*j),(38+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(38+30*(k:Int)),(-7-15*j),(7-38-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨(7-38-30*(k:Int)+15*j),(38+30*(k:Int)),(-7-15*j)⟩) ++
  run k 1 (fun j => ⟨(-7-15*j),(7-38-30*(k:Int)+15*j),(38+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(38+30*(k:Int)),(7-38-30*(k:Int)+15*j),(-7-15*j)⟩) ++
  run k 1 (fun j => ⟨(-7-15*j),(38+30*(k:Int)),(7-38-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨(7-38-30*(k:Int)+15*j),(-7-15*j),(38+30*(k:Int))⟩)
def row3 (k : Nat) : List P :=
  run k 2 (fun j => ⟨-(43+30*(k:Int)),-(-2-15*j),-(2-43-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨-(2-43-30*(k:Int)+15*j),-(43+30*(k:Int)),-(-2-15*j)⟩) ++
  run k 2 (fun j => ⟨-(-2-15*j),-(2-43-30*(k:Int)+15*j),-(43+30*(k:Int))⟩) ++
  run k 2 (fun j => ⟨-(43+30*(k:Int)),-(2-43-30*(k:Int)+15*j),-(-2-15*j)⟩) ++
  run k 2 (fun j => ⟨-(-2-15*j),-(43+30*(k:Int)),-(2-43-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨-(2-43-30*(k:Int)+15*j),-(-2-15*j),-(43+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(34+30*(k:Int)),-(-2-15*j),-(2-34-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(2-34-30*(k:Int)+15*j),-(34+30*(k:Int)),-(-2-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-2-15*j),-(2-34-30*(k:Int)+15*j),-(34+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(34+30*(k:Int)),-(2-34-30*(k:Int)+15*j),-(-2-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-2-15*j),-(34+30*(k:Int)),-(2-34-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(2-34-30*(k:Int)+15*j),-(-2-15*j),-(34+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(34+30*(k:Int)),-(-8-15*j),-(8-34-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(8-34-30*(k:Int)+15*j),-(34+30*(k:Int)),-(-8-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-8-15*j),-(8-34-30*(k:Int)+15*j),-(34+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(34+30*(k:Int)),-(8-34-30*(k:Int)+15*j),-(-8-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-8-15*j),-(34+30*(k:Int)),-(8-34-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(8-34-30*(k:Int)+15*j),-(-8-15*j),-(34+30*(k:Int))⟩) ++
  run 0 1 (fun j => ⟨-(28+30*(k:Int)),-(-8-15*(k:Int)+j),-(8-28-15*(k:Int)-j)⟩) ++
  run 0 1 (fun j => ⟨-(8-28-15*(k:Int)-j),-(28+30*(k:Int)),-(-8-15*(k:Int)+j)⟩) ++
  run 0 1 (fun j => ⟨-(-8-15*(k:Int)+j),-(8-28-15*(k:Int)-j),-(28+30*(k:Int))⟩) ++
  run 0 1 (fun j => ⟨-(28+30*(k:Int)),-(-20-15*(k:Int)+j),-(20-28-15*(k:Int)-j)⟩) ++
  run 0 1 (fun j => ⟨-(20-28-15*(k:Int)-j),-(28+30*(k:Int)),-(-20-15*(k:Int)+j)⟩) ++
  run 0 1 (fun j => ⟨-(-20-15*(k:Int)+j),-(20-28-15*(k:Int)-j),-(28+30*(k:Int))⟩) ++
  run 0 1 (fun j => ⟨-(25+30*(k:Int)),-(-8-15*(k:Int)+j),-(8-25-15*(k:Int)-j)⟩) ++
  run 0 1 (fun j => ⟨-(8-25-15*(k:Int)-j),-(25+30*(k:Int)),-(-8-15*(k:Int)+j)⟩) ++
  run 0 1 (fun j => ⟨-(-8-15*(k:Int)+j),-(8-25-15*(k:Int)-j),-(25+30*(k:Int))⟩) ++
  run 0 1 (fun j => ⟨-(25+30*(k:Int)),-(-17-15*(k:Int)+j),-(17-25-15*(k:Int)-j)⟩) ++
  run 0 1 (fun j => ⟨-(17-25-15*(k:Int)-j),-(25+30*(k:Int)),-(-17-15*(k:Int)+j)⟩) ++
  run 0 1 (fun j => ⟨-(-17-15*(k:Int)+j),-(17-25-15*(k:Int)-j),-(25+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(32+30*(k:Int)),(-4-15*j),(4-32-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨(4-32-30*(k:Int)+15*j),(32+30*(k:Int)),(-4-15*j)⟩) ++
  run k 1 (fun j => ⟨(-4-15*j),(4-32-30*(k:Int)+15*j),(32+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(32+30*(k:Int)),(4-32-30*(k:Int)+15*j),(-4-15*j)⟩) ++
  run k 1 (fun j => ⟨(-4-15*j),(32+30*(k:Int)),(4-32-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨(4-32-30*(k:Int)+15*j),(-4-15*j),(32+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(32+30*(k:Int)),(-13-15*j),(13-32-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨(13-32-30*(k:Int)+15*j),(32+30*(k:Int)),(-13-15*j)⟩) ++
  run k 1 (fun j => ⟨(-13-15*j),(13-32-30*(k:Int)+15*j),(32+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(32+30*(k:Int)),(13-32-30*(k:Int)+15*j),(-13-15*j)⟩) ++
  run k 1 (fun j => ⟨(-13-15*j),(32+30*(k:Int)),(13-32-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨(13-32-30*(k:Int)+15*j),(-13-15*j),(32+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(41+30*(k:Int)),(-13-15*j),(13-41-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨(13-41-30*(k:Int)+15*j),(41+30*(k:Int)),(-13-15*j)⟩) ++
  run k 1 (fun j => ⟨(-13-15*j),(13-41-30*(k:Int)+15*j),(41+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(41+30*(k:Int)),(13-41-30*(k:Int)+15*j),(-13-15*j)⟩) ++
  run k 1 (fun j => ⟨(-13-15*j),(41+30*(k:Int)),(13-41-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨(13-41-30*(k:Int)+15*j),(-13-15*j),(41+30*(k:Int))⟩)
def row4 (k : Nat) : List P :=
  run k 2 (fun j => ⟨-(45+30*(k:Int)),-(-6-15*j),-(6-45-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨-(6-45-30*(k:Int)+15*j),-(45+30*(k:Int)),-(-6-15*j)⟩) ++
  run k 2 (fun j => ⟨-(-6-15*j),-(6-45-30*(k:Int)+15*j),-(45+30*(k:Int))⟩) ++
  run k 2 (fun j => ⟨-(45+30*(k:Int)),-(6-45-30*(k:Int)+15*j),-(-6-15*j)⟩) ++
  run k 2 (fun j => ⟨-(-6-15*j),-(45+30*(k:Int)),-(6-45-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨-(6-45-30*(k:Int)+15*j),-(-6-15*j),-(45+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(45+30*(k:Int)),-(-15-15*j),-(15-45-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(15-45-30*(k:Int)+15*j),-(45+30*(k:Int)),-(-15-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-15-15*j),-(15-45-30*(k:Int)+15*j),-(45+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(45+30*(k:Int)),-(15-45-30*(k:Int)+15*j),-(-15-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-15-15*j),-(45+30*(k:Int)),-(15-45-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(15-45-30*(k:Int)+15*j),-(-15-15*j),-(45+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(36+30*(k:Int)),-(-6-15*j),-(6-36-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(6-36-30*(k:Int)+15*j),-(36+30*(k:Int)),-(-6-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-6-15*j),-(6-36-30*(k:Int)+15*j),-(36+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(36+30*(k:Int)),-(6-36-30*(k:Int)+15*j),-(-6-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-6-15*j),-(36+30*(k:Int)),-(6-36-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(6-36-30*(k:Int)+15*j),-(-6-15*j),-(36+30*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(45+30*(k:Int)),(-0-15*j),(0-45-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨(0-45-30*(k:Int)+15*j),(45+30*(k:Int)),(-0-15*j)⟩) ++
  run k 2 (fun j => ⟨(-0-15*j),(0-45-30*(k:Int)+15*j),(45+30*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(45+30*(k:Int)),(0-45-30*(k:Int)+15*j),(-0-15*j)⟩) ++
  run k 2 (fun j => ⟨(-0-15*j),(45+30*(k:Int)),(0-45-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨(0-45-30*(k:Int)+15*j),(-0-15*j),(45+30*(k:Int))⟩)
def row5 (k : Nat) : List P :=
  run k 1 (fun j => ⟨-(48+30*(k:Int)),-(-12-15*j),-(12-48-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(12-48-30*(k:Int)+15*j),-(48+30*(k:Int)),-(-12-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-12-15*j),-(12-48-30*(k:Int)+15*j),-(48+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(48+30*(k:Int)),-(12-48-30*(k:Int)+15*j),-(-12-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-12-15*j),-(48+30*(k:Int)),-(12-48-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(12-48-30*(k:Int)+15*j),-(-12-15*j),-(48+30*(k:Int))⟩) ++
  run k 2 (fun j => ⟨-(39+30*(k:Int)),-(-3-15*j),-(3-39-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨-(3-39-30*(k:Int)+15*j),-(39+30*(k:Int)),-(-3-15*j)⟩) ++
  run k 2 (fun j => ⟨-(-3-15*j),-(3-39-30*(k:Int)+15*j),-(39+30*(k:Int))⟩) ++
  run k 2 (fun j => ⟨-(39+30*(k:Int)),-(3-39-30*(k:Int)+15*j),-(-3-15*j)⟩) ++
  run k 2 (fun j => ⟨-(-3-15*j),-(39+30*(k:Int)),-(3-39-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨-(3-39-30*(k:Int)+15*j),-(-3-15*j),-(39+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(39+30*(k:Int)),-(-12-15*j),-(12-39-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(12-39-30*(k:Int)+15*j),-(39+30*(k:Int)),-(-12-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-12-15*j),-(12-39-30*(k:Int)+15*j),-(39+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(39+30*(k:Int)),-(12-39-30*(k:Int)+15*j),-(-12-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-12-15*j),-(39+30*(k:Int)),-(12-39-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(12-39-30*(k:Int)+15*j),-(-12-15*j),-(39+30*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(42+30*(k:Int)),(-3-15*j),(3-42-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨(3-42-30*(k:Int)+15*j),(42+30*(k:Int)),(-3-15*j)⟩) ++
  run k 2 (fun j => ⟨(-3-15*j),(3-42-30*(k:Int)+15*j),(42+30*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(42+30*(k:Int)),(3-42-30*(k:Int)+15*j),(-3-15*j)⟩) ++
  run k 2 (fun j => ⟨(-3-15*j),(42+30*(k:Int)),(3-42-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨(3-42-30*(k:Int)+15*j),(-3-15*j),(42+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(42+30*(k:Int)),(-9-15*j),(9-42-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨(9-42-30*(k:Int)+15*j),(42+30*(k:Int)),(-9-15*j)⟩) ++
  run k 1 (fun j => ⟨(-9-15*j),(9-42-30*(k:Int)+15*j),(42+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(42+30*(k:Int)),(9-42-30*(k:Int)+15*j),(-9-15*j)⟩) ++
  run k 1 (fun j => ⟨(-9-15*j),(42+30*(k:Int)),(9-42-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨(9-42-30*(k:Int)+15*j),(-9-15*j),(42+30*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(51+30*(k:Int)),(-3-15*j),(3-51-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨(3-51-30*(k:Int)+15*j),(51+30*(k:Int)),(-3-15*j)⟩) ++
  run k 2 (fun j => ⟨(-3-15*j),(3-51-30*(k:Int)+15*j),(51+30*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(51+30*(k:Int)),(3-51-30*(k:Int)+15*j),(-3-15*j)⟩) ++
  run k 2 (fun j => ⟨(-3-15*j),(51+30*(k:Int)),(3-51-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨(3-51-30*(k:Int)+15*j),(-3-15*j),(51+30*(k:Int))⟩)
def row6 (k : Nat) : List P :=
  run k 1 (fun j => ⟨-(52+30*(k:Int)),-(-14-15*j),-(14-52-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(14-52-30*(k:Int)+15*j),-(52+30*(k:Int)),-(-14-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-14-15*j),-(14-52-30*(k:Int)+15*j),-(52+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(52+30*(k:Int)),-(14-52-30*(k:Int)+15*j),-(-14-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-14-15*j),-(52+30*(k:Int)),-(14-52-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(14-52-30*(k:Int)+15*j),-(-14-15*j),-(52+30*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(44+30*(k:Int)),(-7-15*j),(7-44-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨(7-44-30*(k:Int)+15*j),(44+30*(k:Int)),(-7-15*j)⟩) ++
  run k 2 (fun j => ⟨(-7-15*j),(7-44-30*(k:Int)+15*j),(44+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(44+30*(k:Int)),(7-44-30*(k:Int)+15*j),(-7-15*j)⟩) ++
  run k 1 (fun j => ⟨(-7-15*j),(44+30*(k:Int)),(7-44-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨(7-44-30*(k:Int)+15*j),(-7-15*j),(44+30*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(53+30*(k:Int)),(-1-15*j),(1-53-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨(1-53-30*(k:Int)+15*j),(53+30*(k:Int)),(-1-15*j)⟩) ++
  run k 2 (fun j => ⟨(-1-15*j),(1-53-30*(k:Int)+15*j),(53+30*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(53+30*(k:Int)),(1-53-30*(k:Int)+15*j),(-1-15*j)⟩) ++
  run k 2 (fun j => ⟨(-1-15*j),(53+30*(k:Int)),(1-53-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨(1-53-30*(k:Int)+15*j),(-1-15*j),(53+30*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(53+30*(k:Int)),(-7-15*j),(7-53-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨(7-53-30*(k:Int)+15*j),(53+30*(k:Int)),(-7-15*j)⟩) ++
  run k 2 (fun j => ⟨(-7-15*j),(7-53-30*(k:Int)+15*j),(53+30*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(53+30*(k:Int)),(7-53-30*(k:Int)+15*j),(-7-15*j)⟩) ++
  run k 2 (fun j => ⟨(-7-15*j),(53+30*(k:Int)),(7-53-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨(7-53-30*(k:Int)+15*j),(-7-15*j),(53+30*(k:Int))⟩)
def row7 (k : Nat) : List P :=
  run k 2 (fun j => ⟨-(58+30*(k:Int)),-(-2-15*j),-(2-58-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨-(2-58-30*(k:Int)+15*j),-(58+30*(k:Int)),-(-2-15*j)⟩) ++
  run k 2 (fun j => ⟨-(-2-15*j),-(2-58-30*(k:Int)+15*j),-(58+30*(k:Int))⟩) ++
  run k 2 (fun j => ⟨-(58+30*(k:Int)),-(2-58-30*(k:Int)+15*j),-(-2-15*j)⟩) ++
  run k 2 (fun j => ⟨-(-2-15*j),-(58+30*(k:Int)),-(2-58-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨-(2-58-30*(k:Int)+15*j),-(-2-15*j),-(58+30*(k:Int))⟩) ++
  run k 2 (fun j => ⟨-(49+30*(k:Int)),-(-2-15*j),-(2-49-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨-(2-49-30*(k:Int)+15*j),-(49+30*(k:Int)),-(-2-15*j)⟩) ++
  run k 2 (fun j => ⟨-(-2-15*j),-(2-49-30*(k:Int)+15*j),-(49+30*(k:Int))⟩) ++
  run k 2 (fun j => ⟨-(49+30*(k:Int)),-(2-49-30*(k:Int)+15*j),-(-2-15*j)⟩) ++
  run k 2 (fun j => ⟨-(-2-15*j),-(49+30*(k:Int)),-(2-49-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨-(2-49-30*(k:Int)+15*j),-(-2-15*j),-(49+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(49+30*(k:Int)),-(-8-15*j),-(8-49-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(8-49-30*(k:Int)+15*j),-(49+30*(k:Int)),-(-8-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-8-15*j),-(8-49-30*(k:Int)+15*j),-(49+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(49+30*(k:Int)),-(8-49-30*(k:Int)+15*j),-(-8-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-8-15*j),-(49+30*(k:Int)),-(8-49-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(8-49-30*(k:Int)+15*j),-(-8-15*j),-(49+30*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(47+30*(k:Int)),(-4-15*j),(4-47-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨(4-47-30*(k:Int)+15*j),(47+30*(k:Int)),(-4-15*j)⟩) ++
  run k 2 (fun j => ⟨(-4-15*j),(4-47-30*(k:Int)+15*j),(47+30*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(47+30*(k:Int)),(4-47-30*(k:Int)+15*j),(-4-15*j)⟩) ++
  run k 2 (fun j => ⟨(-4-15*j),(47+30*(k:Int)),(4-47-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨(4-47-30*(k:Int)+15*j),(-4-15*j),(47+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(47+30*(k:Int)),(-13-15*j),(13-47-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨(13-47-30*(k:Int)+15*j),(47+30*(k:Int)),(-13-15*j)⟩) ++
  run k 1 (fun j => ⟨(-13-15*j),(13-47-30*(k:Int)+15*j),(47+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(47+30*(k:Int)),(13-47-30*(k:Int)+15*j),(-13-15*j)⟩) ++
  run k 1 (fun j => ⟨(-13-15*j),(47+30*(k:Int)),(13-47-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨(13-47-30*(k:Int)+15*j),(-13-15*j),(47+30*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(56+30*(k:Int)),(-13-15*j),(13-56-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨(13-56-30*(k:Int)+15*j),(56+30*(k:Int)),(-13-15*j)⟩) ++
  run k 2 (fun j => ⟨(-13-15*j),(13-56-30*(k:Int)+15*j),(56+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(56+30*(k:Int)),(13-56-30*(k:Int)+15*j),(-13-15*j)⟩) ++
  run k 1 (fun j => ⟨(-13-15*j),(56+30*(k:Int)),(13-56-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨(13-56-30*(k:Int)+15*j),(-13-15*j),(56+30*(k:Int))⟩)
/- 从第 8 代起，把 n 写成 8 + 8k + r。row r 给出中心的猜测集合。
Valid n 要求从第 n 层提出并过滤候选后，所得集合恰等于第 n+1 层。 -/
def layer (n : Nat) : List P :=
  match n with
  | 0 => [⟨0,0,0⟩]
  | 1 => [⟨-3,-3,6⟩, ⟨-3,6,-3⟩, ⟨6,-3,-3⟩]
  | 2 => [⟨-7,-1,8⟩, ⟨-7,8,-1⟩, ⟨-1,-7,8⟩, ⟨-1,8,-7⟩, ⟨8,-7,-1⟩, ⟨8,-1,-7⟩]
  | 3 => [⟨-13,2,11⟩, ⟨-13,11,2⟩, ⟨-4,2,2⟩, ⟨2,-13,11⟩, ⟨2,-4,2⟩, ⟨2,2,-4⟩, ⟨2,11,-13⟩, ⟨11,-13,2⟩, ⟨11,2,-13⟩]
  | 4 => [⟨-15,0,15⟩, ⟨-15,6,9⟩, ⟨-15,9,6⟩, ⟨-15,15,0⟩, ⟨0,-15,15⟩, ⟨0,15,-15⟩, ⟨6,-15,9⟩, ⟨6,9,-15⟩, ⟨9,-15,6⟩, ⟨9,6,-15⟩, ⟨15,-15,0⟩, ⟨15,0,-15⟩]
  | 5 => [⟨-18,-3,21⟩, ⟨-18,21,-3⟩, ⟨-9,-3,12⟩, ⟨-9,3,6⟩, ⟨-9,6,3⟩, ⟨-9,12,-3⟩, ⟨-3,-18,21⟩, ⟨-3,-9,12⟩, ⟨-3,12,-9⟩, ⟨-3,21,-18⟩, ⟨3,-9,6⟩, ⟨3,6,-9⟩, ⟨6,-9,3⟩, ⟨6,3,-9⟩, ⟨12,-9,-3⟩, ⟨12,-3,-9⟩, ⟨21,-18,-3⟩, ⟨21,-3,-18⟩]
  | 6 => [⟨-22,-1,23⟩, ⟨-22,23,-1⟩, ⟨-16,-7,23⟩, ⟨-16,23,-7⟩, ⟨-7,-16,23⟩, ⟨-7,-7,14⟩, ⟨-7,14,-7⟩, ⟨-7,23,-16⟩, ⟨-1,-22,23⟩, ⟨-1,23,-22⟩, ⟨14,-7,-7⟩, ⟨23,-22,-1⟩, ⟨23,-16,-7⟩, ⟨23,-7,-16⟩, ⟨23,-1,-22⟩]
  | 7 => [⟨-28,2,26⟩, ⟨-28,26,2⟩, ⟨-19,2,17⟩, ⟨-19,17,2⟩, ⟨-13,-13,26⟩, ⟨-13,-4,17⟩, ⟨-13,17,-4⟩, ⟨-13,26,-13⟩, ⟨-4,-13,17⟩, ⟨-4,17,-13⟩, ⟨2,-28,26⟩, ⟨2,-19,17⟩, ⟨2,17,-19⟩, ⟨2,26,-28⟩, ⟨17,-19,2⟩, ⟨17,-13,-4⟩, ⟨17,-4,-13⟩, ⟨17,2,-19⟩, ⟨26,-28,2⟩, ⟨26,-13,-13⟩, ⟨26,2,-28⟩]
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

def bal0 (k : Nat) : List P :=
  ((((run k 1 (fun j => ⟨-(30+30*(k:Int)),-(-6-15*j),-(6-30-30*(k:Int)+15*j)⟩) ++
  (run k 1 (fun j => ⟨-(6-30-30*(k:Int)+15*j),-(30+30*(k:Int)),-(-6-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-6-15*j),-(6-30-30*(k:Int)+15*j),-(30+30*(k:Int))⟩))) ++
  (run k 1 (fun j => ⟨-(30+30*(k:Int)),-(6-30-30*(k:Int)+15*j),-(-6-15*j)⟩) ++
  (run k 1 (fun j => ⟨-(-6-15*j),-(30+30*(k:Int)),-(6-30-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(6-30-30*(k:Int)+15*j),-(-6-15*j),-(30+30*(k:Int))⟩)))) ++
  ((run k 0 (fun j => ⟨-(30+30*(k:Int)),-(-15-15*j),-(15-30-30*(k:Int)+15*j)⟩) ++
  (run k 0 (fun j => ⟨-(15-30-30*(k:Int)+15*j),-(30+30*(k:Int)),-(-15-15*j)⟩) ++
  run k 0 (fun j => ⟨-(-15-15*j),-(15-30-30*(k:Int)+15*j),-(30+30*(k:Int))⟩))) ++
  (run k 0 (fun j => ⟨-(30+30*(k:Int)),-(15-30-30*(k:Int)+15*j),-(-15-15*j)⟩) ++
  (run k 0 (fun j => ⟨-(-15-15*j),-(30+30*(k:Int)),-(15-30-30*(k:Int)+15*j)⟩) ++
  run k 0 (fun j => ⟨-(15-30-30*(k:Int)+15*j),-(-15-15*j),-(30+30*(k:Int))⟩))))) ++
  (((run k 1 (fun j => ⟨-(21+30*(k:Int)),-(-6-15*j),-(6-21-30*(k:Int)+15*j)⟩) ++
  (run k 1 (fun j => ⟨-(6-21-30*(k:Int)+15*j),-(21+30*(k:Int)),-(-6-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-6-15*j),-(6-21-30*(k:Int)+15*j),-(21+30*(k:Int))⟩))) ++
  (run k 1 (fun j => ⟨-(21+30*(k:Int)),-(6-21-30*(k:Int)+15*j),-(-6-15*j)⟩) ++
  (run k 1 (fun j => ⟨-(-6-15*j),-(21+30*(k:Int)),-(6-21-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(6-21-30*(k:Int)+15*j),-(-6-15*j),-(21+30*(k:Int))⟩)))) ++
  ((run k 2 (fun j => ⟨(30+30*(k:Int)),(-0-15*j),(0-30-30*(k:Int)+15*j)⟩) ++
  (run k 2 (fun j => ⟨(0-30-30*(k:Int)+15*j),(30+30*(k:Int)),(-0-15*j)⟩) ++
  run k 2 (fun j => ⟨(-0-15*j),(0-30-30*(k:Int)+15*j),(30+30*(k:Int))⟩))) ++
  (run k 1 (fun j => ⟨(30+30*(k:Int)),(0-30-30*(k:Int)+15*j),(-0-15*j)⟩) ++
  (run k 1 (fun j => ⟨(-0-15*j),(30+30*(k:Int)),(0-30-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨(0-30-30*(k:Int)+15*j),(-0-15*j),(30+30*(k:Int))⟩))))))
def bal1 (k : Nat) : List P :=
  (((((run k 1 (fun j => ⟨-(33+30*(k:Int)),-(-12-15*j),-(12-33-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(12-33-30*(k:Int)+15*j),-(33+30*(k:Int)),-(-12-15*j)⟩)) ++
  (run k 1 (fun j => ⟨-(-12-15*j),-(12-33-30*(k:Int)+15*j),-(33+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(33+30*(k:Int)),-(12-33-30*(k:Int)+15*j),-(-12-15*j)⟩))) ++
  ((run k 1 (fun j => ⟨-(-12-15*j),-(33+30*(k:Int)),-(12-33-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(12-33-30*(k:Int)+15*j),-(-12-15*j),-(33+30*(k:Int))⟩)) ++
  (run k 1 (fun j => ⟨-(24+30*(k:Int)),-(-3-15*j),-(3-24-30*(k:Int)+15*j)⟩) ++
  (run k 1 (fun j => ⟨-(3-24-30*(k:Int)+15*j),-(24+30*(k:Int)),-(-3-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-3-15*j),-(3-24-30*(k:Int)+15*j),-(24+30*(k:Int))⟩))))) ++
  (((run k 1 (fun j => ⟨-(24+30*(k:Int)),-(3-24-30*(k:Int)+15*j),-(-3-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-3-15*j),-(24+30*(k:Int)),-(3-24-30*(k:Int)+15*j)⟩)) ++
  (run k 1 (fun j => ⟨-(3-24-30*(k:Int)+15*j),-(-3-15*j),-(24+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(24+30*(k:Int)),-(-12-15*j),-(12-24-30*(k:Int)+15*j)⟩))) ++
  ((run k 1 (fun j => ⟨-(12-24-30*(k:Int)+15*j),-(24+30*(k:Int)),-(-12-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-12-15*j),-(12-24-30*(k:Int)+15*j),-(24+30*(k:Int))⟩)) ++
  (run k 0 (fun j => ⟨-(24+30*(k:Int)),-(12-24-30*(k:Int)+15*j),-(-12-15*j)⟩) ++
  (run k 0 (fun j => ⟨-(-12-15*j),-(24+30*(k:Int)),-(12-24-30*(k:Int)+15*j)⟩) ++
  run k 0 (fun j => ⟨-(12-24-30*(k:Int)+15*j),-(-12-15*j),-(24+30*(k:Int))⟩)))))) ++
  ((((run k 1 (fun j => ⟨(27+30*(k:Int)),(-3-15*j),(3-27-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨(3-27-30*(k:Int)+15*j),(27+30*(k:Int)),(-3-15*j)⟩)) ++
  (run k 1 (fun j => ⟨(-3-15*j),(3-27-30*(k:Int)+15*j),(27+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(27+30*(k:Int)),(3-27-30*(k:Int)+15*j),(-3-15*j)⟩))) ++
  ((run k 1 (fun j => ⟨(-3-15*j),(27+30*(k:Int)),(3-27-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨(3-27-30*(k:Int)+15*j),(-3-15*j),(27+30*(k:Int))⟩)) ++
  (run k 1 (fun j => ⟨(27+30*(k:Int)),(-9-15*j),(9-27-30*(k:Int)+15*j)⟩) ++
  (run k 1 (fun j => ⟨(9-27-30*(k:Int)+15*j),(27+30*(k:Int)),(-9-15*j)⟩) ++
  run k 1 (fun j => ⟨(-9-15*j),(9-27-30*(k:Int)+15*j),(27+30*(k:Int))⟩))))) ++
  (((run k 1 (fun j => ⟨(27+30*(k:Int)),(9-27-30*(k:Int)+15*j),(-9-15*j)⟩) ++
  run k 1 (fun j => ⟨(-9-15*j),(27+30*(k:Int)),(9-27-30*(k:Int)+15*j)⟩)) ++
  (run k 1 (fun j => ⟨(9-27-30*(k:Int)+15*j),(-9-15*j),(27+30*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(36+30*(k:Int)),(-3-15*j),(3-36-30*(k:Int)+15*j)⟩))) ++
  ((run k 2 (fun j => ⟨(3-36-30*(k:Int)+15*j),(36+30*(k:Int)),(-3-15*j)⟩) ++
  run k 2 (fun j => ⟨(-3-15*j),(3-36-30*(k:Int)+15*j),(36+30*(k:Int))⟩)) ++
  (run k 1 (fun j => ⟨(36+30*(k:Int)),(3-36-30*(k:Int)+15*j),(-3-15*j)⟩) ++
  (run k 1 (fun j => ⟨(-3-15*j),(36+30*(k:Int)),(3-36-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨(3-36-30*(k:Int)+15*j),(-3-15*j),(36+30*(k:Int))⟩)))))))
def bal2 (k : Nat) : List P :=
  (((((run k 1 (fun j => ⟨-(37+30*(k:Int)),-(-14-15*j),-(14-37-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(14-37-30*(k:Int)+15*j),-(37+30*(k:Int)),-(-14-15*j)⟩)) ++
  (run k 1 (fun j => ⟨-(-14-15*j),-(14-37-30*(k:Int)+15*j),-(37+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(37+30*(k:Int)),-(14-37-30*(k:Int)+15*j),-(-14-15*j)⟩))) ++
  ((run k 1 (fun j => ⟨-(-14-15*j),-(37+30*(k:Int)),-(14-37-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(14-37-30*(k:Int)+15*j),-(-14-15*j),-(37+30*(k:Int))⟩)) ++
  (run 0 1 (fun j => ⟨-(31+30*(k:Int)),-(-14-15*(k:Int)+j),-(14-31-15*(k:Int)-j)⟩) ++
  run 0 1 (fun j => ⟨-(14-31-15*(k:Int)-j),-(31+30*(k:Int)),-(-14-15*(k:Int)+j)⟩)))) ++
  (((run 0 1 (fun j => ⟨-(-14-15*(k:Int)+j),-(14-31-15*(k:Int)-j),-(31+30*(k:Int))⟩) ++
  run 0 1 (fun j => ⟨-(31+30*(k:Int)),-(-17-15*(k:Int)+j),-(17-31-15*(k:Int)-j)⟩)) ++
  (run 0 1 (fun j => ⟨-(17-31-15*(k:Int)-j),-(31+30*(k:Int)),-(-17-15*(k:Int)+j)⟩) ++
  run 0 1 (fun j => ⟨-(-17-15*(k:Int)+j),-(17-31-15*(k:Int)-j),-(31+30*(k:Int))⟩))) ++
  ((run 0 1 (fun j => ⟨-(28+30*(k:Int)),-(-14-15*(k:Int)+j),-(14-28-15*(k:Int)-j)⟩) ++
  run 0 1 (fun j => ⟨-(14-28-15*(k:Int)-j),-(28+30*(k:Int)),-(-14-15*(k:Int)+j)⟩)) ++
  (run 0 1 (fun j => ⟨-(-14-15*(k:Int)+j),-(14-28-15*(k:Int)-j),-(28+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(29+30*(k:Int)),(-7-15*j),(7-29-30*(k:Int)+15*j)⟩))))) ++
  ((((run k 1 (fun j => ⟨(7-29-30*(k:Int)+15*j),(29+30*(k:Int)),(-7-15*j)⟩) ++
  run k 1 (fun j => ⟨(-7-15*j),(7-29-30*(k:Int)+15*j),(29+30*(k:Int))⟩)) ++
  (run k 1 (fun j => ⟨(29+30*(k:Int)),(7-29-30*(k:Int)+15*j),(-7-15*j)⟩) ++
  run k 1 (fun j => ⟨(-7-15*j),(29+30*(k:Int)),(7-29-30*(k:Int)+15*j)⟩))) ++
  ((run k 1 (fun j => ⟨(7-29-30*(k:Int)+15*j),(-7-15*j),(29+30*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(38+30*(k:Int)),(-1-15*j),(1-38-30*(k:Int)+15*j)⟩)) ++
  (run k 2 (fun j => ⟨(1-38-30*(k:Int)+15*j),(38+30*(k:Int)),(-1-15*j)⟩) ++
  run k 2 (fun j => ⟨(-1-15*j),(1-38-30*(k:Int)+15*j),(38+30*(k:Int))⟩)))) ++
  (((run k 2 (fun j => ⟨(38+30*(k:Int)),(1-38-30*(k:Int)+15*j),(-1-15*j)⟩) ++
  run k 2 (fun j => ⟨(-1-15*j),(38+30*(k:Int)),(1-38-30*(k:Int)+15*j)⟩)) ++
  (run k 2 (fun j => ⟨(1-38-30*(k:Int)+15*j),(-1-15*j),(38+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨(38+30*(k:Int)),(-7-15*j),(7-38-30*(k:Int)+15*j)⟩))) ++
  ((run k 1 (fun j => ⟨(7-38-30*(k:Int)+15*j),(38+30*(k:Int)),(-7-15*j)⟩) ++
  run k 1 (fun j => ⟨(-7-15*j),(7-38-30*(k:Int)+15*j),(38+30*(k:Int))⟩)) ++
  (run k 1 (fun j => ⟨(38+30*(k:Int)),(7-38-30*(k:Int)+15*j),(-7-15*j)⟩) ++
  (run k 1 (fun j => ⟨(-7-15*j),(38+30*(k:Int)),(7-38-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨(7-38-30*(k:Int)+15*j),(-7-15*j),(38+30*(k:Int))⟩)))))))
def bal3 (k : Nat) : List P :=
  (((((run k 2 (fun j => ⟨-(43+30*(k:Int)),-(-2-15*j),-(2-43-30*(k:Int)+15*j)⟩) ++
  (run k 2 (fun j => ⟨-(2-43-30*(k:Int)+15*j),-(43+30*(k:Int)),-(-2-15*j)⟩) ++
  run k 2 (fun j => ⟨-(-2-15*j),-(2-43-30*(k:Int)+15*j),-(43+30*(k:Int))⟩))) ++
  (run k 2 (fun j => ⟨-(43+30*(k:Int)),-(2-43-30*(k:Int)+15*j),-(-2-15*j)⟩) ++
  (run k 2 (fun j => ⟨-(-2-15*j),-(43+30*(k:Int)),-(2-43-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨-(2-43-30*(k:Int)+15*j),-(-2-15*j),-(43+30*(k:Int))⟩)))) ++
  ((run k 1 (fun j => ⟨-(34+30*(k:Int)),-(-2-15*j),-(2-34-30*(k:Int)+15*j)⟩) ++
  (run k 1 (fun j => ⟨-(2-34-30*(k:Int)+15*j),-(34+30*(k:Int)),-(-2-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-2-15*j),-(2-34-30*(k:Int)+15*j),-(34+30*(k:Int))⟩))) ++
  (run k 1 (fun j => ⟨-(34+30*(k:Int)),-(2-34-30*(k:Int)+15*j),-(-2-15*j)⟩) ++
  (run k 1 (fun j => ⟨-(-2-15*j),-(34+30*(k:Int)),-(2-34-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(2-34-30*(k:Int)+15*j),-(-2-15*j),-(34+30*(k:Int))⟩))))) ++
  (((run k 1 (fun j => ⟨-(34+30*(k:Int)),-(-8-15*j),-(8-34-30*(k:Int)+15*j)⟩) ++
  (run k 1 (fun j => ⟨-(8-34-30*(k:Int)+15*j),-(34+30*(k:Int)),-(-8-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-8-15*j),-(8-34-30*(k:Int)+15*j),-(34+30*(k:Int))⟩))) ++
  (run k 1 (fun j => ⟨-(34+30*(k:Int)),-(8-34-30*(k:Int)+15*j),-(-8-15*j)⟩) ++
  (run k 1 (fun j => ⟨-(-8-15*j),-(34+30*(k:Int)),-(8-34-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(8-34-30*(k:Int)+15*j),-(-8-15*j),-(34+30*(k:Int))⟩)))) ++
  ((run 0 1 (fun j => ⟨-(28+30*(k:Int)),-(-8-15*(k:Int)+j),-(8-28-15*(k:Int)-j)⟩) ++
  (run 0 1 (fun j => ⟨-(8-28-15*(k:Int)-j),-(28+30*(k:Int)),-(-8-15*(k:Int)+j)⟩) ++
  run 0 1 (fun j => ⟨-(-8-15*(k:Int)+j),-(8-28-15*(k:Int)-j),-(28+30*(k:Int))⟩))) ++
  (run 0 1 (fun j => ⟨-(28+30*(k:Int)),-(-20-15*(k:Int)+j),-(20-28-15*(k:Int)-j)⟩) ++
  (run 0 1 (fun j => ⟨-(20-28-15*(k:Int)-j),-(28+30*(k:Int)),-(-20-15*(k:Int)+j)⟩) ++
  run 0 1 (fun j => ⟨-(-20-15*(k:Int)+j),-(20-28-15*(k:Int)-j),-(28+30*(k:Int))⟩)))))) ++
  ((((run 0 1 (fun j => ⟨-(25+30*(k:Int)),-(-8-15*(k:Int)+j),-(8-25-15*(k:Int)-j)⟩) ++
  (run 0 1 (fun j => ⟨-(8-25-15*(k:Int)-j),-(25+30*(k:Int)),-(-8-15*(k:Int)+j)⟩) ++
  run 0 1 (fun j => ⟨-(-8-15*(k:Int)+j),-(8-25-15*(k:Int)-j),-(25+30*(k:Int))⟩))) ++
  (run 0 1 (fun j => ⟨-(25+30*(k:Int)),-(-17-15*(k:Int)+j),-(17-25-15*(k:Int)-j)⟩) ++
  (run 0 1 (fun j => ⟨-(17-25-15*(k:Int)-j),-(25+30*(k:Int)),-(-17-15*(k:Int)+j)⟩) ++
  run 0 1 (fun j => ⟨-(-17-15*(k:Int)+j),-(17-25-15*(k:Int)-j),-(25+30*(k:Int))⟩)))) ++
  ((run k 1 (fun j => ⟨(32+30*(k:Int)),(-4-15*j),(4-32-30*(k:Int)+15*j)⟩) ++
  (run k 1 (fun j => ⟨(4-32-30*(k:Int)+15*j),(32+30*(k:Int)),(-4-15*j)⟩) ++
  run k 1 (fun j => ⟨(-4-15*j),(4-32-30*(k:Int)+15*j),(32+30*(k:Int))⟩))) ++
  (run k 1 (fun j => ⟨(32+30*(k:Int)),(4-32-30*(k:Int)+15*j),(-4-15*j)⟩) ++
  (run k 1 (fun j => ⟨(-4-15*j),(32+30*(k:Int)),(4-32-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨(4-32-30*(k:Int)+15*j),(-4-15*j),(32+30*(k:Int))⟩))))) ++
  (((run k 1 (fun j => ⟨(32+30*(k:Int)),(-13-15*j),(13-32-30*(k:Int)+15*j)⟩) ++
  (run k 1 (fun j => ⟨(13-32-30*(k:Int)+15*j),(32+30*(k:Int)),(-13-15*j)⟩) ++
  run k 1 (fun j => ⟨(-13-15*j),(13-32-30*(k:Int)+15*j),(32+30*(k:Int))⟩))) ++
  (run k 1 (fun j => ⟨(32+30*(k:Int)),(13-32-30*(k:Int)+15*j),(-13-15*j)⟩) ++
  (run k 1 (fun j => ⟨(-13-15*j),(32+30*(k:Int)),(13-32-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨(13-32-30*(k:Int)+15*j),(-13-15*j),(32+30*(k:Int))⟩)))) ++
  ((run k 1 (fun j => ⟨(41+30*(k:Int)),(-13-15*j),(13-41-30*(k:Int)+15*j)⟩) ++
  (run k 1 (fun j => ⟨(13-41-30*(k:Int)+15*j),(41+30*(k:Int)),(-13-15*j)⟩) ++
  run k 1 (fun j => ⟨(-13-15*j),(13-41-30*(k:Int)+15*j),(41+30*(k:Int))⟩))) ++
  (run k 1 (fun j => ⟨(41+30*(k:Int)),(13-41-30*(k:Int)+15*j),(-13-15*j)⟩) ++
  (run k 1 (fun j => ⟨(-13-15*j),(41+30*(k:Int)),(13-41-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨(13-41-30*(k:Int)+15*j),(-13-15*j),(41+30*(k:Int))⟩)))))))
def bal4 (k : Nat) : List P :=
  ((((run k 2 (fun j => ⟨-(45+30*(k:Int)),-(-6-15*j),-(6-45-30*(k:Int)+15*j)⟩) ++
  (run k 2 (fun j => ⟨-(6-45-30*(k:Int)+15*j),-(45+30*(k:Int)),-(-6-15*j)⟩) ++
  run k 2 (fun j => ⟨-(-6-15*j),-(6-45-30*(k:Int)+15*j),-(45+30*(k:Int))⟩))) ++
  (run k 2 (fun j => ⟨-(45+30*(k:Int)),-(6-45-30*(k:Int)+15*j),-(-6-15*j)⟩) ++
  (run k 2 (fun j => ⟨-(-6-15*j),-(45+30*(k:Int)),-(6-45-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨-(6-45-30*(k:Int)+15*j),-(-6-15*j),-(45+30*(k:Int))⟩)))) ++
  ((run k 1 (fun j => ⟨-(45+30*(k:Int)),-(-15-15*j),-(15-45-30*(k:Int)+15*j)⟩) ++
  (run k 1 (fun j => ⟨-(15-45-30*(k:Int)+15*j),-(45+30*(k:Int)),-(-15-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-15-15*j),-(15-45-30*(k:Int)+15*j),-(45+30*(k:Int))⟩))) ++
  (run k 1 (fun j => ⟨-(45+30*(k:Int)),-(15-45-30*(k:Int)+15*j),-(-15-15*j)⟩) ++
  (run k 1 (fun j => ⟨-(-15-15*j),-(45+30*(k:Int)),-(15-45-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(15-45-30*(k:Int)+15*j),-(-15-15*j),-(45+30*(k:Int))⟩))))) ++
  (((run k 1 (fun j => ⟨-(36+30*(k:Int)),-(-6-15*j),-(6-36-30*(k:Int)+15*j)⟩) ++
  (run k 1 (fun j => ⟨-(6-36-30*(k:Int)+15*j),-(36+30*(k:Int)),-(-6-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-6-15*j),-(6-36-30*(k:Int)+15*j),-(36+30*(k:Int))⟩))) ++
  (run k 1 (fun j => ⟨-(36+30*(k:Int)),-(6-36-30*(k:Int)+15*j),-(-6-15*j)⟩) ++
  (run k 1 (fun j => ⟨-(-6-15*j),-(36+30*(k:Int)),-(6-36-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(6-36-30*(k:Int)+15*j),-(-6-15*j),-(36+30*(k:Int))⟩)))) ++
  ((run k 2 (fun j => ⟨(45+30*(k:Int)),(-0-15*j),(0-45-30*(k:Int)+15*j)⟩) ++
  (run k 2 (fun j => ⟨(0-45-30*(k:Int)+15*j),(45+30*(k:Int)),(-0-15*j)⟩) ++
  run k 2 (fun j => ⟨(-0-15*j),(0-45-30*(k:Int)+15*j),(45+30*(k:Int))⟩))) ++
  (run k 2 (fun j => ⟨(45+30*(k:Int)),(0-45-30*(k:Int)+15*j),(-0-15*j)⟩) ++
  (run k 2 (fun j => ⟨(-0-15*j),(45+30*(k:Int)),(0-45-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨(0-45-30*(k:Int)+15*j),(-0-15*j),(45+30*(k:Int))⟩))))))
def bal5 (k : Nat) : List P :=
  (((((run k 1 (fun j => ⟨-(48+30*(k:Int)),-(-12-15*j),-(12-48-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(12-48-30*(k:Int)+15*j),-(48+30*(k:Int)),-(-12-15*j)⟩)) ++
  (run k 1 (fun j => ⟨-(-12-15*j),-(12-48-30*(k:Int)+15*j),-(48+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(48+30*(k:Int)),-(12-48-30*(k:Int)+15*j),-(-12-15*j)⟩))) ++
  ((run k 1 (fun j => ⟨-(-12-15*j),-(48+30*(k:Int)),-(12-48-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(12-48-30*(k:Int)+15*j),-(-12-15*j),-(48+30*(k:Int))⟩)) ++
  (run k 2 (fun j => ⟨-(39+30*(k:Int)),-(-3-15*j),-(3-39-30*(k:Int)+15*j)⟩) ++
  (run k 2 (fun j => ⟨-(3-39-30*(k:Int)+15*j),-(39+30*(k:Int)),-(-3-15*j)⟩) ++
  run k 2 (fun j => ⟨-(-3-15*j),-(3-39-30*(k:Int)+15*j),-(39+30*(k:Int))⟩))))) ++
  (((run k 2 (fun j => ⟨-(39+30*(k:Int)),-(3-39-30*(k:Int)+15*j),-(-3-15*j)⟩) ++
  run k 2 (fun j => ⟨-(-3-15*j),-(39+30*(k:Int)),-(3-39-30*(k:Int)+15*j)⟩)) ++
  (run k 2 (fun j => ⟨-(3-39-30*(k:Int)+15*j),-(-3-15*j),-(39+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(39+30*(k:Int)),-(-12-15*j),-(12-39-30*(k:Int)+15*j)⟩))) ++
  ((run k 1 (fun j => ⟨-(12-39-30*(k:Int)+15*j),-(39+30*(k:Int)),-(-12-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-12-15*j),-(12-39-30*(k:Int)+15*j),-(39+30*(k:Int))⟩)) ++
  (run k 1 (fun j => ⟨-(39+30*(k:Int)),-(12-39-30*(k:Int)+15*j),-(-12-15*j)⟩) ++
  (run k 1 (fun j => ⟨-(-12-15*j),-(39+30*(k:Int)),-(12-39-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(12-39-30*(k:Int)+15*j),-(-12-15*j),-(39+30*(k:Int))⟩)))))) ++
  ((((run k 2 (fun j => ⟨(42+30*(k:Int)),(-3-15*j),(3-42-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨(3-42-30*(k:Int)+15*j),(42+30*(k:Int)),(-3-15*j)⟩)) ++
  (run k 2 (fun j => ⟨(-3-15*j),(3-42-30*(k:Int)+15*j),(42+30*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(42+30*(k:Int)),(3-42-30*(k:Int)+15*j),(-3-15*j)⟩))) ++
  ((run k 2 (fun j => ⟨(-3-15*j),(42+30*(k:Int)),(3-42-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨(3-42-30*(k:Int)+15*j),(-3-15*j),(42+30*(k:Int))⟩)) ++
  (run k 1 (fun j => ⟨(42+30*(k:Int)),(-9-15*j),(9-42-30*(k:Int)+15*j)⟩) ++
  (run k 1 (fun j => ⟨(9-42-30*(k:Int)+15*j),(42+30*(k:Int)),(-9-15*j)⟩) ++
  run k 1 (fun j => ⟨(-9-15*j),(9-42-30*(k:Int)+15*j),(42+30*(k:Int))⟩))))) ++
  (((run k 1 (fun j => ⟨(42+30*(k:Int)),(9-42-30*(k:Int)+15*j),(-9-15*j)⟩) ++
  run k 1 (fun j => ⟨(-9-15*j),(42+30*(k:Int)),(9-42-30*(k:Int)+15*j)⟩)) ++
  (run k 1 (fun j => ⟨(9-42-30*(k:Int)+15*j),(-9-15*j),(42+30*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(51+30*(k:Int)),(-3-15*j),(3-51-30*(k:Int)+15*j)⟩))) ++
  ((run k 2 (fun j => ⟨(3-51-30*(k:Int)+15*j),(51+30*(k:Int)),(-3-15*j)⟩) ++
  run k 2 (fun j => ⟨(-3-15*j),(3-51-30*(k:Int)+15*j),(51+30*(k:Int))⟩)) ++
  (run k 2 (fun j => ⟨(51+30*(k:Int)),(3-51-30*(k:Int)+15*j),(-3-15*j)⟩) ++
  (run k 2 (fun j => ⟨(-3-15*j),(51+30*(k:Int)),(3-51-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨(3-51-30*(k:Int)+15*j),(-3-15*j),(51+30*(k:Int))⟩)))))))
def bal6 (k : Nat) : List P :=
  ((((run k 1 (fun j => ⟨-(52+30*(k:Int)),-(-14-15*j),-(14-52-30*(k:Int)+15*j)⟩) ++
  (run k 1 (fun j => ⟨-(14-52-30*(k:Int)+15*j),-(52+30*(k:Int)),-(-14-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-14-15*j),-(14-52-30*(k:Int)+15*j),-(52+30*(k:Int))⟩))) ++
  (run k 1 (fun j => ⟨-(52+30*(k:Int)),-(14-52-30*(k:Int)+15*j),-(-14-15*j)⟩) ++
  (run k 1 (fun j => ⟨-(-14-15*j),-(52+30*(k:Int)),-(14-52-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(14-52-30*(k:Int)+15*j),-(-14-15*j),-(52+30*(k:Int))⟩)))) ++
  ((run k 2 (fun j => ⟨(44+30*(k:Int)),(-7-15*j),(7-44-30*(k:Int)+15*j)⟩) ++
  (run k 2 (fun j => ⟨(7-44-30*(k:Int)+15*j),(44+30*(k:Int)),(-7-15*j)⟩) ++
  run k 2 (fun j => ⟨(-7-15*j),(7-44-30*(k:Int)+15*j),(44+30*(k:Int))⟩))) ++
  (run k 1 (fun j => ⟨(44+30*(k:Int)),(7-44-30*(k:Int)+15*j),(-7-15*j)⟩) ++
  (run k 1 (fun j => ⟨(-7-15*j),(44+30*(k:Int)),(7-44-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨(7-44-30*(k:Int)+15*j),(-7-15*j),(44+30*(k:Int))⟩))))) ++
  (((run k 2 (fun j => ⟨(53+30*(k:Int)),(-1-15*j),(1-53-30*(k:Int)+15*j)⟩) ++
  (run k 2 (fun j => ⟨(1-53-30*(k:Int)+15*j),(53+30*(k:Int)),(-1-15*j)⟩) ++
  run k 2 (fun j => ⟨(-1-15*j),(1-53-30*(k:Int)+15*j),(53+30*(k:Int))⟩))) ++
  (run k 2 (fun j => ⟨(53+30*(k:Int)),(1-53-30*(k:Int)+15*j),(-1-15*j)⟩) ++
  (run k 2 (fun j => ⟨(-1-15*j),(53+30*(k:Int)),(1-53-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨(1-53-30*(k:Int)+15*j),(-1-15*j),(53+30*(k:Int))⟩)))) ++
  ((run k 2 (fun j => ⟨(53+30*(k:Int)),(-7-15*j),(7-53-30*(k:Int)+15*j)⟩) ++
  (run k 2 (fun j => ⟨(7-53-30*(k:Int)+15*j),(53+30*(k:Int)),(-7-15*j)⟩) ++
  run k 2 (fun j => ⟨(-7-15*j),(7-53-30*(k:Int)+15*j),(53+30*(k:Int))⟩))) ++
  (run k 2 (fun j => ⟨(53+30*(k:Int)),(7-53-30*(k:Int)+15*j),(-7-15*j)⟩) ++
  (run k 2 (fun j => ⟨(-7-15*j),(53+30*(k:Int)),(7-53-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨(7-53-30*(k:Int)+15*j),(-7-15*j),(53+30*(k:Int))⟩))))))
def bal7 (k : Nat) : List P :=
  (((((run k 2 (fun j => ⟨-(58+30*(k:Int)),-(-2-15*j),-(2-58-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨-(2-58-30*(k:Int)+15*j),-(58+30*(k:Int)),-(-2-15*j)⟩)) ++
  (run k 2 (fun j => ⟨-(-2-15*j),-(2-58-30*(k:Int)+15*j),-(58+30*(k:Int))⟩) ++
  run k 2 (fun j => ⟨-(58+30*(k:Int)),-(2-58-30*(k:Int)+15*j),-(-2-15*j)⟩))) ++
  ((run k 2 (fun j => ⟨-(-2-15*j),-(58+30*(k:Int)),-(2-58-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨-(2-58-30*(k:Int)+15*j),-(-2-15*j),-(58+30*(k:Int))⟩)) ++
  (run k 2 (fun j => ⟨-(49+30*(k:Int)),-(-2-15*j),-(2-49-30*(k:Int)+15*j)⟩) ++
  (run k 2 (fun j => ⟨-(2-49-30*(k:Int)+15*j),-(49+30*(k:Int)),-(-2-15*j)⟩) ++
  run k 2 (fun j => ⟨-(-2-15*j),-(2-49-30*(k:Int)+15*j),-(49+30*(k:Int))⟩))))) ++
  (((run k 2 (fun j => ⟨-(49+30*(k:Int)),-(2-49-30*(k:Int)+15*j),-(-2-15*j)⟩) ++
  run k 2 (fun j => ⟨-(-2-15*j),-(49+30*(k:Int)),-(2-49-30*(k:Int)+15*j)⟩)) ++
  (run k 2 (fun j => ⟨-(2-49-30*(k:Int)+15*j),-(-2-15*j),-(49+30*(k:Int))⟩) ++
  run k 1 (fun j => ⟨-(49+30*(k:Int)),-(-8-15*j),-(8-49-30*(k:Int)+15*j)⟩))) ++
  ((run k 1 (fun j => ⟨-(8-49-30*(k:Int)+15*j),-(49+30*(k:Int)),-(-8-15*j)⟩) ++
  run k 1 (fun j => ⟨-(-8-15*j),-(8-49-30*(k:Int)+15*j),-(49+30*(k:Int))⟩)) ++
  (run k 1 (fun j => ⟨-(49+30*(k:Int)),-(8-49-30*(k:Int)+15*j),-(-8-15*j)⟩) ++
  (run k 1 (fun j => ⟨-(-8-15*j),-(49+30*(k:Int)),-(8-49-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨-(8-49-30*(k:Int)+15*j),-(-8-15*j),-(49+30*(k:Int))⟩)))))) ++
  ((((run k 2 (fun j => ⟨(47+30*(k:Int)),(-4-15*j),(4-47-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨(4-47-30*(k:Int)+15*j),(47+30*(k:Int)),(-4-15*j)⟩)) ++
  (run k 2 (fun j => ⟨(-4-15*j),(4-47-30*(k:Int)+15*j),(47+30*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(47+30*(k:Int)),(4-47-30*(k:Int)+15*j),(-4-15*j)⟩))) ++
  ((run k 2 (fun j => ⟨(-4-15*j),(47+30*(k:Int)),(4-47-30*(k:Int)+15*j)⟩) ++
  run k 2 (fun j => ⟨(4-47-30*(k:Int)+15*j),(-4-15*j),(47+30*(k:Int))⟩)) ++
  (run k 1 (fun j => ⟨(47+30*(k:Int)),(-13-15*j),(13-47-30*(k:Int)+15*j)⟩) ++
  (run k 1 (fun j => ⟨(13-47-30*(k:Int)+15*j),(47+30*(k:Int)),(-13-15*j)⟩) ++
  run k 1 (fun j => ⟨(-13-15*j),(13-47-30*(k:Int)+15*j),(47+30*(k:Int))⟩))))) ++
  (((run k 1 (fun j => ⟨(47+30*(k:Int)),(13-47-30*(k:Int)+15*j),(-13-15*j)⟩) ++
  run k 1 (fun j => ⟨(-13-15*j),(47+30*(k:Int)),(13-47-30*(k:Int)+15*j)⟩)) ++
  (run k 1 (fun j => ⟨(13-47-30*(k:Int)+15*j),(-13-15*j),(47+30*(k:Int))⟩) ++
  run k 2 (fun j => ⟨(56+30*(k:Int)),(-13-15*j),(13-56-30*(k:Int)+15*j)⟩))) ++
  ((run k 2 (fun j => ⟨(13-56-30*(k:Int)+15*j),(56+30*(k:Int)),(-13-15*j)⟩) ++
  run k 2 (fun j => ⟨(-13-15*j),(13-56-30*(k:Int)+15*j),(56+30*(k:Int))⟩)) ++
  (run k 1 (fun j => ⟨(56+30*(k:Int)),(13-56-30*(k:Int)+15*j),(-13-15*j)⟩) ++
  (run k 1 (fun j => ⟨(-13-15*j),(56+30*(k:Int)),(13-56-30*(k:Int)+15*j)⟩) ++
  run k 1 (fun j => ⟨(13-56-30*(k:Int)+15*j),(-13-15*j),(56+30*(k:Int))⟩)))))))

/- 对十二种局部平移方向证明每条点列的成员关系。 -/
set_option maxHeartbeats 10000000 in
theorem shiftP0L (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (c : Nat) (ha : 0 ≤ a ∧ a ≤ 15 ∧ h-2*a-30*c ≤ 12 ∧ -30 ≤ h-2*a-30*c) (hh : 20 ≤ h ∧ h ≤ 58) :
    p ∈ run (k+1) c (fun j => ⟨(h+30*((k+1:Nat):Int)),(-a-15*j),(a-h-30*((k+1:Nat):Int)+15*j)⟩) ↔ sub p d ∈ run k c (fun j => ⟨(h+30*(k:Int)),(-a-15*j),(a-h-30*(k:Int)+15*j)⟩) := by
  rw [mem_run,mem_run]
  rcases hd with ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩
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
set_option maxHeartbeats 10000000 in
theorem shiftP0R (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (c : Nat) (ha : 0 ≤ a ∧ a ≤ 15 ∧ h-2*a-30*c ≤ 12 ∧ -30 ≤ h-2*a-30*c) (hh : 20 ≤ h ∧ h ≤ 58) :
    p ∈ run (k+1) c (fun j => ⟨(h+30*((k+1:Nat):Int)),(a-h-30*((k+1:Nat):Int)+15*j),(-a-15*j)⟩) ↔ sub p d ∈ run k c (fun j => ⟨(h+30*(k:Int)),(a-h-30*(k:Int)+15*j),(-a-15*j)⟩) := by
  rw [mem_run,mem_run]
  rcases hd with ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩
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
set_option maxHeartbeats 10000000 in
theorem shiftP1L (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (c : Nat) (ha : 0 ≤ a ∧ a ≤ 15 ∧ h-2*a-30*c ≤ 12 ∧ -30 ≤ h-2*a-30*c) (hh : 20 ≤ h ∧ h ≤ 58) :
    p ∈ run (k+1) c (fun j => ⟨(a-h-30*((k+1:Nat):Int)+15*j),(h+30*((k+1:Nat):Int)),(-a-15*j)⟩) ↔ sub p d ∈ run k c (fun j => ⟨(a-h-30*(k:Int)+15*j),(h+30*(k:Int)),(-a-15*j)⟩) := by
  rw [mem_run,mem_run]
  rcases hd with ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩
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
set_option maxHeartbeats 10000000 in
theorem shiftP1R (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (c : Nat) (ha : 0 ≤ a ∧ a ≤ 15 ∧ h-2*a-30*c ≤ 12 ∧ -30 ≤ h-2*a-30*c) (hh : 20 ≤ h ∧ h ≤ 58) :
    p ∈ run (k+1) c (fun j => ⟨(-a-15*j),(h+30*((k+1:Nat):Int)),(a-h-30*((k+1:Nat):Int)+15*j)⟩) ↔ sub p d ∈ run k c (fun j => ⟨(-a-15*j),(h+30*(k:Int)),(a-h-30*(k:Int)+15*j)⟩) := by
  rw [mem_run,mem_run]
  rcases hd with ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩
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
set_option maxHeartbeats 10000000 in
theorem shiftP2L (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (c : Nat) (ha : 0 ≤ a ∧ a ≤ 15 ∧ h-2*a-30*c ≤ 12 ∧ -30 ≤ h-2*a-30*c) (hh : 20 ≤ h ∧ h ≤ 58) :
    p ∈ run (k+1) c (fun j => ⟨(-a-15*j),(a-h-30*((k+1:Nat):Int)+15*j),(h+30*((k+1:Nat):Int))⟩) ↔ sub p d ∈ run k c (fun j => ⟨(-a-15*j),(a-h-30*(k:Int)+15*j),(h+30*(k:Int))⟩) := by
  rw [mem_run,mem_run]
  rcases hd with ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩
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
set_option maxHeartbeats 10000000 in
theorem shiftP2R (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (c : Nat) (ha : 0 ≤ a ∧ a ≤ 15 ∧ h-2*a-30*c ≤ 12 ∧ -30 ≤ h-2*a-30*c) (hh : 20 ≤ h ∧ h ≤ 58) :
    p ∈ run (k+1) c (fun j => ⟨(a-h-30*((k+1:Nat):Int)+15*j),(-a-15*j),(h+30*((k+1:Nat):Int))⟩) ↔ sub p d ∈ run k c (fun j => ⟨(a-h-30*(k:Int)+15*j),(-a-15*j),(h+30*(k:Int))⟩) := by
  rw [mem_run,mem_run]
  rcases hd with ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩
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
set_option maxHeartbeats 10000000 in
theorem shiftN0L (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (c : Nat) (ha : 0 ≤ a ∧ a ≤ 15 ∧ h-2*a-30*c ≤ 12 ∧ -30 ≤ h-2*a-30*c) (hh : 20 ≤ h ∧ h ≤ 58) :
    p ∈ run (k+1) c (fun j => ⟨-(h+30*((k+1:Nat):Int)),-(-a-15*j),-(a-h-30*((k+1:Nat):Int)+15*j)⟩) ↔ sub p d ∈ run k c (fun j => ⟨-(h+30*(k:Int)),-(-a-15*j),-(a-h-30*(k:Int)+15*j)⟩) := by
  rw [mem_run,mem_run]
  rcases hd with ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩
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
set_option maxHeartbeats 10000000 in
theorem shiftN0R (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (c : Nat) (ha : 0 ≤ a ∧ a ≤ 15 ∧ h-2*a-30*c ≤ 12 ∧ -30 ≤ h-2*a-30*c) (hh : 20 ≤ h ∧ h ≤ 58) :
    p ∈ run (k+1) c (fun j => ⟨-(h+30*((k+1:Nat):Int)),-(a-h-30*((k+1:Nat):Int)+15*j),-(-a-15*j)⟩) ↔ sub p d ∈ run k c (fun j => ⟨-(h+30*(k:Int)),-(a-h-30*(k:Int)+15*j),-(-a-15*j)⟩) := by
  rw [mem_run,mem_run]
  rcases hd with ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩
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
set_option maxHeartbeats 10000000 in
theorem shiftN0C (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (ha : 0 ≤ a ∧ a ≤ h ∧ -12 ≤ h-2*a ∧ h-2*a ≤ 12) (hh : 20 ≤ h ∧ h ≤ 58) :
    p ∈ run 0 1 (fun j => ⟨-(h+30*((k+1:Nat):Int)),-(-a-15*((k+1:Nat):Int)+j),-(a-h-15*((k+1:Nat):Int)-j)⟩) ↔ sub p d ∈ run 0 1 (fun j => ⟨-(h+30*(k:Int)),-(-a-15*(k:Int)+j),-(a-h-15*(k:Int)-j)⟩) := by
  rw [mem_run,mem_run]
  rcases hd with ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩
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
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
set_option maxHeartbeats 10000000 in
theorem shiftN1L (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (c : Nat) (ha : 0 ≤ a ∧ a ≤ 15 ∧ h-2*a-30*c ≤ 12 ∧ -30 ≤ h-2*a-30*c) (hh : 20 ≤ h ∧ h ≤ 58) :
    p ∈ run (k+1) c (fun j => ⟨-(a-h-30*((k+1:Nat):Int)+15*j),-(h+30*((k+1:Nat):Int)),-(-a-15*j)⟩) ↔ sub p d ∈ run k c (fun j => ⟨-(a-h-30*(k:Int)+15*j),-(h+30*(k:Int)),-(-a-15*j)⟩) := by
  rw [mem_run,mem_run]
  rcases hd with ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩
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
set_option maxHeartbeats 10000000 in
theorem shiftN1R (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (c : Nat) (ha : 0 ≤ a ∧ a ≤ 15 ∧ h-2*a-30*c ≤ 12 ∧ -30 ≤ h-2*a-30*c) (hh : 20 ≤ h ∧ h ≤ 58) :
    p ∈ run (k+1) c (fun j => ⟨-(-a-15*j),-(h+30*((k+1:Nat):Int)),-(a-h-30*((k+1:Nat):Int)+15*j)⟩) ↔ sub p d ∈ run k c (fun j => ⟨-(-a-15*j),-(h+30*(k:Int)),-(a-h-30*(k:Int)+15*j)⟩) := by
  rw [mem_run,mem_run]
  rcases hd with ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩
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
set_option maxHeartbeats 10000000 in
theorem shiftN1C (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (ha : 0 ≤ a ∧ a ≤ h ∧ -12 ≤ h-2*a ∧ h-2*a ≤ 12) (hh : 20 ≤ h ∧ h ≤ 58) :
    p ∈ run 0 1 (fun j => ⟨-(a-h-15*((k+1:Nat):Int)-j),-(h+30*((k+1:Nat):Int)),-(-a-15*((k+1:Nat):Int)+j)⟩) ↔ sub p d ∈ run 0 1 (fun j => ⟨-(a-h-15*(k:Int)-j),-(h+30*(k:Int)),-(-a-15*(k:Int)+j)⟩) := by
  rw [mem_run,mem_run]
  rcases hd with ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩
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
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
set_option maxHeartbeats 10000000 in
theorem shiftN2L (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (c : Nat) (ha : 0 ≤ a ∧ a ≤ 15 ∧ h-2*a-30*c ≤ 12 ∧ -30 ≤ h-2*a-30*c) (hh : 20 ≤ h ∧ h ≤ 58) :
    p ∈ run (k+1) c (fun j => ⟨-(-a-15*j),-(a-h-30*((k+1:Nat):Int)+15*j),-(h+30*((k+1:Nat):Int))⟩) ↔ sub p d ∈ run k c (fun j => ⟨-(-a-15*j),-(a-h-30*(k:Int)+15*j),-(h+30*(k:Int))⟩) := by
  rw [mem_run,mem_run]
  rcases hd with ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩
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
set_option maxHeartbeats 10000000 in
theorem shiftN2R (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (c : Nat) (ha : 0 ≤ a ∧ a ≤ 15 ∧ h-2*a-30*c ≤ 12 ∧ -30 ≤ h-2*a-30*c) (hh : 20 ≤ h ∧ h ≤ 58) :
    p ∈ run (k+1) c (fun j => ⟨-(a-h-30*((k+1:Nat):Int)+15*j),-(-a-15*j),-(h+30*((k+1:Nat):Int))⟩) ↔ sub p d ∈ run k c (fun j => ⟨-(a-h-30*(k:Int)+15*j),-(-a-15*j),-(h+30*(k:Int))⟩) := by
  rw [mem_run,mem_run]
  rcases hd with ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩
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
set_option maxHeartbeats 10000000 in
theorem shiftN2C (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (ha : 0 ≤ a ∧ a ≤ h ∧ -12 ≤ h-2*a ∧ h-2*a ≤ 12) (hh : 20 ≤ h ∧ h ≤ 58) :
    p ∈ run 0 1 (fun j => ⟨-(-a-15*((k+1:Nat):Int)+j),-(a-h-15*((k+1:Nat):Int)-j),-(h+30*((k+1:Nat):Int))⟩) ↔ sub p d ∈ run 0 1 (fun j => ⟨-(-a-15*(k:Int)+j),-(a-h-15*(k:Int)-j),-(h+30*(k:Int))⟩) := by
  rw [mem_run,mem_run]
  rcases hd with ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩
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
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega
    · rintro ⟨j,hj,hu,e⟩
      refine ⟨j, ?_⟩
      cases p; simp only [sub,P.mk.injEq] at *; omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem trans0 (k : Nat) (p d : P) (hd : Far p d) :
    p ∈ bal0 (k+1) ↔ sub p d ∈ bal0 k := by
  simp only [bal0,List.mem_append,
    shiftN0L k p d hd 30 6 1 (by decide) (by decide),
    shiftN1L k p d hd 30 6 1 (by decide) (by decide),
    shiftN2L k p d hd 30 6 1 (by decide) (by decide),
    shiftN0R k p d hd 30 6 1 (by decide) (by decide),
    shiftN1R k p d hd 30 6 1 (by decide) (by decide),
    shiftN2R k p d hd 30 6 1 (by decide) (by decide),
    shiftN0L k p d hd 30 15 0 (by decide) (by decide),
    shiftN1L k p d hd 30 15 0 (by decide) (by decide),
    shiftN2L k p d hd 30 15 0 (by decide) (by decide),
    shiftN0R k p d hd 30 15 0 (by decide) (by decide),
    shiftN1R k p d hd 30 15 0 (by decide) (by decide),
    shiftN2R k p d hd 30 15 0 (by decide) (by decide),
    shiftN0L k p d hd 21 6 1 (by decide) (by decide),
    shiftN1L k p d hd 21 6 1 (by decide) (by decide),
    shiftN2L k p d hd 21 6 1 (by decide) (by decide),
    shiftN0R k p d hd 21 6 1 (by decide) (by decide),
    shiftN1R k p d hd 21 6 1 (by decide) (by decide),
    shiftN2R k p d hd 21 6 1 (by decide) (by decide),
    shiftP0L k p d hd 30 0 2 (by decide) (by decide),
    shiftP1L k p d hd 30 0 2 (by decide) (by decide),
    shiftP2L k p d hd 30 0 2 (by decide) (by decide),
    shiftP0R k p d hd 30 0 1 (by decide) (by decide),
    shiftP1R k p d hd 30 0 1 (by decide) (by decide),
    shiftP2R k p d hd 30 0 1 (by decide) (by decide)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem bounds0 (k : Nat) (p : P) (hp : p ∈ bal0 k) :
    plane p ∧ (3 ≤ k → large p) ∧ (k = 0 → small p) := by
  simp only [bal0,List.mem_append,mem_run,or_assoc] at hp
  rcases hp with ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ <;> simp only [plane,large,small] <;> omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem length0 (k : Nat) : (bal0 k).length = 24*k+21 := by
  simp only [bal0,List.length_append,run,List.length_map,List.length_range]; omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem nodup0 (k : Nat) : (bal0 k).Nodup := by
  unfold bal0
  simp only [List.nodup_append]
  repeat' apply And.intro
  all_goals
    first
    | rw [run,List.nodup_iff_pairwise_ne,List.pairwise_map]
      apply List.Pairwise.imp _ List.nodup_range
      intro a b hab e
      simp only [P.mk.injEq] at e
      omega
    | intro p hp q hq e
      simp only [List.mem_append,mem_run,or_assoc] at hp hq
      repeat' (apply Or.elim hq <;> intro hq)
      all_goals obtain ⟨b,hb,hb',rfl⟩ := hq
      all_goals repeat' (apply Or.elim hp <;> intro hp)
      all_goals obtain ⟨a,ha,ha',rfl⟩ := hp; simp only [P.mk.injEq] at e; omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem trans1 (k : Nat) (p d : P) (hd : Far p d) :
    p ∈ bal1 (k+1) ↔ sub p d ∈ bal1 k := by
  simp only [bal1,List.mem_append,
    shiftN0L k p d hd 33 12 1 (by decide) (by decide),
    shiftN1L k p d hd 33 12 1 (by decide) (by decide),
    shiftN2L k p d hd 33 12 1 (by decide) (by decide),
    shiftN0R k p d hd 33 12 1 (by decide) (by decide),
    shiftN1R k p d hd 33 12 1 (by decide) (by decide),
    shiftN2R k p d hd 33 12 1 (by decide) (by decide),
    shiftN0L k p d hd 24 3 1 (by decide) (by decide),
    shiftN1L k p d hd 24 3 1 (by decide) (by decide),
    shiftN2L k p d hd 24 3 1 (by decide) (by decide),
    shiftN0R k p d hd 24 3 1 (by decide) (by decide),
    shiftN1R k p d hd 24 3 1 (by decide) (by decide),
    shiftN2R k p d hd 24 3 1 (by decide) (by decide),
    shiftN0L k p d hd 24 12 1 (by decide) (by decide),
    shiftN1L k p d hd 24 12 1 (by decide) (by decide),
    shiftN2L k p d hd 24 12 1 (by decide) (by decide),
    shiftN0R k p d hd 24 12 0 (by decide) (by decide),
    shiftN1R k p d hd 24 12 0 (by decide) (by decide),
    shiftN2R k p d hd 24 12 0 (by decide) (by decide),
    shiftP0L k p d hd 27 3 1 (by decide) (by decide),
    shiftP1L k p d hd 27 3 1 (by decide) (by decide),
    shiftP2L k p d hd 27 3 1 (by decide) (by decide),
    shiftP0R k p d hd 27 3 1 (by decide) (by decide),
    shiftP1R k p d hd 27 3 1 (by decide) (by decide),
    shiftP2R k p d hd 27 3 1 (by decide) (by decide),
    shiftP0L k p d hd 27 9 1 (by decide) (by decide),
    shiftP1L k p d hd 27 9 1 (by decide) (by decide),
    shiftP2L k p d hd 27 9 1 (by decide) (by decide),
    shiftP0R k p d hd 27 9 1 (by decide) (by decide),
    shiftP1R k p d hd 27 9 1 (by decide) (by decide),
    shiftP2R k p d hd 27 9 1 (by decide) (by decide),
    shiftP0L k p d hd 36 3 2 (by decide) (by decide),
    shiftP1L k p d hd 36 3 2 (by decide) (by decide),
    shiftP2L k p d hd 36 3 2 (by decide) (by decide),
    shiftP0R k p d hd 36 3 1 (by decide) (by decide),
    shiftP1R k p d hd 36 3 1 (by decide) (by decide),
    shiftP2R k p d hd 36 3 1 (by decide) (by decide)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem bounds1 (k : Nat) (p : P) (hp : p ∈ bal1 k) :
    plane p ∧ (3 ≤ k → large p) ∧ (k = 0 → small p) := by
  simp only [bal1,List.mem_append,mem_run,or_assoc] at hp
  rcases hp with ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ <;> simp only [plane,large,small] <;> omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem length1 (k : Nat) : (bal1 k).length = 36*k+36 := by
  simp only [bal1,List.length_append,run,List.length_map,List.length_range]; omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem nodup1 (k : Nat) : (bal1 k).Nodup := by
  unfold bal1
  simp only [List.nodup_append]
  repeat' apply And.intro
  all_goals
    first
    | rw [run,List.nodup_iff_pairwise_ne,List.pairwise_map]
      apply List.Pairwise.imp _ List.nodup_range
      intro a b hab e
      simp only [P.mk.injEq] at e
      omega
    | intro p hp q hq e
      simp only [List.mem_append,mem_run,or_assoc] at hp hq
      repeat' (apply Or.elim hq <;> intro hq)
      all_goals obtain ⟨b,hb,hb',rfl⟩ := hq
      all_goals repeat' (apply Or.elim hp <;> intro hp)
      all_goals obtain ⟨a,ha,ha',rfl⟩ := hp; simp only [P.mk.injEq] at e; omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem trans2 (k : Nat) (p d : P) (hd : Far p d) :
    p ∈ bal2 (k+1) ↔ sub p d ∈ bal2 k := by
  simp only [bal2,List.mem_append,
    shiftN0L k p d hd 37 14 1 (by decide) (by decide),
    shiftN1L k p d hd 37 14 1 (by decide) (by decide),
    shiftN2L k p d hd 37 14 1 (by decide) (by decide),
    shiftN0R k p d hd 37 14 1 (by decide) (by decide),
    shiftN1R k p d hd 37 14 1 (by decide) (by decide),
    shiftN2R k p d hd 37 14 1 (by decide) (by decide),
    shiftN0C k p d hd 31 14 (by decide) (by decide),
    shiftN1C k p d hd 31 14 (by decide) (by decide),
    shiftN2C k p d hd 31 14 (by decide) (by decide),
    shiftN0C k p d hd 31 17 (by decide) (by decide),
    shiftN1C k p d hd 31 17 (by decide) (by decide),
    shiftN2C k p d hd 31 17 (by decide) (by decide),
    shiftN0C k p d hd 28 14 (by decide) (by decide),
    shiftN1C k p d hd 28 14 (by decide) (by decide),
    shiftN2C k p d hd 28 14 (by decide) (by decide),
    shiftP0L k p d hd 29 7 1 (by decide) (by decide),
    shiftP1L k p d hd 29 7 1 (by decide) (by decide),
    shiftP2L k p d hd 29 7 1 (by decide) (by decide),
    shiftP0R k p d hd 29 7 1 (by decide) (by decide),
    shiftP1R k p d hd 29 7 1 (by decide) (by decide),
    shiftP2R k p d hd 29 7 1 (by decide) (by decide),
    shiftP0L k p d hd 38 1 2 (by decide) (by decide),
    shiftP1L k p d hd 38 1 2 (by decide) (by decide),
    shiftP2L k p d hd 38 1 2 (by decide) (by decide),
    shiftP0R k p d hd 38 1 2 (by decide) (by decide),
    shiftP1R k p d hd 38 1 2 (by decide) (by decide),
    shiftP2R k p d hd 38 1 2 (by decide) (by decide),
    shiftP0L k p d hd 38 7 1 (by decide) (by decide),
    shiftP1L k p d hd 38 7 1 (by decide) (by decide),
    shiftP2L k p d hd 38 7 1 (by decide) (by decide),
    shiftP0R k p d hd 38 7 1 (by decide) (by decide),
    shiftP1R k p d hd 38 7 1 (by decide) (by decide),
    shiftP2R k p d hd 38 7 1 (by decide) (by decide)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem bounds2 (k : Nat) (p : P) (hp : p ∈ bal2 k) :
    plane p ∧ (3 ≤ k → large p) ∧ (k = 0 → small p) := by
  simp only [bal2,List.mem_append,mem_run,or_assoc] at hp
  rcases hp with ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ <;> simp only [plane,large,small] <;> omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem length2 (k : Nat) : (bal2 k).length = 24*k+39 := by
  simp only [bal2,List.length_append,run,List.length_map,List.length_range]; omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem nodup2 (k : Nat) : (bal2 k).Nodup := by
  unfold bal2
  simp only [List.nodup_append]
  repeat' apply And.intro
  all_goals
    first
    | rw [run,List.nodup_iff_pairwise_ne,List.pairwise_map]
      apply List.Pairwise.imp _ List.nodup_range
      intro a b hab e
      simp only [P.mk.injEq] at e
      omega
    | intro p hp q hq e
      simp only [List.mem_append,mem_run,or_assoc] at hp hq
      repeat' (apply Or.elim hq <;> intro hq)
      all_goals obtain ⟨b,hb,hb',rfl⟩ := hq
      all_goals repeat' (apply Or.elim hp <;> intro hp)
      all_goals obtain ⟨a,ha,ha',rfl⟩ := hp; simp only [P.mk.injEq] at e; omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem trans3 (k : Nat) (p d : P) (hd : Far p d) :
    p ∈ bal3 (k+1) ↔ sub p d ∈ bal3 k := by
  simp only [bal3,List.mem_append,
    shiftN0L k p d hd 43 2 2 (by decide) (by decide),
    shiftN1L k p d hd 43 2 2 (by decide) (by decide),
    shiftN2L k p d hd 43 2 2 (by decide) (by decide),
    shiftN0R k p d hd 43 2 2 (by decide) (by decide),
    shiftN1R k p d hd 43 2 2 (by decide) (by decide),
    shiftN2R k p d hd 43 2 2 (by decide) (by decide),
    shiftN0L k p d hd 34 2 1 (by decide) (by decide),
    shiftN1L k p d hd 34 2 1 (by decide) (by decide),
    shiftN2L k p d hd 34 2 1 (by decide) (by decide),
    shiftN0R k p d hd 34 2 1 (by decide) (by decide),
    shiftN1R k p d hd 34 2 1 (by decide) (by decide),
    shiftN2R k p d hd 34 2 1 (by decide) (by decide),
    shiftN0L k p d hd 34 8 1 (by decide) (by decide),
    shiftN1L k p d hd 34 8 1 (by decide) (by decide),
    shiftN2L k p d hd 34 8 1 (by decide) (by decide),
    shiftN0R k p d hd 34 8 1 (by decide) (by decide),
    shiftN1R k p d hd 34 8 1 (by decide) (by decide),
    shiftN2R k p d hd 34 8 1 (by decide) (by decide),
    shiftN0C k p d hd 28 8 (by decide) (by decide),
    shiftN1C k p d hd 28 8 (by decide) (by decide),
    shiftN2C k p d hd 28 8 (by decide) (by decide),
    shiftN0C k p d hd 28 20 (by decide) (by decide),
    shiftN1C k p d hd 28 20 (by decide) (by decide),
    shiftN2C k p d hd 28 20 (by decide) (by decide),
    shiftN0C k p d hd 25 8 (by decide) (by decide),
    shiftN1C k p d hd 25 8 (by decide) (by decide),
    shiftN2C k p d hd 25 8 (by decide) (by decide),
    shiftN0C k p d hd 25 17 (by decide) (by decide),
    shiftN1C k p d hd 25 17 (by decide) (by decide),
    shiftN2C k p d hd 25 17 (by decide) (by decide),
    shiftP0L k p d hd 32 4 1 (by decide) (by decide),
    shiftP1L k p d hd 32 4 1 (by decide) (by decide),
    shiftP2L k p d hd 32 4 1 (by decide) (by decide),
    shiftP0R k p d hd 32 4 1 (by decide) (by decide),
    shiftP1R k p d hd 32 4 1 (by decide) (by decide),
    shiftP2R k p d hd 32 4 1 (by decide) (by decide),
    shiftP0L k p d hd 32 13 1 (by decide) (by decide),
    shiftP1L k p d hd 32 13 1 (by decide) (by decide),
    shiftP2L k p d hd 32 13 1 (by decide) (by decide),
    shiftP0R k p d hd 32 13 1 (by decide) (by decide),
    shiftP1R k p d hd 32 13 1 (by decide) (by decide),
    shiftP2R k p d hd 32 13 1 (by decide) (by decide),
    shiftP0L k p d hd 41 13 1 (by decide) (by decide),
    shiftP1L k p d hd 41 13 1 (by decide) (by decide),
    shiftP2L k p d hd 41 13 1 (by decide) (by decide),
    shiftP0R k p d hd 41 13 1 (by decide) (by decide),
    shiftP1R k p d hd 41 13 1 (by decide) (by decide),
    shiftP2R k p d hd 41 13 1 (by decide) (by decide)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem bounds3 (k : Nat) (p : P) (hp : p ∈ bal3 k) :
    plane p ∧ (3 ≤ k → large p) ∧ (k = 0 → small p) := by
  simp only [bal3,List.mem_append,mem_run,or_assoc] at hp
  rcases hp with ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ <;> simp only [plane,large,small] <;> omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem length3 (k : Nat) : (bal3 k).length = 36*k+54 := by
  simp only [bal3,List.length_append,run,List.length_map,List.length_range]; omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem nodup3 (k : Nat) : (bal3 k).Nodup := by
  unfold bal3
  simp only [List.nodup_append]
  repeat' apply And.intro
  all_goals
    first
    | rw [run,List.nodup_iff_pairwise_ne,List.pairwise_map]
      apply List.Pairwise.imp _ List.nodup_range
      intro a b hab e
      simp only [P.mk.injEq] at e
      omega
    | intro p hp q hq e
      simp only [List.mem_append,mem_run,or_assoc] at hp hq
      repeat' (apply Or.elim hq <;> intro hq)
      all_goals obtain ⟨b,hb,hb',rfl⟩ := hq
      all_goals repeat' (apply Or.elim hp <;> intro hp)
      all_goals obtain ⟨a,ha,ha',rfl⟩ := hp; simp only [P.mk.injEq] at e; omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem trans4 (k : Nat) (p d : P) (hd : Far p d) :
    p ∈ bal4 (k+1) ↔ sub p d ∈ bal4 k := by
  simp only [bal4,List.mem_append,
    shiftN0L k p d hd 45 6 2 (by decide) (by decide),
    shiftN1L k p d hd 45 6 2 (by decide) (by decide),
    shiftN2L k p d hd 45 6 2 (by decide) (by decide),
    shiftN0R k p d hd 45 6 2 (by decide) (by decide),
    shiftN1R k p d hd 45 6 2 (by decide) (by decide),
    shiftN2R k p d hd 45 6 2 (by decide) (by decide),
    shiftN0L k p d hd 45 15 1 (by decide) (by decide),
    shiftN1L k p d hd 45 15 1 (by decide) (by decide),
    shiftN2L k p d hd 45 15 1 (by decide) (by decide),
    shiftN0R k p d hd 45 15 1 (by decide) (by decide),
    shiftN1R k p d hd 45 15 1 (by decide) (by decide),
    shiftN2R k p d hd 45 15 1 (by decide) (by decide),
    shiftN0L k p d hd 36 6 1 (by decide) (by decide),
    shiftN1L k p d hd 36 6 1 (by decide) (by decide),
    shiftN2L k p d hd 36 6 1 (by decide) (by decide),
    shiftN0R k p d hd 36 6 1 (by decide) (by decide),
    shiftN1R k p d hd 36 6 1 (by decide) (by decide),
    shiftN2R k p d hd 36 6 1 (by decide) (by decide),
    shiftP0L k p d hd 45 0 2 (by decide) (by decide),
    shiftP1L k p d hd 45 0 2 (by decide) (by decide),
    shiftP2L k p d hd 45 0 2 (by decide) (by decide),
    shiftP0R k p d hd 45 0 2 (by decide) (by decide),
    shiftP1R k p d hd 45 0 2 (by decide) (by decide),
    shiftP2R k p d hd 45 0 2 (by decide) (by decide)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem bounds4 (k : Nat) (p : P) (hp : p ∈ bal4 k) :
    plane p ∧ (3 ≤ k → large p) ∧ (k = 0 → small p) := by
  simp only [bal4,List.mem_append,mem_run,or_assoc] at hp
  rcases hp with ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ <;> simp only [plane,large,small] <;> omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem length4 (k : Nat) : (bal4 k).length = 24*k+36 := by
  simp only [bal4,List.length_append,run,List.length_map,List.length_range]; omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem nodup4 (k : Nat) : (bal4 k).Nodup := by
  unfold bal4
  simp only [List.nodup_append]
  repeat' apply And.intro
  all_goals
    first
    | rw [run,List.nodup_iff_pairwise_ne,List.pairwise_map]
      apply List.Pairwise.imp _ List.nodup_range
      intro a b hab e
      simp only [P.mk.injEq] at e
      omega
    | intro p hp q hq e
      simp only [List.mem_append,mem_run,or_assoc] at hp hq
      repeat' (apply Or.elim hq <;> intro hq)
      all_goals obtain ⟨b,hb,hb',rfl⟩ := hq
      all_goals repeat' (apply Or.elim hp <;> intro hp)
      all_goals obtain ⟨a,ha,ha',rfl⟩ := hp; simp only [P.mk.injEq] at e; omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem trans5 (k : Nat) (p d : P) (hd : Far p d) :
    p ∈ bal5 (k+1) ↔ sub p d ∈ bal5 k := by
  simp only [bal5,List.mem_append,
    shiftN0L k p d hd 48 12 1 (by decide) (by decide),
    shiftN1L k p d hd 48 12 1 (by decide) (by decide),
    shiftN2L k p d hd 48 12 1 (by decide) (by decide),
    shiftN0R k p d hd 48 12 1 (by decide) (by decide),
    shiftN1R k p d hd 48 12 1 (by decide) (by decide),
    shiftN2R k p d hd 48 12 1 (by decide) (by decide),
    shiftN0L k p d hd 39 3 2 (by decide) (by decide),
    shiftN1L k p d hd 39 3 2 (by decide) (by decide),
    shiftN2L k p d hd 39 3 2 (by decide) (by decide),
    shiftN0R k p d hd 39 3 2 (by decide) (by decide),
    shiftN1R k p d hd 39 3 2 (by decide) (by decide),
    shiftN2R k p d hd 39 3 2 (by decide) (by decide),
    shiftN0L k p d hd 39 12 1 (by decide) (by decide),
    shiftN1L k p d hd 39 12 1 (by decide) (by decide),
    shiftN2L k p d hd 39 12 1 (by decide) (by decide),
    shiftN0R k p d hd 39 12 1 (by decide) (by decide),
    shiftN1R k p d hd 39 12 1 (by decide) (by decide),
    shiftN2R k p d hd 39 12 1 (by decide) (by decide),
    shiftP0L k p d hd 42 3 2 (by decide) (by decide),
    shiftP1L k p d hd 42 3 2 (by decide) (by decide),
    shiftP2L k p d hd 42 3 2 (by decide) (by decide),
    shiftP0R k p d hd 42 3 2 (by decide) (by decide),
    shiftP1R k p d hd 42 3 2 (by decide) (by decide),
    shiftP2R k p d hd 42 3 2 (by decide) (by decide),
    shiftP0L k p d hd 42 9 1 (by decide) (by decide),
    shiftP1L k p d hd 42 9 1 (by decide) (by decide),
    shiftP2L k p d hd 42 9 1 (by decide) (by decide),
    shiftP0R k p d hd 42 9 1 (by decide) (by decide),
    shiftP1R k p d hd 42 9 1 (by decide) (by decide),
    shiftP2R k p d hd 42 9 1 (by decide) (by decide),
    shiftP0L k p d hd 51 3 2 (by decide) (by decide),
    shiftP1L k p d hd 51 3 2 (by decide) (by decide),
    shiftP2L k p d hd 51 3 2 (by decide) (by decide),
    shiftP0R k p d hd 51 3 2 (by decide) (by decide),
    shiftP1R k p d hd 51 3 2 (by decide) (by decide),
    shiftP2R k p d hd 51 3 2 (by decide) (by decide)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem bounds5 (k : Nat) (p : P) (hp : p ∈ bal5 k) :
    plane p ∧ (3 ≤ k → large p) ∧ (k = 0 → small p) := by
  simp only [bal5,List.mem_append,mem_run,or_assoc] at hp
  rcases hp with ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ <;> simp only [plane,large,small] <;> omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem length5 (k : Nat) : (bal5 k).length = 36*k+54 := by
  simp only [bal5,List.length_append,run,List.length_map,List.length_range]; omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem nodup5 (k : Nat) : (bal5 k).Nodup := by
  unfold bal5
  simp only [List.nodup_append]
  repeat' apply And.intro
  all_goals
    first
    | rw [run,List.nodup_iff_pairwise_ne,List.pairwise_map]
      apply List.Pairwise.imp _ List.nodup_range
      intro a b hab e
      simp only [P.mk.injEq] at e
      omega
    | intro p hp q hq e
      simp only [List.mem_append,mem_run,or_assoc] at hp hq
      repeat' (apply Or.elim hq <;> intro hq)
      all_goals obtain ⟨b,hb,hb',rfl⟩ := hq
      all_goals repeat' (apply Or.elim hp <;> intro hp)
      all_goals obtain ⟨a,ha,ha',rfl⟩ := hp; simp only [P.mk.injEq] at e; omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem trans6 (k : Nat) (p d : P) (hd : Far p d) :
    p ∈ bal6 (k+1) ↔ sub p d ∈ bal6 k := by
  simp only [bal6,List.mem_append,
    shiftN0L k p d hd 52 14 1 (by decide) (by decide),
    shiftN1L k p d hd 52 14 1 (by decide) (by decide),
    shiftN2L k p d hd 52 14 1 (by decide) (by decide),
    shiftN0R k p d hd 52 14 1 (by decide) (by decide),
    shiftN1R k p d hd 52 14 1 (by decide) (by decide),
    shiftN2R k p d hd 52 14 1 (by decide) (by decide),
    shiftP0L k p d hd 44 7 2 (by decide) (by decide),
    shiftP1L k p d hd 44 7 2 (by decide) (by decide),
    shiftP2L k p d hd 44 7 2 (by decide) (by decide),
    shiftP0R k p d hd 44 7 1 (by decide) (by decide),
    shiftP1R k p d hd 44 7 1 (by decide) (by decide),
    shiftP2R k p d hd 44 7 1 (by decide) (by decide),
    shiftP0L k p d hd 53 1 2 (by decide) (by decide),
    shiftP1L k p d hd 53 1 2 (by decide) (by decide),
    shiftP2L k p d hd 53 1 2 (by decide) (by decide),
    shiftP0R k p d hd 53 1 2 (by decide) (by decide),
    shiftP1R k p d hd 53 1 2 (by decide) (by decide),
    shiftP2R k p d hd 53 1 2 (by decide) (by decide),
    shiftP0L k p d hd 53 7 2 (by decide) (by decide),
    shiftP1L k p d hd 53 7 2 (by decide) (by decide),
    shiftP2L k p d hd 53 7 2 (by decide) (by decide),
    shiftP0R k p d hd 53 7 2 (by decide) (by decide),
    shiftP1R k p d hd 53 7 2 (by decide) (by decide),
    shiftP2R k p d hd 53 7 2 (by decide) (by decide)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem bounds6 (k : Nat) (p : P) (hp : p ∈ bal6 k) :
    plane p ∧ (3 ≤ k → large p) ∧ (k = 0 → small p) := by
  simp only [bal6,List.mem_append,mem_run,or_assoc] at hp
  rcases hp with ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ <;> simp only [plane,large,small] <;> omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem length6 (k : Nat) : (bal6 k).length = 24*k+39 := by
  simp only [bal6,List.length_append,run,List.length_map,List.length_range]; omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem nodup6 (k : Nat) : (bal6 k).Nodup := by
  unfold bal6
  simp only [List.nodup_append]
  repeat' apply And.intro
  all_goals
    first
    | rw [run,List.nodup_iff_pairwise_ne,List.pairwise_map]
      apply List.Pairwise.imp _ List.nodup_range
      intro a b hab e
      simp only [P.mk.injEq] at e
      omega
    | intro p hp q hq e
      simp only [List.mem_append,mem_run,or_assoc] at hp hq
      repeat' (apply Or.elim hq <;> intro hq)
      all_goals obtain ⟨b,hb,hb',rfl⟩ := hq
      all_goals repeat' (apply Or.elim hp <;> intro hp)
      all_goals obtain ⟨a,ha,ha',rfl⟩ := hp; simp only [P.mk.injEq] at e; omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem trans7 (k : Nat) (p d : P) (hd : Far p d) :
    p ∈ bal7 (k+1) ↔ sub p d ∈ bal7 k := by
  simp only [bal7,List.mem_append,
    shiftN0L k p d hd 58 2 2 (by decide) (by decide),
    shiftN1L k p d hd 58 2 2 (by decide) (by decide),
    shiftN2L k p d hd 58 2 2 (by decide) (by decide),
    shiftN0R k p d hd 58 2 2 (by decide) (by decide),
    shiftN1R k p d hd 58 2 2 (by decide) (by decide),
    shiftN2R k p d hd 58 2 2 (by decide) (by decide),
    shiftN0L k p d hd 49 2 2 (by decide) (by decide),
    shiftN1L k p d hd 49 2 2 (by decide) (by decide),
    shiftN2L k p d hd 49 2 2 (by decide) (by decide),
    shiftN0R k p d hd 49 2 2 (by decide) (by decide),
    shiftN1R k p d hd 49 2 2 (by decide) (by decide),
    shiftN2R k p d hd 49 2 2 (by decide) (by decide),
    shiftN0L k p d hd 49 8 1 (by decide) (by decide),
    shiftN1L k p d hd 49 8 1 (by decide) (by decide),
    shiftN2L k p d hd 49 8 1 (by decide) (by decide),
    shiftN0R k p d hd 49 8 1 (by decide) (by decide),
    shiftN1R k p d hd 49 8 1 (by decide) (by decide),
    shiftN2R k p d hd 49 8 1 (by decide) (by decide),
    shiftP0L k p d hd 47 4 2 (by decide) (by decide),
    shiftP1L k p d hd 47 4 2 (by decide) (by decide),
    shiftP2L k p d hd 47 4 2 (by decide) (by decide),
    shiftP0R k p d hd 47 4 2 (by decide) (by decide),
    shiftP1R k p d hd 47 4 2 (by decide) (by decide),
    shiftP2R k p d hd 47 4 2 (by decide) (by decide),
    shiftP0L k p d hd 47 13 1 (by decide) (by decide),
    shiftP1L k p d hd 47 13 1 (by decide) (by decide),
    shiftP2L k p d hd 47 13 1 (by decide) (by decide),
    shiftP0R k p d hd 47 13 1 (by decide) (by decide),
    shiftP1R k p d hd 47 13 1 (by decide) (by decide),
    shiftP2R k p d hd 47 13 1 (by decide) (by decide),
    shiftP0L k p d hd 56 13 2 (by decide) (by decide),
    shiftP1L k p d hd 56 13 2 (by decide) (by decide),
    shiftP2L k p d hd 56 13 2 (by decide) (by decide),
    shiftP0R k p d hd 56 13 1 (by decide) (by decide),
    shiftP1R k p d hd 56 13 1 (by decide) (by decide),
    shiftP2R k p d hd 56 13 1 (by decide) (by decide)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem bounds7 (k : Nat) (p : P) (hp : p ∈ bal7 k) :
    plane p ∧ (3 ≤ k → large p) ∧ (k = 0 → small p) := by
  simp only [bal7,List.mem_append,mem_run,or_assoc] at hp
  rcases hp with ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ | ⟨j,h,u,rfl⟩ <;> simp only [plane,large,small] <;> omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem length7 (k : Nat) : (bal7 k).length = 36*k+57 := by
  simp only [bal7,List.length_append,run,List.length_map,List.length_range]; omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem nodup7 (k : Nat) : (bal7 k).Nodup := by
  unfold bal7
  simp only [List.nodup_append]
  repeat' apply And.intro
  all_goals
    first
    | rw [run,List.nodup_iff_pairwise_ne,List.pairwise_map]
      apply List.Pairwise.imp _ List.nodup_range
      intro a b hab e
      simp only [P.mk.injEq] at e
      omega
    | intro p hp q hq e
      simp only [List.mem_append,mem_run,or_assoc] at hp hq
      repeat' (apply Or.elim hq <;> intro hq)
      all_goals obtain ⟨b,hb,hb',rfl⟩ := hq
      all_goals repeat' (apply Or.elim hp <;> intro hp)
      all_goals obtain ⟨a,ha,ha',rfl⟩ := hp; simp only [P.mk.injEq] at e; omega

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

def Safe (p d : P) : Prop := Far p d ∧ ¬small p ∧ ¬small (sub p d)

set_option maxHeartbeats 10000000 in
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

set_option maxHeartbeats 10000000 in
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
set_option maxHeartbeats 10000000 in
theorem step_bound (n : Nat) (d : P) (h : d ∈ steps n) : near d ∧ plane d := by
  unfold steps at h
  split at h <;> simp at h <;> rcases h with rfl|rfl|rfl <;> unfold near plane <;> decide

set_option maxHeartbeats 10000000 in
theorem periodic (n : Nat) : steps (n+8) = steps n ∧ pos (n+8) = pos n := by
  simp only [steps,pos,show (n+8)%4 = n%4 by omega,and_self]

set_option maxHeartbeats 10000000 in
theorem hit_near (s t : Bool) (d : P) (h : hit s t d = true) (e : plane d) : near d := by
  unfold plane at e
  cases s <;> cases t <;> simp [hit] at h <;> unfold near <;> omega

/- 选取一个同时适用于候选中心、可能的父中心和所有潜在阻挡者的平移。
小于 16 代的中心落在小盒内，因此不会干扰平移前后的比较。 -/
set_option maxHeartbeats 10000000 in
theorem choose_shift (p : P) (e : plane p)
    (h : ∃ q, large q ∧ near (sub p q)) :
    ∃ d, ∀ u, near (sub u p) → Safe u d := by
  obtain ⟨q,hq,hn⟩ := h
  simp only [large,near,sub] at hq hn
  unfold plane at e
  have big : p.x ≥ 105 ∨ p.y ≥ 105 ∨ p.z ≥ 105 ∨ p.x ≤ -105 ∨ p.y ≤ -105 ∨ p.z ≤ -105 := by omega
  clear hq hn
  have hh : (p.x ≥ 36 ∧ p.y ≤ -36 ∧ p.x-p.z ≥ 55 ∧ p.z-p.y ≥ 55) ∨
      (p.x ≥ 36 ∧ p.z ≤ -36 ∧ p.x-p.y ≥ 55 ∧ p.y-p.z ≥ 55) ∨
      (p.y ≥ 36 ∧ p.x ≤ -36 ∧ p.y-p.z ≥ 55 ∧ p.z-p.x ≥ 55) ∨
      (p.y ≥ 36 ∧ p.z ≤ -36 ∧ p.y-p.x ≥ 55 ∧ p.x-p.z ≥ 55) ∨
      (p.z ≥ 36 ∧ p.x ≤ -36 ∧ p.z-p.y ≥ 55 ∧ p.y-p.x ≥ 55) ∨
      (p.z ≥ 36 ∧ p.y ≤ -36 ∧ p.z-p.x ≥ 55 ∧ p.x-p.y ≥ 55) ∨
      (p.x ≥ 65 ∧ p.y ≤ -22 ∧ p.z ≤ -22) ∨
      (p.x ≤ -65 ∧ p.y ≥ 22 ∧ p.z ≥ 22) ∨
      (p.y ≥ 65 ∧ p.z ≤ -22 ∧ p.x ≤ -22) ∨
      (p.y ≤ -65 ∧ p.z ≥ 22 ∧ p.x ≥ 22) ∨
      (p.z ≥ 65 ∧ p.x ≤ -22 ∧ p.y ≤ -22) ∨
      (p.z ≤ -65 ∧ p.x ≥ 22 ∧ p.y ≥ 22) := by
    rcases big with h|h|h|h|h|h
    · by_cases a : p.y ≥ 22
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (?_))))))))))); omega
      by_cases c : p.y ≥ -21
      · refine Or.inr (Or.inl ?_); omega
      by_cases f : p.z ≥ 22
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))); omega
      by_cases g : p.z ≥ -21
      · refine Or.inl ?_; omega
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))); omega
    · by_cases a : p.z ≥ 22
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))); omega
      by_cases c : p.z ≥ -21
      · refine Or.inr (Or.inr (Or.inl ?_)); omega
      by_cases f : p.x ≥ 22
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (?_))))))))))); omega
      by_cases g : p.x ≥ -21
      · refine Or.inr (Or.inr (Or.inr (Or.inl ?_))); omega
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))); omega
    · by_cases a : p.x ≥ 22
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))); omega
      by_cases c : p.x ≥ -21
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))); omega
      by_cases f : p.y ≥ 22
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))); omega
      by_cases g : p.y ≥ -21
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))); omega
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))); omega
    · by_cases a : -p.y ≥ 22
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))); omega
      by_cases c : -p.y ≥ -21
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))); omega
      by_cases f : -p.z ≥ 22
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))); omega
      by_cases g : -p.z ≥ -21
      · refine Or.inr (Or.inr (Or.inl ?_)); omega
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))); omega
    · by_cases a : -p.z ≥ 22
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))); omega
      by_cases c : -p.z ≥ -21
      · refine Or.inl ?_; omega
      by_cases f : -p.x ≥ 22
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))); omega
      by_cases g : -p.x ≥ -21
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))); omega
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))); omega
    · by_cases a : -p.x ≥ 22
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))); omega
      by_cases c : -p.x ≥ -21
      · refine Or.inr (Or.inr (Or.inr (Or.inl ?_))); omega
      by_cases f : -p.y ≥ 22
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))); omega
      by_cases g : -p.y ≥ -21
      · refine Or.inr (Or.inl ?_); omega
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (?_))))))))))); omega
  rcases hh with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh
  · refine ⟨⟨30,-30,0⟩,fun u hu => ⟨Or.inl ⟨rfl,?_⟩,?_,?_⟩⟩ <;> simp only [near,sub,small] at * <;> omega
  · refine ⟨⟨30,0,-30⟩,fun u hu => ⟨Or.inr (Or.inl ⟨rfl,?_⟩),?_,?_⟩⟩ <;> simp only [near,sub,small] at * <;> omega
  · refine ⟨⟨-30,30,0⟩,fun u hu => ⟨Or.inr (Or.inr (Or.inl ⟨rfl,?_⟩)),?_,?_⟩⟩ <;> simp only [near,sub,small] at * <;> omega
  · refine ⟨⟨0,30,-30⟩,fun u hu => ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,?_⟩))),?_,?_⟩⟩ <;> simp only [near,sub,small] at * <;> omega
  · refine ⟨⟨-30,0,30⟩,fun u hu => ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,?_⟩)))),?_,?_⟩⟩ <;> simp only [near,sub,small] at * <;> omega
  · refine ⟨⟨0,-30,30⟩,fun u hu => ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,?_⟩))))),?_,?_⟩⟩ <;> simp only [near,sub,small] at * <;> omega
  · refine ⟨⟨30,-15,-15⟩,fun u hu => ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,?_⟩)))))),?_,?_⟩⟩ <;> simp only [near,sub,small] at * <;> omega
  · refine ⟨⟨-30,15,15⟩,fun u hu => ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,?_⟩))))))),?_,?_⟩⟩ <;> simp only [near,sub,small] at * <;> omega
  · refine ⟨⟨-15,30,-15⟩,fun u hu => ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,?_⟩)))))))),?_,?_⟩⟩ <;> simp only [near,sub,small] at * <;> omega
  · refine ⟨⟨15,-30,15⟩,fun u hu => ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,?_⟩))))))))),?_,?_⟩⟩ <;> simp only [near,sub,small] at * <;> omega
  · refine ⟨⟨-15,-15,30⟩,fun u hu => ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,?_⟩)))))))))),?_,?_⟩⟩ <;> simp only [near,sub,small] at * <;> omega
  · refine ⟨⟨15,15,-30⟩,fun u hu => ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl,?_⟩))))))))))),?_,?_⟩⟩ <;> simp only [near,sub,small] at * <;> omega

set_option maxHeartbeats 10000000 in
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

set_option maxHeartbeats 10000000 in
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

set_option maxHeartbeats 10000000 in
theorem moved (p d : P) : ∀ q, sub (sub q d) (sub p d) = sub q p := by
  intro q; simp only [sub,P.mk.injEq]; omega

set_option maxHeartbeats 10000000 in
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

set_option maxHeartbeats 10000000 in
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

set_option maxHeartbeats 10000000 in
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

/- 第 32 次转移之后，局部判定可移回八代之前，强归纳将初始核验推广到所有代。 -/
set_option maxHeartbeats 10000000 in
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

/- 仅用于加速有限核验。先逐点验证旧层的包围盒，再略去不可能
与新中心相距 6 以内的层。所有未被排除的层仍需逐点检查。 -/
def radius (p : P) : ℤ := max (max |p.x| |p.y|) |p.z|

def withinBox (m : ℕ) : Bool :=
  (layer m).all fun q => decide (4 * radius q ≤ 15 * (m : ℤ) + 9)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem checkedBoxes : (List.range 32).all withinBox = true := by decide +kernel

def separated (m : ℕ) (p : P) : Bool :=
  decide (m < 32 ∧ 15 * (m : ℤ) + 33 < 4 * radius p)

def unobstructed (n : ℕ) (p : P) : Bool :=
  (List.range n).all fun m =>
    separated m p || !((layer m).any fun q => hit (pos n) (pos m) (sub q p))

set_option maxHeartbeats 10000000 in
theorem box_separation {p q : P} {m : ℕ} (hq : q ∈ layer m)
    (hn : near (sub q p)) : separated m p ≠ true := by
  intro h
  simp only [separated, decide_eq_true_eq] at h
  have cert := List.all_eq_true.mp checkedBoxes m (List.mem_range.mpr h.1)
  unfold withinBox at cert
  have hq' := List.all_eq_true.mp cert q hq
  simp only [decide_eq_true_eq] at hq'
  simp only [near,sub] at hn
  have hqmax : |q.x| ≤ radius q ∧ |q.y| ≤ radius q ∧ |q.z| ≤ radius q := by
    unfold radius
    exact ⟨le_max_of_le_left (le_max_left _ _), le_max_of_le_left (le_max_right _ _),
      le_max_right _ _⟩
  rw [abs_le, abs_le, abs_le] at hqmax
  have hp : radius p ≤ radius q + 6 := by
    rw [radius, max_le_iff, max_le_iff, abs_le, abs_le, abs_le]
    omega
  omega

set_option maxHeartbeats 10000000 in
theorem unobstructed_clear {n : ℕ} {p : P} (hp : p ∈ layer n) (h : unobstructed n p = true) :
    clear n (past n) p = true := by
  rw [clear_iff]
  rintro ⟨m,hm,q,hq,t⟩
  have eq := (bounds _ _ hp).1
  have eq' := (bounds _ _ hq).1
  have hn := hit_near _ _ _ t (by simp only [plane,sub] at *; omega)
  unfold unobstructed at h
  have hh := List.all_eq_true.mp h m (List.mem_range.mpr hm)
  rcases Bool.or_eq_true_iff.mp hh with sep | ok
  · exact box_separation hq hn sep
  · have bad : ((layer m).any fun q => hit (pos n) (pos m) (sub q p)) = true :=
      List.any_eq_true.mpr ⟨q,hq,t⟩
    rw [bad] at ok
    contradiction

def tests (n : Nat) : List Bool :=
  let cs := candidates (n+1) (layer n)
  let v := layer (n+1)
  let ok := clear (n+1) (past (n+1))
  (cs.map fun p => v.contains p || !(ok p)) ++
  (v.map fun p => cs.contains p && unobstructed (n+1) p)
set_option maxHeartbeats 10000000 in
theorem tests_ok (n : Nat) (h : ∀ b ∈ tests n, b = true) : Valid n := by
  simp only [tests,List.mem_append,List.mem_map] at h
  intro p
  simp only [actual,grow,List.mem_filter]
  constructor
  · rintro ⟨h1,h2⟩
    have := h _ (.inl ⟨p,h1,rfl⟩)
    simpa [h2] using this
  · intro h1
    have := h _ (.inr ⟨p,h1,rfl⟩)
    have hc : p ∈ candidates (n+1) (layer n) ∧ unobstructed (n+1) p = true := by
      simpa using this
    exact ⟨hc.1, unobstructed_clear h1 hc.2⟩

def batch (n i : Nat) : Bool := (((tests n).drop (i*32)).take 32).all id
set_option maxHeartbeats 10000000 in
theorem cover (n m : Nat) (len : (tests n).length ≤ m*32)
    (h : ∀ i, i < m → batch n i = true) : Valid n := by
  apply tests_ok
  intro b hb
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hb
  have hh := h (j/32) (by omega)
  rw [batch,List.all_eq_true] at hh
  apply hh
  apply List.mem_iff_getElem.mpr
  refine ⟨j%32,by simp; omega,?_⟩
  simp only [List.getElem_take,List.getElem_drop]
  congr 1
  omega

/- 核对前 32 次转移的两个包含关系。 -/
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b0_0 : batch 0 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem base0 : Valid 0 := by
  apply cover 0 1 (by decide +kernel)
  intro j hj
  have hh : j = 0 := by omega
  rcases hh with rfl
  · exact b0_0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b1_0 : batch 1 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem base1 : Valid 1 := by
  apply cover 1 1 (by decide +kernel)
  intro j hj
  have hh : j = 0 := by omega
  rcases hh with rfl
  · exact b1_0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b2_0 : batch 2 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem base2 : Valid 2 := by
  apply cover 2 1 (by decide +kernel)
  intro j hj
  have hh : j = 0 := by omega
  rcases hh with rfl
  · exact b2_0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b3_0 : batch 3 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b3_1 : batch 3 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem base3 : Valid 3 := by
  apply cover 3 2 (by decide +kernel)
  intro j hj
  have hh : j = 0 ∨ j = 1 := by omega
  rcases hh with rfl | rfl
  · exact b3_0
  · exact b3_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b4_0 : batch 4 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b4_1 : batch 4 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem base4 : Valid 4 := by
  apply cover 4 2 (by decide +kernel)
  intro j hj
  have hh : j = 0 ∨ j = 1 := by omega
  rcases hh with rfl | rfl
  · exact b4_0
  · exact b4_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b5_0 : batch 5 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b5_1 : batch 5 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b5_2 : batch 5 2 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem base5 : Valid 5 := by
  apply cover 5 3 (by decide +kernel)
  intro j hj
  have hh : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hh with rfl | rfl | rfl
  · exact b5_0
  · exact b5_1
  · exact b5_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b6_0 : batch 6 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b6_1 : batch 6 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b6_2 : batch 6 2 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem base6 : Valid 6 := by
  apply cover 6 3 (by decide +kernel)
  intro j hj
  have hh : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hh with rfl | rfl | rfl
  · exact b6_0
  · exact b6_1
  · exact b6_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b7_0 : batch 7 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b7_1 : batch 7 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b7_2 : batch 7 2 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem base7 : Valid 7 := by
  apply cover 7 3 (by decide +kernel)
  intro j hj
  have hh : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hh with rfl | rfl | rfl
  · exact b7_0
  · exact b7_1
  · exact b7_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b8_0 : batch 8 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b8_1 : batch 8 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b8_2 : batch 8 2 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b8_3 : batch 8 3 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem base8 : Valid 8 := by
  apply cover 8 4 (by decide +kernel)
  intro j hj
  have hh : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hh with rfl | rfl | rfl | rfl
  · exact b8_0
  · exact b8_1
  · exact b8_2
  · exact b8_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b9_0 : batch 9 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b9_1 : batch 9 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b9_2 : batch 9 2 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b9_3 : batch 9 3 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b9_4 : batch 9 4 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem base9 : Valid 9 := by
  apply cover 9 5 (by decide +kernel)
  intro j hj
  have hh : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl
  · exact b9_0
  · exact b9_1
  · exact b9_2
  · exact b9_3
  · exact b9_4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b10_0 : batch 10 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b10_1 : batch 10 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b10_2 : batch 10 2 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b10_3 : batch 10 3 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b10_4 : batch 10 4 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b10_5 : batch 10 5 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem base10 : Valid 10 := by
  apply cover 10 6 (by decide +kernel)
  intro j hj
  have hh : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl
  · exact b10_0
  · exact b10_1
  · exact b10_2
  · exact b10_3
  · exact b10_4
  · exact b10_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b11_0 : batch 11 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b11_1 : batch 11 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b11_2 : batch 11 2 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b11_3 : batch 11 3 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b11_4 : batch 11 4 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b11_5 : batch 11 5 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b11_6 : batch 11 6 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem base11 : Valid 11 := by
  apply cover 11 7 (by decide +kernel)
  intro j hj
  have hh : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b11_0
  · exact b11_1
  · exact b11_2
  · exact b11_3
  · exact b11_4
  · exact b11_5
  · exact b11_6

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b12_0 : batch 12 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b12_1 : batch 12 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b12_2 : batch 12 2 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b12_3 : batch 12 3 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b12_4 : batch 12 4 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b12_5 : batch 12 5 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem base12 : Valid 12 := by
  apply cover 12 6 (by decide +kernel)
  intro j hj
  have hh : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl
  · exact b12_0
  · exact b12_1
  · exact b12_2
  · exact b12_3
  · exact b12_4
  · exact b12_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b13_0 : batch 13 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b13_1 : batch 13 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b13_2 : batch 13 2 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b13_3 : batch 13 3 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b13_4 : batch 13 4 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b13_5 : batch 13 5 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b13_6 : batch 13 6 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem base13 : Valid 13 := by
  apply cover 13 7 (by decide +kernel)
  intro j hj
  have hh : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b13_0
  · exact b13_1
  · exact b13_2
  · exact b13_3
  · exact b13_4
  · exact b13_5
  · exact b13_6

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b14_0 : batch 14 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b14_1 : batch 14 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b14_2 : batch 14 2 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b14_3 : batch 14 3 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b14_4 : batch 14 4 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b14_5 : batch 14 5 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem base14 : Valid 14 := by
  apply cover 14 6 (by decide +kernel)
  intro j hj
  have hh : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl
  · exact b14_0
  · exact b14_1
  · exact b14_2
  · exact b14_3
  · exact b14_4
  · exact b14_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b15_0 : batch 15 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b15_1 : batch 15 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b15_2 : batch 15 2 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b15_3 : batch 15 3 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b15_4 : batch 15 4 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b15_5 : batch 15 5 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b15_6 : batch 15 6 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem base15 : Valid 15 := by
  apply cover 15 7 (by decide +kernel)
  intro j hj
  have hh : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b15_0
  · exact b15_1
  · exact b15_2
  · exact b15_3
  · exact b15_4
  · exact b15_5
  · exact b15_6

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b16_0 : batch 16 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b16_1 : batch 16 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b16_2 : batch 16 2 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b16_3 : batch 16 3 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b16_4 : batch 16 4 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b16_5 : batch 16 5 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b16_6 : batch 16 6 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem base16 : Valid 16 := by
  apply cover 16 7 (by decide +kernel)
  intro j hj
  have hh : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b16_0
  · exact b16_1
  · exact b16_2
  · exact b16_3
  · exact b16_4
  · exact b16_5
  · exact b16_6

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b17_0 : batch 17 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b17_1 : batch 17 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b17_2 : batch 17 2 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b17_3 : batch 17 3 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b17_4 : batch 17 4 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b17_5 : batch 17 5 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b17_6 : batch 17 6 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b17_7 : batch 17 7 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b17_8 : batch 17 8 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem base17 : Valid 17 := by
  apply cover 17 9 (by decide +kernel)
  intro j hj
  have hh : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b17_0
  · exact b17_1
  · exact b17_2
  · exact b17_3
  · exact b17_4
  · exact b17_5
  · exact b17_6
  · exact b17_7
  · exact b17_8

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b18_0 : batch 18 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b18_1 : batch 18 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b18_2 : batch 18 2 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b18_3 : batch 18 3 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b18_4 : batch 18 4 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b18_5 : batch 18 5 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b18_6 : batch 18 6 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b18_7 : batch 18 7 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b18_8 : batch 18 8 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem base18 : Valid 18 := by
  apply cover 18 9 (by decide +kernel)
  intro j hj
  have hh : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b18_0
  · exact b18_1
  · exact b18_2
  · exact b18_3
  · exact b18_4
  · exact b18_5
  · exact b18_6
  · exact b18_7
  · exact b18_8

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b19_0 : batch 19 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b19_1 : batch 19 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b19_2 : batch 19 2 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b19_3 : batch 19 3 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b19_4 : batch 19 4 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b19_5 : batch 19 5 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b19_6 : batch 19 6 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b19_7 : batch 19 7 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b19_8 : batch 19 8 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b19_9 : batch 19 9 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b19_10 : batch 19 10 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem base19 : Valid 19 := by
  apply cover 19 11 (by decide +kernel)
  intro j hj
  have hh : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b19_0
  · exact b19_1
  · exact b19_2
  · exact b19_3
  · exact b19_4
  · exact b19_5
  · exact b19_6
  · exact b19_7
  · exact b19_8
  · exact b19_9
  · exact b19_10

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b20_0 : batch 20 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b20_1 : batch 20 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b20_2 : batch 20 2 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b20_3 : batch 20 3 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b20_4 : batch 20 4 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b20_5 : batch 20 5 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b20_6 : batch 20 6 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b20_7 : batch 20 7 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b20_8 : batch 20 8 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem base20 : Valid 20 := by
  apply cover 20 9 (by decide +kernel)
  intro j hj
  have hh : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b20_0
  · exact b20_1
  · exact b20_2
  · exact b20_3
  · exact b20_4
  · exact b20_5
  · exact b20_6
  · exact b20_7
  · exact b20_8

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b21_0 : batch 21 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b21_1 : batch 21 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b21_2 : batch 21 2 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b21_3 : batch 21 3 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b21_4 : batch 21 4 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b21_5 : batch 21 5 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b21_6 : batch 21 6 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b21_7 : batch 21 7 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b21_8 : batch 21 8 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b21_9 : batch 21 9 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b21_10 : batch 21 10 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem base21 : Valid 21 := by
  apply cover 21 11 (by decide +kernel)
  intro j hj
  have hh : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b21_0
  · exact b21_1
  · exact b21_2
  · exact b21_3
  · exact b21_4
  · exact b21_5
  · exact b21_6
  · exact b21_7
  · exact b21_8
  · exact b21_9
  · exact b21_10

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b22_0 : batch 22 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b22_1 : batch 22 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b22_2 : batch 22 2 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b22_3 : batch 22 3 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b22_4 : batch 22 4 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b22_5 : batch 22 5 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b22_6 : batch 22 6 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b22_7 : batch 22 7 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b22_8 : batch 22 8 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem base22 : Valid 22 := by
  apply cover 22 9 (by decide +kernel)
  intro j hj
  have hh : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b22_0
  · exact b22_1
  · exact b22_2
  · exact b22_3
  · exact b22_4
  · exact b22_5
  · exact b22_6
  · exact b22_7
  · exact b22_8

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b23_0 : batch 23 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b23_1 : batch 23 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b23_2 : batch 23 2 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b23_3 : batch 23 3 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b23_4 : batch 23 4 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b23_5 : batch 23 5 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b23_6 : batch 23 6 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b23_7 : batch 23 7 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b23_8 : batch 23 8 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b23_9 : batch 23 9 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b23_10 : batch 23 10 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem base23 : Valid 23 := by
  apply cover 23 11 (by decide +kernel)
  intro j hj
  have hh : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b23_0
  · exact b23_1
  · exact b23_2
  · exact b23_3
  · exact b23_4
  · exact b23_5
  · exact b23_6
  · exact b23_7
  · exact b23_8
  · exact b23_9
  · exact b23_10

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b24_0 : batch 24 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b24_1 : batch 24 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b24_2 : batch 24 2 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b24_3 : batch 24 3 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b24_4 : batch 24 4 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b24_5 : batch 24 5 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b24_6 : batch 24 6 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b24_7 : batch 24 7 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b24_8 : batch 24 8 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b24_9 : batch 24 9 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem base24 : Valid 24 := by
  apply cover 24 10 (by decide +kernel)
  intro j hj
  have hh : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b24_0
  · exact b24_1
  · exact b24_2
  · exact b24_3
  · exact b24_4
  · exact b24_5
  · exact b24_6
  · exact b24_7
  · exact b24_8
  · exact b24_9

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b25_0 : batch 25 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b25_1 : batch 25 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b25_2 : batch 25 2 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b25_3 : batch 25 3 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b25_4 : batch 25 4 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b25_5 : batch 25 5 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b25_6 : batch 25 6 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b25_7 : batch 25 7 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b25_8 : batch 25 8 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b25_9 : batch 25 9 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b25_10 : batch 25 10 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b25_11 : batch 25 11 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b25_12 : batch 25 12 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem base25 : Valid 25 := by
  apply cover 25 13 (by decide +kernel)
  intro j hj
  have hh : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b25_0
  · exact b25_1
  · exact b25_2
  · exact b25_3
  · exact b25_4
  · exact b25_5
  · exact b25_6
  · exact b25_7
  · exact b25_8
  · exact b25_9
  · exact b25_10
  · exact b25_11
  · exact b25_12

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b26_0 : batch 26 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b26_1 : batch 26 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b26_2 : batch 26 2 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b26_3 : batch 26 3 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b26_4 : batch 26 4 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b26_5 : batch 26 5 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b26_6 : batch 26 6 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b26_7 : batch 26 7 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b26_8 : batch 26 8 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b26_9 : batch 26 9 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b26_10 : batch 26 10 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b26_11 : batch 26 11 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b26_12 : batch 26 12 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem base26 : Valid 26 := by
  apply cover 26 13 (by decide +kernel)
  intro j hj
  have hh : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b26_0
  · exact b26_1
  · exact b26_2
  · exact b26_3
  · exact b26_4
  · exact b26_5
  · exact b26_6
  · exact b26_7
  · exact b26_8
  · exact b26_9
  · exact b26_10
  · exact b26_11
  · exact b26_12

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b27_0 : batch 27 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b27_1 : batch 27 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b27_2 : batch 27 2 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b27_3 : batch 27 3 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b27_4 : batch 27 4 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b27_5 : batch 27 5 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b27_6 : batch 27 6 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b27_7 : batch 27 7 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b27_8 : batch 27 8 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b27_9 : batch 27 9 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b27_10 : batch 27 10 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b27_11 : batch 27 11 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b27_12 : batch 27 12 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b27_13 : batch 27 13 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b27_14 : batch 27 14 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem base27 : Valid 27 := by
  apply cover 27 15 (by decide +kernel)
  intro j hj
  have hh : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b27_0
  · exact b27_1
  · exact b27_2
  · exact b27_3
  · exact b27_4
  · exact b27_5
  · exact b27_6
  · exact b27_7
  · exact b27_8
  · exact b27_9
  · exact b27_10
  · exact b27_11
  · exact b27_12
  · exact b27_13
  · exact b27_14

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b28_0 : batch 28 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b28_1 : batch 28 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b28_2 : batch 28 2 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b28_3 : batch 28 3 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b28_4 : batch 28 4 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b28_5 : batch 28 5 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b28_6 : batch 28 6 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b28_7 : batch 28 7 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b28_8 : batch 28 8 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b28_9 : batch 28 9 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b28_10 : batch 28 10 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b28_11 : batch 28 11 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem base28 : Valid 28 := by
  apply cover 28 12 (by decide +kernel)
  intro j hj
  have hh : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b28_0
  · exact b28_1
  · exact b28_2
  · exact b28_3
  · exact b28_4
  · exact b28_5
  · exact b28_6
  · exact b28_7
  · exact b28_8
  · exact b28_9
  · exact b28_10
  · exact b28_11

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b29_0 : batch 29 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b29_1 : batch 29 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b29_2 : batch 29 2 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b29_3 : batch 29 3 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b29_4 : batch 29 4 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b29_5 : batch 29 5 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b29_6 : batch 29 6 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b29_7 : batch 29 7 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b29_8 : batch 29 8 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b29_9 : batch 29 9 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b29_10 : batch 29 10 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b29_11 : batch 29 11 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b29_12 : batch 29 12 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b29_13 : batch 29 13 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b29_14 : batch 29 14 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem base29 : Valid 29 := by
  apply cover 29 15 (by decide +kernel)
  intro j hj
  have hh : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b29_0
  · exact b29_1
  · exact b29_2
  · exact b29_3
  · exact b29_4
  · exact b29_5
  · exact b29_6
  · exact b29_7
  · exact b29_8
  · exact b29_9
  · exact b29_10
  · exact b29_11
  · exact b29_12
  · exact b29_13
  · exact b29_14

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b30_0 : batch 30 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b30_1 : batch 30 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b30_2 : batch 30 2 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b30_3 : batch 30 3 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b30_4 : batch 30 4 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b30_5 : batch 30 5 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b30_6 : batch 30 6 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b30_7 : batch 30 7 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b30_8 : batch 30 8 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b30_9 : batch 30 9 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b30_10 : batch 30 10 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b30_11 : batch 30 11 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b30_12 : batch 30 12 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem base30 : Valid 30 := by
  apply cover 30 13 (by decide +kernel)
  intro j hj
  have hh : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b30_0
  · exact b30_1
  · exact b30_2
  · exact b30_3
  · exact b30_4
  · exact b30_5
  · exact b30_6
  · exact b30_7
  · exact b30_8
  · exact b30_9
  · exact b30_10
  · exact b30_11
  · exact b30_12

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b31_0 : batch 31 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b31_1 : batch 31 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b31_2 : batch 31 2 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b31_3 : batch 31 3 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b31_4 : batch 31 4 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b31_5 : batch 31 5 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b31_6 : batch 31 6 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b31_7 : batch 31 7 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b31_8 : batch 31 8 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b31_9 : batch 31 9 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b31_10 : batch 31 10 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b31_11 : batch 31 11 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b31_12 : batch 31 12 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b31_13 : batch 31 13 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem b31_14 : batch 31 14 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem base31 : Valid 31 := by
  apply cover 31 15 (by decide +kernel)
  intro j hj
  have hh : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b31_0
  · exact b31_1
  · exact b31_2
  · exact b31_3
  · exact b31_4
  · exact b31_5
  · exact b31_6
  · exact b31_7
  · exact b31_8
  · exact b31_9
  · exact b31_10
  · exact b31_11
  · exact b31_12
  · exact b31_13
  · exact b31_14

set_option maxHeartbeats 10000000 in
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

/- 同时归纳两个集合，证明候选中心表与实平面上的生长过程逐代一致。 -/
set_option maxHeartbeats 10000000 in
theorem realization (v : ∀ n, Valid n) (n : ℕ) :
    (∀ p, p ∈ (generation n).1 ↔ p ∈ layer n) ∧
    (∀ b, b ∈ (generation n).2 ↔ b ∈ past n) := by
  induction n with
  | zero =>
    simp [generation, past, layer, zero]
  | succ n ih =>
    have hist : ∀ b, b ∈ (generation (n+1)).2 ↔ b ∈ past (n+1) := by
      rintro ⟨q,s⟩
      simp only [generation, Set.mem_ofPred_eq, ih.1, ih.2, past, List.mem_append,
        tagged, List.mem_map, Prod.mk.injEq]
      simp [eq_comm]
    refine ⟨?_, hist⟩
    intro p
    rw [← v n p]
    change ((∃ q ∈ (generation n).1, ∃ d ∈ moves n, plus q d = p) ∧
      ¬ ∃ b ∈ (generation (n+1)).2, overlaps p b.1 (pos (n+1)) b.2) ↔ _
    have hm : moves n = steps (n+1) := (placements n).1.symm
    simp only [ih.1, hm, hist, actual, grow, List.mem_filter, candidates,
      List.mem_flatMap, List.mem_map, clear_iff]
    apply and_congr_right
    rintro ⟨q,hq,d,hd,rfl⟩
    have eq := (bounds _ _ hq).1
    have ed := (step_bound _ _ hd).2
    have ep : plane (plus q d) := by simp only [plane,plus] at *; omega
    apply not_congr
    constructor
    · rintro ⟨⟨b,s⟩,hb,ov⟩
      obtain ⟨m,hm',hb',rfl⟩ := (past_mem _ _ _).mp hb
      exact ⟨m,hm',b,hb',(collision_correct _ _ ep (bounds m b hb').1 _ _).mpr ov⟩
    · rintro ⟨m,hm',b,hb,t⟩
      exact ⟨(b,pos m),(past_mem _ _ _).mpr ⟨m,hm',hb,rfl⟩,
        (collision_correct _ _ ep (bounds m b hb).1 _ _).mp t⟩

set_option maxHeartbeats 10000000 in
theorem exact_layer (n : ℕ) : (generation n).1 = ↑(layer n).toFinset := by
  ext p
  simp only [Finset.mem_coe, List.mem_toFinset, (realization (validity initial) n).1]

set_option maxHeartbeats 10000000 in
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

/- 以下幂级数计算改编自 open-math-agents PR 54442。先对任意满足递推且
具有给定前十四项的序列证明等式，最后由几何计数逐一提供这些条件。 -/
namespace Barker
open PowerSeries
set_option maxHeartbeats 10000000 in
theorem series_eq (a : ℕ → ℤ)
    (recurrent : ∀ n : ℕ, 13 < n → a n = a (n-2) + a (n-8) - a (n-10))
    (h0 : a 0 = 1)
    (h1 : a 1 = 3)
    (h2 : a 2 = 6)
    (h3 : a 3 = 9)
    (h4 : a 4 = 12)
    (h5 : a 5 = 18)
    (h6 : a 6 = 15)
    (h7 : a 7 = 21)
    (h8 : a 8 = 21)
    (h9 : a 9 = 36)
    (h10 : a 10 = 39)
    (h11 : a 11 = 54)
    (h12 : a 12 = 36)
    (h13 : a 13 = 54) :
    PowerSeries.mk a *
      ((X - 1)^2 * (X + 1)^2 * (X^2+1) * (X^4+1)) =
    -(9 * X ^ 13 + 9 * X ^ 12 - 12 * X ^ 11 - 13 * X ^ 10 - 12 * X ^ 9 - 5 * X ^ 8 -
        3 * X ^ 7 - 3 * X ^ 6 - 9 * X ^ 5 - 6 * X ^ 4 - 6 * X ^ 3 - 5 * X ^ 2 - 3 * X - 1) := by
  have den : ((X - 1)^2 * (X + 1)^2 * (X^2+1) * (X^4+1) : PowerSeries ℤ) =
      1 - X^2 - X^8 + X^10 := by ring
  have num : (-(9 * X ^ 13 + 9 * X ^ 12 - 12 * X ^ 11 - 13 * X ^ 10 - 12 * X ^ 9 - 5 * X ^ 8 -
        3 * X ^ 7 - 3 * X ^ 6 - 9 * X ^ 5 - 6 * X ^ 4 - 6 * X ^ 3 - 5 * X ^ 2 - 3 * X - 1) : PowerSeries ℤ) =
    C (1 : ℤ) * (X : PowerSeries ℤ)^0 + C (3 : ℤ) * (X : PowerSeries ℤ)^1 + C (5 : ℤ) * (X : PowerSeries ℤ)^2 + C (6 : ℤ) * (X : PowerSeries ℤ)^3 + C (6 : ℤ) * (X : PowerSeries ℤ)^4 + C (9 : ℤ) * (X : PowerSeries ℤ)^5 + C (3 : ℤ) * (X : PowerSeries ℤ)^6 + C (3 : ℤ) * (X : PowerSeries ℤ)^7 + C (5 : ℤ) * (X : PowerSeries ℤ)^8 + C (12 : ℤ) * (X : PowerSeries ℤ)^9 + C (13 : ℤ) * (X : PowerSeries ℤ)^10 + C (12 : ℤ) * (X : PowerSeries ℤ)^11 + C (-9 : ℤ) * (X : PowerSeries ℤ)^12 + C (-9 : ℤ) * (X : PowerSeries ℤ)^13 := by simp; ring
  rw [den,num]
  refine PowerSeries.ext fun n => ?_
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_C]
  by_cases h : n ≤ 13
  · interval_cases n <;> norm_num [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13]
  · have hr := recurrent n (by omega)
    have h2 : 2 ≤ n := by omega
    have h8 : 8 ≤ n := by omega
    have h10 : 10 ≤ n := by omega
    simp only [if_pos h2, if_pos h8, if_pos h10]
    have hb : ∀ k ≤ 13, n-k ≠ 0 := by omega
    simp (disch := omega) only [hb, if_false, add_zero, if_pos]
    omega

end Barker

open Growth PowerSeries

set_option maxHeartbeats 10000000 in
theorem count (n : ℕ) : a n = ((layer n).length : ℤ) := by
  unfold a
  rw [exact_layer, Set.ncard_coe_finset, List.toFinset_card_of_nodup (distinct n)]

set_option maxHeartbeats 10000000 in
theorem eight (n : ℕ) (hn : 4 ≤ n) :
    a (n+8) = a n + if n%2 = 0 then 24 else 36 := by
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

set_option maxHeartbeats 10000000 in
theorem recurrent (n : ℕ) (hn : 13 < n) :
    a n = a (n-2) + a (n-8) - a (n-10) := by
  have u := eight (n-8) (by omega)
  have v := eight (n-10) (by omega)
  rw [show n-8+8=n by omega,show (n-8)%2=(n-10)%2 by omega] at u
  rw [show n-10+8=n-2 by omega] at v
  omega

end OMA.S_oeis_a261956_c2

open OMA.S_oeis_a261956_c2

set_option maxHeartbeats 10000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a261956_c2.main := by
  refine ⟨?_, recurrent⟩
  apply Barker.series_eq a recurrent <;> rw [OMA.S_oeis_a261956_c2.count] <;> decide +kernel
