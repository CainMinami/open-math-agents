import OMAStatements.S_oeis_a289233_c2

/-!
下界采用 Jon E. Schoenfield 在 https://oeis.org/A289233 中给出的分块递推。
上界用有限置换直接证明 Conway–Lagarias 完全铺砌判据的必要性
（Tiling with Polyominoes and Combinatorial Group Theory, Theorem 1.1）。

把坐标 (x,y) 对应到左下角为 (x,y) 的单位方格，两类三角形就变成两类 L 形块。
在方格边上向右走记作 a，向上走记作 b，大写字母表示反向。两种块的边界词
分别为 aabAbABB 和 AABaBabb。下面给出使这两个词都作用为恒等的 16 状态表。
为避免对任意区域进行边界归纳，先为块内的边补上标号，再逐行应用方格交换律。
-/

open OMA.S_oeis_a289233_c2
namespace TriPacking

/- 给格点对应的方格边标上置换。向右、向上分别用 A、B，
只有同一块内部的边改变标号。下面的有限表使每个方格的两条路径作用相同。 -/
abbrev State := Fin 16
abbrev Edge := ℕ → ℕ → State → State

def A : State → State := ![1,4,0,8,10,11,2,14,3,7,6,5,13,15,12,9]
def B : State → State := ![0,2,5,1,8,12,13,3,9,4,15,6,7,11,14,10]
def Ai : State → State := ![2,0,6,8,1,11,10,9,3,15,4,5,14,12,7,13]
def Bi : State → State := ![0,3,1,7,9,2,11,12,4,8,15,13,5,6,14,10]
def D (s : State) := Ai (B s)
def H₀ (s : State) := Bi (A (B s))
def V₀ (s : State) := Ai (B (A s))
def H₁ (s : State) := B (A (Bi s))
def V₁ (s : State) := A (B (Ai s))

set_option maxHeartbeats 2000000 in
lemma table : ∀ s : State,
    V₀ (A s) = H₀ (B s) ∧ B (A s) = A (V₀ s) ∧ B (H₀ s) = A (B s) ∧
    B (H₁ s) = A (V₁ s) ∧ B (A s) = H₁ (B s) ∧ V₁ (A s) = A (B s) ∧
    Ai (A s) = s ∧ A^[12] s = s ∧ D^[12] s = s := by decide +kernel

def Flat (l : List Point) (h v : Edge) : Prop :=
  (∀ x y, h x y = A ∨ (0 < y ∧ (x,y) ∈ l ∧ (x,y-1) ∈ l)) ∧
  (∀ x y, v x y = B ∨ (0 < x ∧ (x,y) ∈ l ∧ (x-1,y) ∈ l)) ∧
  ∀ x y, (x,y) ∈ l → ∀ s, v (x+1) y (h x y s) = h x (y+1) (v x y s)

def Labelled (l : List Point) : Prop := ∃ h v, Flat l h v

lemma one (t : Tile) : Labelled (vertices t) := by
  obtain ⟨i,j,b⟩ := t
  cases b
  · refine ⟨fun x y => if x = i ∧ y = j+1 then H₀ else A,
      fun x y => if x = i+1 ∧ y = j then V₀ else B, ?_, ?_, ?_⟩
    · intro x y
      dsimp only
      split
      · next e => obtain ⟨rfl,rfl⟩ := e; simp [vertices]
      · exact Or.inl rfl
    · intro x y
      dsimp only
      split
      · next e => obtain ⟨rfl,rfl⟩ := e; simp [vertices]
      · exact Or.inl rfl
    · intro x y e s
      obtain ⟨u,w,z,_⟩ := table s
      simp [vertices] at e
      rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [u,w,z]
  · refine ⟨fun x y => if x = i+1 ∧ y = j+1 then H₁ else A,
      fun x y => if x = i+1 ∧ y = j+1 then V₁ else B, ?_, ?_, ?_⟩
    · intro x y
      dsimp only
      split
      · next e => obtain ⟨rfl,rfl⟩ := e; simp [vertices]
      · exact Or.inl rfl
    · intro x y
      dsimp only
      split
      · next e => obtain ⟨rfl,rfl⟩ := e; simp [vertices]
      · exact Or.inl rfl
    · intro x y e s
      obtain ⟨_,_,_,u,w,z,_⟩ := table s
      simp [vertices] at e
      rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [u,w,z]

lemma outside {l : List Point} {h v : Edge} (f : Flat l h v) {x y : ℕ}
    (e : (x,y) ∉ l) : h x y = A ∧ v x y = B ∧ h x (y+1) = A ∧ v (x+1) y = B :=
  ⟨(f.1 x y).resolve_right fun c => e c.2.1,
   (f.2.1 x y).resolve_right fun c => e c.2.1,
   (f.1 x (y+1)).resolve_right fun c => e c.2.2,
   (f.2.1 (x+1) y).resolve_right fun c => e c.2.2⟩

lemma joinLabels {l r : List Point} (hl : Labelled l) (hr : Labelled r)
    (d : ∀ a ∈ l, ∀ b ∈ r, a ≠ b) : Labelled (l ++ r) := by
  classical
  obtain ⟨h,v,f⟩ := hl
  obtain ⟨h',v',g⟩ := hr
  refine ⟨fun x y => if h x y = A then h' x y else h x y,
    fun x y => if v x y = B then v' x y else v x y, ?_, ?_, ?_⟩
  · intro x y
    simp only [List.mem_append]
    split
    · have := g.1 x y
      tauto
    · have := f.1 x y
      tauto
  · intro x y
    simp only [List.mem_append]
    split
    · have := g.2.1 x y
      tauto
    · have := f.2.1 x y
      tauto
  · intro x y e s
    rcases List.mem_append.mp e with el | er
    · obtain ⟨a,b,c,k⟩ := outside g (x := x) (y := y) (fun m => d _ el _ m rfl)
      have iteEq (u w : State → State) : (if u = w then w else u) = u := by
        split <;> first | rfl | exact Eq.symm (by assumption)
      simpa [a,b,c,k,iteEq] using f.2.2 x y el s
    · obtain ⟨a,b,c,k⟩ := outside f (x := x) (y := y) (fun m => d _ m _ er rfl)
      simpa [a,b,c,k] using g.2.2 x y er s

lemma labels (ts : List Tile) (hd : (covered ts).Nodup) : Labelled (covered ts) := by
  induction ts with
  | nil => exact ⟨fun _ _ => A, fun _ _ => B, by simp [Flat, covered]⟩
  | cons t ts ih =>
    change (vertices t ++ covered ts).Nodup at hd
    obtain ⟨_,h,d⟩ := List.nodup_append.mp hd
    exact joinLabels (one t) (ih h) d

/- 逐行交换向右、向上两步。第 y 行的宽度为 n-y，右端每上升
一行需退回一步，故状态按 D 更新。 -/
def walk (h : Edge) (y : ℕ) : ℕ → State
  | 0 => 0
  | k+1 => h k y (walk h y k)

lemma across {l : List Point} {h v : Edge} (f : Flat l h v) (y k : ℕ)
    (e : ∀ i < k, (i,y) ∈ l) : v k y (walk h y k) = walk h (y+1) k := by
  induction k with
  | zero =>
    have hv : v 0 y = B := (f.2.1 0 y).resolve_right fun z => by omega
    rw [hv]
    rfl
  | succ k ih =>
    rw [walk, f.2.2 k y (e k (by omega)), ih (fun i hi => e i (by omega)), walk]

lemma boundary {l : List Point} {h v : Edge} (f : Flat l h v) {n : ℕ}
    (full : ∀ x y, (x,y) ∈ l ↔ x + y < n) :
    D^[n] (A^[n] 0) = 0 := by
  have bottom (k : ℕ) : walk h 0 k = A^[k] 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hh : h k 0 = A := (f.1 k 0).resolve_right fun z => by omega
      rw [walk, hh, ih, Function.iterate_succ_apply']
  have row (y k : ℕ) (e : k + y = n) : walk h y k = D^[y] (A^[n] 0) := by
    induction y generalizing k with
    | zero => simpa [show k = n by omega] using bottom k
    | succ y ih =>
      have hv : v (k+1) y = B :=
        (f.2.1 _ _).resolve_right fun z => by have := (full _ _).mp z.2.1; omega
      have hh : h k (y+1) = A :=
        (f.1 _ _).resolve_right fun z => by have := (full _ _).mp z.2.1; omega
      have step := across f y (k+1) (fun i hi => (full _ _).mpr (by omega))
      rw [hv, show walk h (y+1) (k+1) = h k (y+1) (walk h (y+1) k) from rfl, hh] at step
      rw [Function.iterate_succ_apply', ← ih (k+1) (by omega)]
      unfold D
      rw [step, (table _).2.2.2.2.2.2.1]
  exact (row n 0 (by omega)).symm

lemma period (u : State → State) (hu : ∀ s, u^[12] s = s) (n : ℕ) (s : State) :
    u^[n] s = u^[n%12] s := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n < 12
    · rw [Nat.mod_eq_of_lt e]
    obtain ⟨m,rfl⟩ : ∃ m, n = m+12 := ⟨n-12, by omega⟩
    rw [Function.iterate_add_apply, hu, ih m (by omega), show (m+12)%12 = m%12 by omega]

lemma permitted {n : ℕ} (hb : D^[n] (A^[n] 0) = 0) :
    n % 12 = 0 ∨ n % 12 = 2 ∨ n % 12 = 9 ∨ n % 12 = 11 := by
  rw [period D (fun s => (table s).2.2.2.2.2.2.2.2),
      period A (fun s => (table s).2.2.2.2.2.2.2.1)] at hb
  have test : ∀ k : Fin 12, D^[k.val] (A^[k.val] 0) = 0 →
      k.val = 0 ∨ k.val = 2 ∨ k.val = 9 ∨ k.val = 11 := by decide +kernel
  exact test ⟨n%12, by omega⟩ hb

def grid (n : ℕ) : Finset Point :=
  (Finset.range n).biUnion (fun i => Finset.HasAntidiagonal.antidiagonal i)

lemma grid_mem (n : ℕ) (p : Point) : p ∈ grid n ↔ p.1 + p.2 < n := by
  simp [grid]

lemma grid_size (n : ℕ) : 2 * (grid n).card = n * (n+1) := by
  have pair : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint
      (fun i => Finset.HasAntidiagonal.antidiagonal i) := by
    intro i _ j _ ne
    exact Finset.disjoint_left.mpr fun p h k =>
      ne ((Finset.HasAntidiagonal.mem_antidiagonal.mp h).symm.trans (Finset.HasAntidiagonal.mem_antidiagonal.mp k))
  unfold grid
  rw [Finset.card_biUnion pair]
  simp only [Finset.Nat.card_antidiagonal]
  clear pair
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

lemma length_cov (ts : List Tile) : (covered ts).length = 3 * ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change (vertices t ++ covered ts).length = _
    have e : (vertices t).length = 3 := by obtain ⟨x,y,b⟩ := t; rfl
    rw [List.length_append, e, ih, List.length_cons]
    omega

def target (n : ℕ) := (n * (n+1) - ((n+3)%12)/6) / 6

lemma upper {n : ℕ} {ts : List Tile} (ht : packing n ts) : ts.length ≤ target n := by
  have sub : (covered ts).toFinset ⊆ grid n := by
    intro p hp
    exact (grid_mem n p).mpr (ht.2 p (List.mem_toFinset.mp hp))
  have hsize := grid_size n
  have len := (List.toFinset_card_of_nodup ht.1).trans (length_cov ts)
  have le := Finset.card_le_card sub
  unfold target
  by_cases eq : (covered ts).toFinset.card = (grid n).card
  · have e := Finset.eq_of_subset_of_card_le sub eq.ge
    have full (x y : ℕ) : (x,y) ∈ covered ts ↔ x+y < n := by
      rw [← List.mem_toFinset, e, grid_mem]
    obtain ⟨h,v,f⟩ := labels ts ht.1
    have := permitted (boundary f full)
    omega
  · omega

/- 平移与拼接。R、S 是两块区域，d 是第二块的平移向量。 -/
def Fits (R : Point → Prop) (k : ℕ) : Prop :=
  ∃ ts : List Tile, (covered ts).Nodup ∧ (∀ p ∈ covered ts, R p) ∧ ts.length = k

def move (d p : Point) : Point := (d.1+p.1, d.2+p.2)
def moveTile (d : Point) (t : Tile) : Tile := (d.1+t.1, d.2+t.2.1, t.2.2)

lemma move_cov (d : Point) (ts : List Tile) :
    covered (ts.map (moveTile d)) = (covered ts).map (move d) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change vertices (moveTile d t) ++ covered (ts.map (moveTile d)) =
      (vertices t ++ covered ts).map (move d)
    rw [List.map_append, ih]
    obtain ⟨x,y,b⟩ := t
    cases b <;> simp [vertices, moveTile, move, Nat.add_assoc]

lemma stack {R S T : Point → Prop} {j k : ℕ} (u : Fits R j) (w : Fits S k) (d : Point)
    (left : ∀ p, R p → T p) (right : ∀ p, S p → T (move d p))
    (sep : ∀ p, S p → ¬ R (move d p)) : Fits T (j+k) := by
  obtain ⟨a,ha,ra,la⟩ := u
  obtain ⟨b,hb,rb,lb⟩ := w
  have inj : Function.Injective (move d) := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ e
    simpa [move] using e
  refine ⟨a ++ b.map (moveTile d), ?_⟩
  have eq : covered (a ++ b.map (moveTile d)) = covered a ++ (covered b).map (move d) := by
    rw [← move_cov]
    simp [covered]
  rw [eq, List.nodup_append]
  refine ⟨⟨ha,hb.map inj,?_⟩,?_, by simp [la,lb]⟩
  · intro p hp q hq e
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
    exact sep z (rb z hz) (e ▸ ra p hp)
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact left _ (ra _ h)
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      exact right _ (rb _ hz)

def tri (n : ℕ) (p : Point) := p.1 + p.2 < n
def rect (n : ℕ) (p : Point) := p.1 < 12 ∧ p.2 < n

/- 基础情形的显式顶点不交证书。 -/
def base0 : List Tile := []
lemma small0 : Fits (tri 0) (target 0) := by
  refine ⟨base0, ?_⟩
  unfold tri
  decide +kernel

def base1 : List Tile := []
lemma small1 : Fits (tri 1) (target 1) := by
  refine ⟨base1, ?_⟩
  unfold tri
  decide +kernel

def base2 : List Tile := [(0,0,false)]
lemma small2 : Fits (tri 2) (target 2) := by
  refine ⟨base2, ?_⟩
  unfold tri
  decide +kernel

def base3 : List Tile := [(0,0,false)]
lemma small3 : Fits (tri 3) (target 3) := by
  refine ⟨base3, ?_⟩
  unfold tri
  decide +kernel

def base4 : List Tile := [(0,0,false), (0,2,false), (1,0,true)]
lemma small4 : Fits (tri 4) (target 4) := by
  refine ⟨base4, ?_⟩
  unfold tri
  decide +kernel

def base5 : List Tile := [(0,0,false), (0,2,false), (1,0,true), (3,0,false)]
lemma small5 : Fits (tri 5) (target 5) := by
  refine ⟨base5, ?_⟩
  unfold tri
  decide +kernel

def base6 : List Tile := [(0,0,false), (0,2,false), (1,0,true), (3,0,false), (0,4,false),
  (1,2,true)]
lemma small6 : Fits (tri 6) (target 6) := by
  refine ⟨base6, ?_⟩
  unfold tri
  decide +kernel

def base7 : List Tile := [(0,0,false), (0,2,false), (1,0,true), (3,0,false), (0,3,true),
  (0,5,false), (2,3,false), (3,1,true), (5,0,false)]
lemma small7 : Fits (tri 7) (target 7) := by
  refine ⟨base7, ?_⟩
  unfold tri
  decide +kernel

def base8 : List Tile := [(0,0,false), (0,2,false), (1,0,true), (3,0,false), (0,4,false),
  (1,2,true), (3,2,false), (4,0,true), (0,6,false), (1,4,true), (6,0,false)]
lemma small8 : Fits (tri 8) (target 8) := by
  refine ⟨base8, ?_⟩
  unfold tri
  decide +kernel

def base9 : List Tile := [(0,0,false), (0,2,false), (1,0,true), (3,0,false), (0,4,false),
  (1,2,true), (3,1,true), (5,0,false), (0,5,true), (2,3,true), (0,7,false), (2,5,false),
  (4,3,false), (5,1,true), (7,0,false)]
lemma small9 : Fits (tri 9) (target 9) := by
  refine ⟨base9, ?_⟩
  unfold tri
  decide +kernel

def base10 : List Tile := [(0,0,false), (0,2,false), (1,0,true), (3,0,false), (0,4,false),
  (1,2,true), (3,2,false), (4,0,true), (0,6,false), (1,4,true), (6,0,false), (3,3,true),
  (0,8,false), (1,6,true), (3,5,false), (5,3,false), (6,1,true), (8,0,false)]
lemma small10 : Fits (tri 10) (target 10) := by
  refine ⟨base10, ?_⟩
  unfold tri
  decide +kernel

def base11 : List Tile := [(0,0,false), (0,2,false), (1,0,true), (3,0,false), (0,4,false),
  (1,2,true), (3,2,false), (4,0,true), (0,6,false), (1,4,true), (6,0,false), (3,3,true),
  (5,2,false), (0,7,true), (2,5,true), (7,0,true), (0,9,false), (2,7,false), (4,5,false),
  (5,3,true), (7,2,false), (9,0,false)]
lemma small11 : Fits (tri 11) (target 11) := by
  refine ⟨base11, ?_⟩
  unfold tri
  decide +kernel

def base12 : List Tile := [(0,0,false), (0,2,false), (1,0,true), (3,0,false), (0,4,false),
  (1,2,true), (3,2,false), (4,0,true), (0,6,false), (1,4,true), (6,0,false), (3,4,false),
  (4,2,true), (0,8,false), (1,6,true), (6,1,true), (8,0,false), (3,5,true), (5,3,true),
  (0,10,false), (1,8,true), (3,7,false), (5,5,false), (7,3,false), (8,1,true), (10,0,false)]
lemma small12 : Fits (tri 12) (target 12) := by
  refine ⟨base12, ?_⟩
  unfold tri
  decide +kernel

def base13 : List Tile := [(0,0,false), (0,2,false), (1,0,true), (3,0,false), (0,4,false),
  (1,2,true), (3,2,false), (4,0,true), (0,6,false), (1,4,true), (6,0,false), (3,4,false),
  (4,2,true), (0,8,false), (1,6,true), (6,2,false), (7,0,true), (3,5,true), (5,4,false),
  (9,0,false), (0,9,true), (2,7,true), (7,2,true), (0,11,false), (2,9,false), (4,7,false),
  (5,5,true), (7,4,false), (9,2,false), (10,0,true)]
lemma small13 : Fits (tri 13) (target 13) := by
  refine ⟨base13, ?_⟩
  unfold tri
  decide +kernel

def box2 : List Tile := [(0,0,false), (1,0,true), (3,0,false), (4,0,true), (6,0,false),
  (7,0,true), (9,0,false), (10,0,true)]
lemma strip2 : Fits (rect 2) (4*2) := by
  refine ⟨box2, ?_⟩
  unfold rect
  decide +kernel

def box3 : List Tile := [(0,0,false), (0,1,true), (2,0,false), (2,1,true), (4,0,false),
  (4,1,true), (6,0,false), (6,1,true), (8,0,false), (8,1,true), (10,0,false), (10,1,true)]
lemma strip3 : Fits (rect 3) (4*3) := by
  refine ⟨box3, ?_⟩
  unfold rect
  decide +kernel


/- 宽为 12 的长方形可按高 2 和高 3 分块。 -/
lemma rectangle (n : ℕ) (hn : 2 ≤ n) : Fits (rect n) (4*n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 4
    · interval_cases n
      · exact strip2
      · exact strip3
    obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
    rw [Nat.mul_add]
    apply stack (ih m (by omega) (by omega)) strip2 (0,m) <;>
      simp only [rect,move] <;> intros <;> omega

lemma target_add (n : ℕ) : target (n+12) = 4*n + target 12 + target n := by
  have e : target 12 = 26 := rfl
  rw [e]
  unfold target
  rw [show (n+12)*(n+12+1) = n*(n+1) + 24*n + 156 by ring,
      show (n+12+3)%12 = (n+3)%12 by omega]
  have low : ((n+3)%12)/6 ≤ n*(n+1) := by
    have : n ≤ n*(n+1) := by nlinarith
    omega
  omega

/- 点阵分成左下的长方形、其上方的 12 阶三角形和右侧的 n 阶三角形。 -/
lemma extend (n : ℕ) (hn : 2 ≤ n) (u : Fits (tri n) (target n)) :
    Fits (tri (n+12)) (target (n+12)) := by
  have left : Fits (fun p => p.1 < 12 ∧ p.1+p.2 < n+12) (4*n + target 12) := by
    apply stack (rectangle n hn) small12 (0,n) <;>
      simp only [rect,tri,move] <;> intros <;> omega
  rw [target_add]
  apply stack left u (12,0) <;> simp only [tri,move] <;> intros <;> omega

lemma lower (n : ℕ) : Fits (tri n) (target n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 14
    · interval_cases n
      · exact small0
      · exact small1
      · exact small2
      · exact small3
      · exact small4
      · exact small5
      · exact small6
      · exact small7
      · exact small8
      · exact small9
      · exact small10
      · exact small11
      · exact small12
      · exact small13
    obtain ⟨m,rfl⟩ : ∃ m, n = m+12 := ⟨n-12, by omega⟩
    exact extend m (by omega) (ih m (by omega))

end TriPacking

open TriPacking

theorem OMA.solution : type_of% @OMA.S_oeis_a289233_c2.main := by
  intro n
  constructor
  · obtain ⟨ts,hd,ht,hl⟩ := lower n
    exact ⟨ts, ⟨hd,ht⟩, hl⟩
  · rintro k ⟨ts,h,rfl⟩
    exact upper h
