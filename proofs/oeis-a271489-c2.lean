import OMAStatements.S_oeis_a271489_c2
open OMA.S_oeis_a271489_c2
namespace Cert
/- 每个坐标存三个相隔三层的初值。shift 同时推进这些初值。 -/
abbrev P := Triple × Triple × Triple
def shift (s : Triple) : Triple := (s.2.1,s.2.2,2*s.2.2+s.2.1+s.1)
def ev : ℕ → Triple → ℕ
  | 0, s => s.1
  | k+1, s => ev k (shift s)
def val (k : ℕ) (p : P) : Triple := (ev k p.1,ev k p.2.1,ev k p.2.2)
def nextP (p : P) : List P :=
  [(p.2.2,p.1+p.2.2,p.2.1),(p.1,p.2.1,p.1+p.2.2)]
theorem em (k : ℕ) : Monotone (ev k) := by
  induction k with
  | zero => exact fun _ _ h => h.1
  | succ k ih =>
    intro s t h
    obtain ⟨h1,h2,h3⟩ := h
    exact ih (show shift s ≤ shift t from ⟨h2,h3,by simp only [shift]; omega⟩)
theorem ea (k : ℕ) (s t : Triple) : ev k (s+t) = ev k s + ev k t := by
  induction k generalizing s t with
  | zero => rfl
  | succ k ih =>
    have h : shift (s+t) = shift s + shift t := by
      simp [shift]; omega
    simp only [ev,h,ih]
theorem vm (k : ℕ) : Monotone (val k) :=
  fun _ _ h => ⟨em k h.1,em k h.2.1,em k h.2.2⟩
theorem vc (k : ℕ) (p : P) : (nextP p).map (val k) = children (val k p) := by
  simp [nextP,val,children,ea]
/- 双向支配保持所有坐标的最大值，且两个分支都保持坐标序。 -/
def cover {α : Type} [LE α] (l r : List α) :=
  ∀ p ∈ l, ∃ q ∈ r, p ≤ q
def good (n k : ℕ) (l : List P) :=
  cover (level n) (l.map (val k)) ∧ cover (l.map (val k)) (level n)
theorem trans {α : Type} [Preorder α] {l m r : List α}
    (h : cover l m) (g : cover m r) : cover l r := by
  intro p hp
  obtain ⟨q,hq,e⟩ := h p hp
  obtain ⟨t,ht,f⟩ := g q hq
  exact ⟨t,ht,e.trans f⟩
theorem grow {l r : List Triple} (h : cover l r) :
    cover (l.flatMap children) (r.flatMap children) := by
  intro p hp
  obtain ⟨x,hx,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨y,hy,h1,h2,h3⟩ := h x hx
  simp only [children,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · exact ⟨_,List.mem_flatMap.mpr ⟨y,hy,List.mem_cons_self⟩,
      h3,Nat.add_le_add h1 h3,h2⟩
  · exact ⟨_,List.mem_flatMap.mpr ⟨y,hy,List.mem_cons_of_mem _ List.mem_cons_self⟩,
      h1,h2,Nat.add_le_add h1 h3⟩
def test (l r : List P) := l.all fun p => r.any fun q => decide (p ≤ q)
theorem liftTest {l r : List P} (k : ℕ) (h : test l r = true) :
    cover (l.map (val k)) (r.map (val k)) := by
  simp only [test,List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at h
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  obtain ⟨q,hq,e⟩ := h p hp
  exact ⟨_,List.mem_map.mpr ⟨q,hq,rfl⟩,vm k e⟩
def check (l r : List P) := test (l.flatMap nextP) r && test r (l.flatMap nextP)
theorem step {n k : ℕ} {l r : List P} (h : good n k l) (c : check l r = true) :
    good (n+1) k r := by
  have e : (l.flatMap nextP).map (val k) = (l.map (val k)).flatMap children := by
    clear h c
    induction l with
    | nil => rfl
    | cons p l ih => simp [ih,vc]
  obtain ⟨c1,c2⟩ := Bool.and_eq_true_iff.mp c
  have u := liftTest k c1
  have v := liftTest k c2
  rw [e] at u v
  exact ⟨trans (grow h.1) u,trans v (grow h.2)⟩

theorem bound (l : List Triple) (m : ℕ) :
    l.foldr (fun p b => max p.1 (max p.2.1 (max p.2.2 b))) 0 ≤ m ↔
      ∀ p ∈ l, p ≤ (m,m,m) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldr_cons,max_le_iff,ih,List.forall_mem_cons]
    change _ ↔ (p.1 ≤ m ∧ p.2.1 ≤ m ∧ p.2.2 ≤ m) ∧ _
    tauto

def peak (l : List P) (s : Triple) :=
  test l [(s,s,s)] && test [((0,0,0),(0,0,0),s)] l

theorem result {n k : ℕ} {l : List P} (s : Triple) (h : good n k l)
    (c : peak l s = true) : a n = ev k s := by
  obtain ⟨c1,c2⟩ := Bool.and_eq_true_iff.mp c
  apply le_antisymm
  · apply (bound _ _).mpr
    intro p hp
    obtain ⟨q,hq,e⟩ := trans h.1 (liftTest k c1) p hp
    simp only [List.map_cons,List.map_nil,List.mem_singleton] at hq
    subst q
    exact e
  · obtain ⟨q,hq,e⟩ := trans (liftTest k c2) h.2 (val k ((0,0,0),(0,0,0),s)) (by simp)
    exact e.2.2.trans (((bound _ _).mp (le_refl (a n)) q hq).2.2)

def advance (p : P) : P := (shift p.1,shift p.2.1,shift p.2.2)
theorem advanceGood {n k : ℕ} {l : List P} (h : good n k (l.map advance)) :
    good n (k+1) l := by
  unfold good at *
  rw [List.map_map] at h
  exact h

/- 前缀只用第一个初值。第 16 层起验证三个相位及其循环衔接。 -/
def L0 : List P := [((1, 0, 0), (1, 0, 0), (1, 0, 0))]
theorem g0 : good 0 0 L0 := by simp [good,cover,level,L0,val,ev]
theorem v0 : a 0 = 1 := result (1,0,0) g0 (by decide)
def L1 : List P := [((1, 0, 0), (1, 0, 0), (2, 0, 0)), ((1, 0, 0), (2, 0, 0), (1, 0, 0))]
theorem g1 : good 1 0 L1 := step g0 (by decide)
theorem v1 : a 1 = 2 := result (2,0,0) g1 (by decide)
def L2 : List P := [((1, 0, 0), (1, 0, 0), (3, 0, 0)), ((1, 0, 0), (2, 0, 0), (2, 0, 0)), ((2, 0, 0), (3, 0, 0), (1, 0, 0))]
theorem g2 : good 2 0 L2 := step g1 (by decide)
theorem v2 : a 2 = 3 := result (3,0,0) g2 (by decide)
def L3 : List P := [((1, 0, 0), (1, 0, 0), (4, 0, 0)), ((2, 0, 0), (3, 0, 0), (3, 0, 0)), ((3, 0, 0), (4, 0, 0), (1, 0, 0))]
theorem g3 : good 3 0 L3 := step g2 (by decide)
theorem v3 : a 3 = 4 := result (4,0,0) g3 (by decide)
def L4 : List P := [((2, 0, 0), (3, 0, 0), (5, 0, 0)), ((3, 0, 0), (4, 0, 0), (4, 0, 0)), ((3, 0, 0), (5, 0, 0), (3, 0, 0)), ((4, 0, 0), (5, 0, 0), (1, 0, 0))]
theorem g4 : good 4 0 L4 := step g3 (by decide)
theorem v4 : a 4 = 5 := result (5,0,0) g4 (by decide)
def L5 : List P := [((3, 0, 0), (4, 0, 0), (7, 0, 0)), ((3, 0, 0), (5, 0, 0), (6, 0, 0)), ((3, 0, 0), (6, 0, 0), (5, 0, 0)), ((4, 0, 0), (5, 0, 0), (5, 0, 0)), ((4, 0, 0), (7, 0, 0), (4, 0, 0)), ((5, 0, 0), (7, 0, 0), (3, 0, 0))]
theorem g5 : good 5 0 L5 := step g4 (by decide)
theorem v5 : a 5 = 7 := result (7,0,0) g5 (by decide)
def L6 : List P := [((3, 0, 0), (4, 0, 0), (10, 0, 0)), ((4, 0, 0), (5, 0, 0), (9, 0, 0)), ((4, 0, 0), (8, 0, 0), (7, 0, 0)), ((5, 0, 0), (7, 0, 0), (8, 0, 0)), ((5, 0, 0), (8, 0, 0), (6, 0, 0)), ((6, 0, 0), (9, 0, 0), (5, 0, 0)), ((7, 0, 0), (10, 0, 0), (4, 0, 0))]
theorem g6 : good 6 0 L6 := step g5 (by decide)
theorem v6 : a 6 = 10 := result (10,0,0) g6 (by decide)
def L7 : List P := [((4, 0, 0), (11, 0, 0), (10, 0, 0)), ((5, 0, 0), (7, 0, 0), (13, 0, 0)), ((5, 0, 0), (11, 0, 0), (9, 0, 0)), ((7, 0, 0), (10, 0, 0), (11, 0, 0)), ((7, 0, 0), (11, 0, 0), (8, 0, 0)), ((8, 0, 0), (13, 0, 0), (7, 0, 0)), ((9, 0, 0), (13, 0, 0), (5, 0, 0)), ((10, 0, 0), (13, 0, 0), (4, 0, 0))]
theorem g7 : good 7 0 L7 := step g6 (by decide)
theorem v7 : a 7 = 13 := result (13,0,0) g7 (by decide)
def L8 : List P := [((7, 0, 0), (10, 0, 0), (18, 0, 0)), ((7, 0, 0), (15, 0, 0), (13, 0, 0)), ((8, 0, 0), (13, 0, 0), (15, 0, 0)), ((8, 0, 0), (15, 0, 0), (11, 0, 0)), ((10, 0, 0), (13, 0, 0), (14, 0, 0)), ((10, 0, 0), (14, 0, 0), (11, 0, 0)), ((11, 0, 0), (18, 0, 0), (10, 0, 0)), ((13, 0, 0), (18, 0, 0), (7, 0, 0))]
theorem g8 : good 8 0 L8 := step g7 (by decide)
theorem v8 : a 8 = 18 := result (18,0,0) g8 (by decide)
def L9 : List P := [((7, 0, 0), (10, 0, 0), (25, 0, 0)), ((10, 0, 0), (13, 0, 0), (24, 0, 0)), ((10, 0, 0), (21, 0, 0), (18, 0, 0)), ((11, 0, 0), (18, 0, 0), (21, 0, 0)), ((11, 0, 0), (21, 0, 0), (14, 0, 0)), ((13, 0, 0), (18, 0, 0), (20, 0, 0)), ((13, 0, 0), (20, 0, 0), (15, 0, 0)), ((14, 0, 0), (24, 0, 0), (13, 0, 0)), ((15, 0, 0), (23, 0, 0), (13, 0, 0)), ((18, 0, 0), (25, 0, 0), (10, 0, 0))]
theorem g9 : good 9 0 L9 := step g8 (by decide)
theorem v9 : a 9 = 25 := result (25,0,0) g9 (by decide)
def L10 : List P := [((10, 0, 0), (13, 0, 0), (34, 0, 0)), ((10, 0, 0), (28, 0, 0), (25, 0, 0)), ((13, 0, 0), (18, 0, 0), (33, 0, 0)), ((13, 0, 0), (27, 0, 0), (24, 0, 0)), ((13, 0, 0), (28, 0, 0), (23, 0, 0)), ((18, 0, 0), (25, 0, 0), (28, 0, 0)), ((18, 0, 0), (28, 0, 0), (21, 0, 0)), ((20, 0, 0), (33, 0, 0), (18, 0, 0)), ((21, 0, 0), (32, 0, 0), (18, 0, 0)), ((24, 0, 0), (34, 0, 0), (13, 0, 0)), ((25, 0, 0), (32, 0, 0), (10, 0, 0))]
theorem g10 : good 10 0 L10 := step g9 (by decide)
theorem v10 : a 10 = 34 := result (34,0,0) g10 (by decide)
def L11 : List P := [((13, 0, 0), (37, 0, 0), (34, 0, 0)), ((18, 0, 0), (25, 0, 0), (46, 0, 0)), ((18, 0, 0), (38, 0, 0), (33, 0, 0)), ((18, 0, 0), (39, 0, 0), (32, 0, 0)), ((20, 0, 0), (33, 0, 0), (38, 0, 0)), ((21, 0, 0), (32, 0, 0), (39, 0, 0)), ((21, 0, 0), (39, 0, 0), (28, 0, 0)), ((23, 0, 0), (36, 0, 0), (28, 0, 0)), ((24, 0, 0), (34, 0, 0), (37, 0, 0)), ((24, 0, 0), (37, 0, 0), (27, 0, 0)), ((25, 0, 0), (32, 0, 0), (35, 0, 0)), ((25, 0, 0), (35, 0, 0), (28, 0, 0)), ((28, 0, 0), (46, 0, 0), (25, 0, 0)), ((33, 0, 0), (46, 0, 0), (18, 0, 0)), ((34, 0, 0), (44, 0, 0), (13, 0, 0))]
theorem g11 : good 11 0 L11 := step g10 (by decide)
theorem v11 : a 11 = 46 := result (46,0,0) g11 (by decide)
def L12 : List P := [((18, 0, 0), (25, 0, 0), (64, 0, 0)), ((24, 0, 0), (34, 0, 0), (61, 0, 0)), ((25, 0, 0), (32, 0, 0), (60, 0, 0)), ((25, 0, 0), (53, 0, 0), (46, 0, 0)), ((28, 0, 0), (46, 0, 0), (53, 0, 0)), ((28, 0, 0), (53, 0, 0), (35, 0, 0)), ((32, 0, 0), (50, 0, 0), (39, 0, 0)), ((33, 0, 0), (46, 0, 0), (51, 0, 0)), ((33, 0, 0), (51, 0, 0), (38, 0, 0)), ((34, 0, 0), (44, 0, 0), (47, 0, 0)), ((34, 0, 0), (47, 0, 0), (37, 0, 0)), ((37, 0, 0), (61, 0, 0), (34, 0, 0)), ((38, 0, 0), (58, 0, 0), (33, 0, 0)), ((39, 0, 0), (60, 0, 0), (32, 0, 0)), ((46, 0, 0), (64, 0, 0), (25, 0, 0))]
theorem g12 : good 12 0 L12 := step g11 (by decide)
theorem v12 : a 12 = 64 := result (64,0,0) g12 (by decide)
def L13 : List P := [((24, 0, 0), (34, 0, 0), (85, 0, 0)), ((25, 0, 0), (32, 0, 0), (85, 0, 0)), ((25, 0, 0), (71, 0, 0), (64, 0, 0)), ((33, 0, 0), (46, 0, 0), (84, 0, 0)), ((34, 0, 0), (44, 0, 0), (81, 0, 0)), ((34, 0, 0), (71, 0, 0), (61, 0, 0)), ((46, 0, 0), (64, 0, 0), (71, 0, 0)), ((46, 0, 0), (71, 0, 0), (53, 0, 0)), ((51, 0, 0), (84, 0, 0), (46, 0, 0)), ((53, 0, 0), (81, 0, 0), (46, 0, 0)), ((61, 0, 0), (85, 0, 0), (34, 0, 0)), ((64, 0, 0), (82, 0, 0), (25, 0, 0))]
theorem g13 : good 13 0 L13 := step g12 (by decide)
theorem v13 : a 13 = 85 := result (85,0,0) g13 (by decide)
def L14 : List P := [((34, 0, 0), (95, 0, 0), (85, 0, 0)), ((46, 0, 0), (64, 0, 0), (117, 0, 0)), ((46, 0, 0), (97, 0, 0), (84, 0, 0)), ((46, 0, 0), (99, 0, 0), (81, 0, 0)), ((51, 0, 0), (84, 0, 0), (97, 0, 0)), ((53, 0, 0), (81, 0, 0), (99, 0, 0)), ((53, 0, 0), (99, 0, 0), (71, 0, 0)), ((61, 0, 0), (85, 0, 0), (95, 0, 0)), ((61, 0, 0), (95, 0, 0), (71, 0, 0)), ((64, 0, 0), (82, 0, 0), (89, 0, 0)), ((64, 0, 0), (89, 0, 0), (71, 0, 0)), ((71, 0, 0), (117, 0, 0), (64, 0, 0)), ((84, 0, 0), (117, 0, 0), (46, 0, 0)), ((85, 0, 0), (109, 0, 0), (34, 0, 0)), ((85, 0, 0), (110, 0, 0), (32, 0, 0))]
theorem g14 : good 14 0 L14 := step g13 (by decide)
theorem v14 : a 14 = 117 := result (117,0,0) g14 (by decide)
def L15 : List P := [((46, 0, 0), (64, 0, 0), (163, 0, 0)), ((61, 0, 0), (85, 0, 0), (156, 0, 0)), ((64, 0, 0), (82, 0, 0), (153, 0, 0)), ((64, 0, 0), (135, 0, 0), (117, 0, 0)), ((71, 0, 0), (117, 0, 0), (135, 0, 0)), ((71, 0, 0), (132, 0, 0), (95, 0, 0)), ((71, 0, 0), (135, 0, 0), (89, 0, 0)), ((81, 0, 0), (127, 0, 0), (99, 0, 0)), ((84, 0, 0), (117, 0, 0), (130, 0, 0)), ((84, 0, 0), (130, 0, 0), (97, 0, 0)), ((85, 0, 0), (109, 0, 0), (119, 0, 0)), ((85, 0, 0), (110, 0, 0), (117, 0, 0)), ((85, 0, 0), (119, 0, 0), (95, 0, 0)), ((95, 0, 0), (156, 0, 0), (85, 0, 0)), ((97, 0, 0), (148, 0, 0), (84, 0, 0)), ((99, 0, 0), (152, 0, 0), (81, 0, 0)), ((117, 0, 0), (163, 0, 0), (64, 0, 0))]
theorem g15 : good 15 0 L15 := step g14 (by decide)
theorem v15 : a 15 = 163 := result (163,0,0) g15 (by decide)
def L16 : List P := [((61, 0, 0), (85, 0, 0), (217, 0, 0)), ((64, 0, 0), (82, 0, 0), (217, 0, 0)), ((64, 0, 0), (181, 0, 0), (163, 0, 0)), ((84, 0, 0), (117, 0, 0), (214, 0, 0)), ((84, 0, 0), (181, 0, 0), (148, 0, 0)), ((85, 0, 0), (109, 0, 0), (204, 0, 0)), ((85, 0, 0), (110, 0, 0), (202, 0, 0)), ((85, 0, 0), (180, 0, 0), (156, 0, 0)), ((117, 0, 0), (163, 0, 0), (181, 0, 0)), ((117, 0, 0), (181, 0, 0), (135, 0, 0)), ((130, 0, 0), (214, 0, 0), (117, 0, 0)), ((135, 0, 0), (206, 0, 0), (117, 0, 0)), ((156, 0, 0), (217, 0, 0), (85, 0, 0)), ((163, 0, 0), (209, 0, 0), (64, 0, 0))]
theorem g16 : good 16 0 L16 := step g15 (by decide)
def R16 : List P := [((61, 156, 397), (85, 217, 553), (217, 553, 1408)), ((64, 163, 415), (82, 209, 532), (217, 553, 1408)), ((64, 163, 415), (181, 461, 1174), (163, 415, 1057)), ((84, 214, 545), (117, 298, 759), (214, 545, 1388)), ((84, 214, 545), (181, 461, 1174), (148, 377, 960)), ((85, 217, 553), (109, 278, 709), (204, 519, 1323)), ((85, 217, 553), (110, 281, 716), (202, 516, 1315)), ((85, 217, 553), (180, 458, 1167), (156, 397, 1011)), ((117, 298, 759), (163, 415, 1057), (181, 461, 1174)), ((117, 298, 759), (181, 461, 1174), (135, 344, 876)), ((130, 331, 843), (214, 545, 1388), (117, 298, 759)), ((135, 344, 876), (206, 525, 1337), (117, 298, 759)), ((156, 397, 1011), (217, 553, 1408), (85, 217, 553)), ((163, 415, 1057), (209, 532, 1355), (64, 163, 415))]
def R17 : List P := [((85, 217, 553), (241, 614, 1564), (217, 553, 1408)), ((117, 298, 759), (163, 415, 1057), (298, 759, 1933)), ((117, 298, 759), (247, 629, 1602), (214, 545, 1388)), ((117, 298, 759), (252, 642, 1635), (206, 525, 1337)), ((130, 331, 843), (214, 545, 1388), (247, 629, 1602)), ((135, 344, 876), (206, 525, 1337), (252, 642, 1635)), ((135, 344, 876), (252, 642, 1635), (181, 461, 1174)), ((148, 377, 960), (232, 591, 1505), (181, 461, 1174)), ((156, 397, 1011), (217, 553, 1408), (241, 614, 1564)), ((156, 397, 1011), (241, 614, 1564), (180, 458, 1167)), ((163, 415, 1057), (209, 532, 1355), (227, 578, 1472)), ((163, 415, 1057), (227, 578, 1472), (181, 461, 1174)), ((181, 461, 1174), (298, 759, 1933), (163, 415, 1057)), ((214, 545, 1388), (298, 759, 1933), (117, 298, 759)), ((217, 553, 1408), (278, 709, 1805), (85, 217, 553)), ((217, 553, 1408), (281, 716, 1823), (82, 209, 532))]
def R18 : List P := [((117, 298, 759), (163, 415, 1057), (415, 1057, 2692)), ((156, 397, 1011), (217, 553, 1408), (397, 1011, 2575)), ((163, 415, 1057), (209, 532, 1355), (390, 993, 2529)), ((163, 415, 1057), (344, 876, 2231), (298, 759, 1933)), ((180, 458, 1167), (336, 855, 2178), (241, 614, 1564)), ((181, 461, 1174), (298, 759, 1933), (344, 876, 2231)), ((181, 461, 1174), (344, 876, 2231), (227, 578, 1472)), ((206, 525, 1337), (323, 823, 2096), (252, 642, 1635)), ((214, 545, 1388), (298, 759, 1933), (331, 843, 2147)), ((214, 545, 1388), (331, 843, 2147), (247, 629, 1602)), ((217, 553, 1408), (278, 709, 1805), (302, 770, 1961)), ((217, 553, 1408), (281, 716, 1823), (299, 762, 1940)), ((217, 553, 1408), (302, 770, 1961), (241, 614, 1564)), ((241, 614, 1564), (397, 1011, 2575), (217, 553, 1408)), ((247, 629, 1602), (377, 960, 2445), (214, 545, 1388)), ((252, 642, 1635), (387, 986, 2511), (206, 525, 1337)), ((298, 759, 1933), (415, 1057, 2692), (163, 415, 1057))]

theorem cycleG (k : ℕ) : good (3*k+16) k R16 := by
  induction k with
  | zero =>
    have h := g16
    unfold good at *
    rw [show L16.map (val 0) = R16.map (val 0) by decide] at h
    exact h
  | succ k ih =>
    rw [show 3*(k+1)+16 = 3*k+16+1+1+1 by omega]
    apply advanceGood
    have h1 : good (3*k+16+1) k R17 := step ih (by decide)
    have h2 : good (3*k+16+1+1) k R18 := step h1 (by decide)
    exact step h2 (by decide)

theorem v16 (k : ℕ) : a (3*k+16) = ev k (217, 553, 1408) := by
  have h16 := cycleG k
  exact result (217, 553, 1408) h16 (by decide)
theorem v17 (k : ℕ) : a (3*k+17) = ev k (298, 759, 1933) := by
  have h16 := cycleG k
  have h17 : good (3*k+17) k R17 := step h16 (by decide)
  exact result (298, 759, 1933) h17 (by decide)
theorem v18 (k : ℕ) : a (3*k+18) = ev k (415, 1057, 2692) := by
  have h16 := cycleG k
  have h17 : good (3*k+17) k R17 := step h16 (by decide)
  have h18 : good (3*k+18) k R18 := step h17 (by decide)
  exact result (415, 1057, 2692) h18 (by decide)

def b (n : ℕ) : ℕ :=
  if n < 16 then
    ([1,2,3,4,5,7,10,13,18,25,34,46,64,85,117,163] : List ℕ)[n]?.getD 0
  else
    let k := (n-16)/3
    if (n-16)%3 = 0 then ev k (217,553,1408)
    else if (n-16)%3 = 1 then ev k (298,759,1933)
    else ev k (415,1057,2692)

theorem ab : a = b := by
  funext n
  by_cases h : n < 16
  · interval_cases n
    exact v0
    exact v1
    exact v2
    exact v3
    exact v4
    exact v5
    exact v6
    exact v7
    exact v8
    exact v9
    exact v10
    exact v11
    exact v12
    exact v13
    exact v14
    exact v15
  unfold b
  rw [if_neg h]
  dsimp only
  split
  · exact (congrArg a (show n = 3*((n-16)/3)+16 by omega)).trans (v16 _)
  split
  · exact (congrArg a (show n = 3*((n-16)/3)+17 by omega)).trans (v17 _)
  · exact (congrArg a (show n = 3*((n-16)/3)+18 by omega)).trans (v18 _)

theorem evRec (k : ℕ) (s : Triple) :
    ev (k+3) s = 2*ev (k+2) s + ev (k+1) s + ev k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact ih (shift s)

theorem recB (n : ℕ) (h : 5 ≤ n) :
    b (n+9) = 2*b (n+6) + b (n+3) + b n := by
  by_cases h1 : n < 16
  · interval_cases n <;> decide
  rw [← ab]
  obtain ⟨k,hk⟩ : ∃ k, n = 3*k+16 ∨ n = 3*k+17 ∨ n = 3*k+18 :=
    ⟨(n-16)/3,by omega⟩
  have e16 (i : ℕ) : a (3*k+16+3*i) = ev (k+i) (217, 553, 1408) := by
    rw [show 3*k+16+3*i = 3*(k+i)+16 by omega,v16]
  have e17 (i : ℕ) : a (3*k+17+3*i) = ev (k+i) (298, 759, 1933) := by
    rw [show 3*k+17+3*i = 3*(k+i)+17 by omega,v17]
  have e18 (i : ℕ) : a (3*k+18+3*i) = ev (k+i) (415, 1057, 2692) := by
    rw [show 3*k+18+3*i = 3*(k+i)+18 by omega,v18]
  rcases hk with rfl|rfl|rfl
  · exact (e16 3).trans ((evRec k _).trans (by rw [← e16,← e16,← v16]))
  · exact (e17 3).trans ((evRec k _).trans (by rw [← e17,← e17,← v17]))
  · exact (e18 3).trans ((evRec k _).trans (by rw [← e18,← e18,← v18]))

theorem bk (k j : ℕ) (h : 2 ≤ k) :
    b (3*(k+3)+j) = 2*b (3*(k+2)+j) + b (3*(k+1)+j) + b (3*k+j) := by
  rw [show 3*(k+3)+j = 3*k+j+9 by omega,show 3*(k+2)+j = 3*k+j+6 by omega,
    show 3*(k+1)+j = 3*k+j+3 by omega]
  exact recB _ (by omega)

end Cert
open Cert
theorem OMA.solution : type_of% @OMA.S_oeis_a271489_c2.main := by
  rw [ab]
  have hr (n : ℕ) (h : 13 < n) :
      b n = 2*b (n-3) + b (n-6) + b (n-9) := by
    have e := recB (n-9) (by omega)
    rwa [show n-9+9 = n by omega,show n-9+6 = n-3 by omega,
      show n-9+3 = n-6 by omega] at e
  refine ⟨?_,hr,?_,?_,?_⟩
  · intro n
    by_cases h : n ≤ 13
    · interval_cases n <;> decide
    have z : numerator n = 0 := by
      unfold numerator
      rw [List.getElem?_eq_none (by simp; omega)]
      rfl
    rw [z,if_pos (by omega),if_pos (by omega),if_pos (by omega)]
    have := hr n (by omega)
    omega
  · intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases h : k < 5
      · interval_cases k <;> decide
      obtain ⟨t,rfl⟩ : ∃ t, k = t+5 := ⟨k-5,by omega⟩
      have i0 := ih (t+2) (by omega)
      have i1 := ih (t+3) (by omega)
      have i2 := ih (t+4) (by omega)
      have r6 := bk (t+2) 6 (by omega)
      have r5 := bk (t+2) 5 (by omega)
      have r2 := bk (t+2) 2 (by omega)
      simp only [show t+2+3 = t+5 by omega,show t+2+2 = t+4 by omega,
        show t+2+1 = t+3 by omega] at *
      omega
  · intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases h : k < 5
      · interval_cases k <;> decide
      obtain ⟨t,rfl⟩ : ∃ t, k = t+5 := ⟨k-5,by omega⟩
      have i0 := ih (t+2) (by omega)
      have i1 := ih (t+3) (by omega)
      have i2 := ih (t+4) (by omega)
      have r10 := bk (t+2) 10 (by omega)
      have r0 := bk (t+2) 0 (by omega)
      simp only [Nat.add_zero] at r0
      have r9 := bk (t+2) 9 (by omega)
      have r6 := bk (t+2) 6 (by omega)
      simp only [show t+2+3 = t+5 by omega,show t+2+2 = t+4 by omega,
        show t+2+1 = t+3 by omega] at *
      omega
  · intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases h : k < 5
      · interval_cases k <;> decide
      obtain ⟨t,rfl⟩ : ∃ t, k = t+5 := ⟨k-5,by omega⟩
      have i0 := ih (t+2) (by omega)
      have i1 := ih (t+3) (by omega)
      have i2 := ih (t+4) (by omega)
      have r23 := bk (t+2) 23 (by omega)
      have r9 := bk (t+2) 9 (by omega)
      have r2 := bk (t+2) 2 (by omega)
      have r22 := bk (t+2) 22 (by omega)
      have r19 := bk (t+2) 19 (by omega)
      simp only [show t+2+3 = t+5 by omega,show t+2+2 = t+4 by omega,
        show t+2+1 = t+3 by omega] at *
      omega
