import OMAStatements.S_oeis_a261958_c2

/-!
# A261958 的几何证明

先猜测每个中心在平面中的位置，再用强归纳证明位置集合恰好是题面的生长过程。
下面的两张表只提供待检验的坐标和见证。所有无穷范围的结论均由后面的引理推出。

* `different` 用投影证明任意不同代的正方形内部不相交。
* `prev_rule` 为每个非初始位置给出父位置。`next_rule` 处理每个父位置
  的四个方向，给出下一代位置或造成重叠的旧位置。`layer_iff` 合并这三项。
* `rows_disjoint` 与 `index_inj` 排除重复计数。`jump` 从各点列的长度
  推出间隔八代的增量，最后按系数证明形式幂级数恒等式。
-/

open OMA.S_oeis_a261958_c2
namespace SquareGrowth

local instance : Zsqrtd.Nonsquare 2 := twoNS

/- 将每一代的八分之一区域分解成若干有限等差点列。
   每个 Tile 在第 t + 8(i+j) 代给出 p + i u + j v，i,j 为任意自然数。
   u = v 时只计一个位置。原点单独处理。 -/
structure Tile where
  t : ℕ
  p : P
  u : P
  v : P
  deriving DecidableEq

def pt (a b c d : ℤ) : P := (⟨a,b⟩,⟨c,d⟩)
/- va 和 vb 的第一坐标相同，vb 和 vc 的两坐标之和相同。
   固定 i+j 时，这给出两种平行于八边形边的点列。 -/
def va := pt 16 14 0 0
def vb := pt 16 14 12 2
def vc := pt 14 8 14 8

def seeds : List Tile :=
  [⟨0, pt 0 0 0 0, 0, 0⟩,
   ⟨1, pt 0 4 0 0, va, va⟩,
   ⟨2, pt 0 4 2 2, vb, vc⟩,
   ⟨2, pt 2 6 0 0, va, va⟩,
   ⟨3, pt 4 4 6 2, vb, vc⟩,
   ⟨3, pt 6 6 4 0, va, vb⟩,
   ⟨4, pt 6 5 8 3, vb, vc⟩,
   ⟨4, pt 8 7 2 (-1), va, vb⟩,
   ⟨4, pt 8 7 6 1, va, vb⟩,
   ⟨5, pt 6 9 8 3, vb, vc⟩,
   ⟨5, pt 8 7 6 5, vb, vc⟩,
   ⟨5, pt 8 11 2 (-1), va, vb⟩,
   ⟨5, pt 8 11 6 1, va, vb⟩,
   ⟨6, pt 8 7 8 7, vc, vc⟩,
   ⟨6, pt 8 11 8 3, vb, vc⟩,
   ⟨6, pt 10 13 2 (-1), va, vb⟩,
   ⟨6, pt 10 13 6 1, va, vb⟩,
   ⟨7, pt 12 7 12 7, vc, vc⟩,
   ⟨7, pt 12 11 12 3, vb, vc⟩,
   ⟨7, pt 14 13 2 1, va, vb⟩,
   ⟨7, pt 14 13 6 (-1), va, vb⟩,
   ⟨7, pt 14 13 10 1, va, vb⟩,
   ⟨8, pt 14 8 14 8, vc, vc⟩,
   ⟨8, pt 14 12 14 4, vb, vc⟩,
   ⟨8, pt 16 14 0 0, va, va⟩,
   ⟨8, pt 16 14 8 0, va, vb⟩,
   ⟨8, pt 16 14 12 2, va, vb⟩,
   ⟨9, pt 14 12 14 8, vb, vc⟩,
   ⟨9, pt 14 16 14 4, vb, vc⟩,
   ⟨9, pt 16 14 12 6, vb, vc⟩,
   ⟨9, pt 16 18 8 0, va, vb⟩,
   ⟨9, pt 16 18 12 2, va, vb⟩,
   ⟨10, pt 16 14 14 8, vb, vc⟩,
   ⟨10, pt 18 20 8 0, va, vb⟩,
   ⟨10, pt 18 20 12 2, va, vb⟩,
   ⟨11, pt 20 14 18 8, vb, vc⟩,
   ⟨11, pt 22 20 8 2, va, vb⟩,
   ⟨11, pt 22 20 12 0, va, vb⟩,
   ⟨12, pt 22 15 20 9, vb, vc⟩,
   ⟨13, pt 22 19 20 9, vb, vc⟩,
   ⟨14, pt 24 21 20 9, vb, vc⟩,
   ⟨15, pt 28 21 24 9, vb, vc⟩,
   ⟨16, pt 30 22 26 10, vb, vc⟩]

def Tile.pos (s : Tile) (i j : ℕ) := s.p + i • s.u + j • s.v
def Tile.time (s : Tile) (i j : ℕ) := s.t + 8 * (i+j)
def Tile.bump (s : Tile) (w : P) : Tile := ⟨s.t+8, s.p+w, s.u, s.v⟩

def On (n : ℕ) (p : P) : Prop :=
  ∃ s ∈ seeds, ∃ i j, (s.t = 0 → i+j = 0) ∧ n = s.time i j ∧ p = s.pos i j

/- 投影证书。e = 1 要求两代分离，e = 0 只要求中心互异。
   两个参数和的差给出额外步数，其余步两两配对。 -/
def pass (e n m k : ℕ) (x : R) : Bool :=
  if e = 0 then decide (0 < x) else decide (radius k n + radius k m ≤ x)

def direct (e : ℕ) (s z : Tile) : Bool :=
  (List.range 8).any fun k =>
    pass e s.t z.t k (proj k (s.p-z.p)) &&
    decide (0 ≤ proj k s.u ∧ 0 ≤ proj k s.v ∧
      proj k z.u ≤ proj k s.u ∧ proj k z.v ≤ proj k s.u ∧
      proj k z.u ≤ proj k s.v ∧ proj k z.v ≤ proj k s.v)

def ray (e : ℕ) (s z : Tile) (w : P) : Bool :=
  (List.range 8).any fun k =>
    pass e s.t z.t k (proj k (s.p-z.p+w)) &&
    decide (0 ≤ proj k s.u ∧ 0 ≤ proj k s.v ∧ 0 ≤ proj k w)

def basic (e : ℕ) (s z : Tile) : Bool :=
  direct e s z || (decide (s.u = z.u ∧ s.v = z.v) &&
    ray e s z 0 && ray e s z (s.u-s.v) && ray e s z (s.v-s.u))

/- 先把较早的起始代向前推进，使时间差落在 [e, e+8) 内。
   此时总参数满足 l+r ≤ i+j。若两组方向相同，消去共同平移后
   还可按参数差的符号分成 0、u-v、v-u 三种情形。
   递归深度只限制寻找证书的过程，耗尽时检查失败。 -/
def test (e : ℕ) : ℕ → Tile → Tile → Bool
  | 0, _, _ => false
  | f+1, s, z =>
    if s.t < z.t + e then
      test e f (s.bump s.u) z && test e f (s.bump s.v) z
    else if z.t + e + 8 ≤ s.t then
      direct e s {z with u := 0, v := 0} &&
      test e f s (z.bump z.u) && test e f s (z.bump z.v)
    else basic e s z

def pairOK (s z : Tile) : Bool :=
  decide (s.t = 0) || (test 1 4 s z &&
    (decide (s.t % 8 ≠ z.t % 8 ∨ s = z) || test 0 4 s z))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem verified : (seeds.all fun s => seeds.all (pairOK s)) = true := by
  decide +kernel

theorem proj_add (k : ℕ) (p q : P) : proj k (p+q) = proj k p + proj k q := by
  have hk : k % 4 < 4 := Nat.mod_lt k (by decide)
  generalize hh : k % 4 = a at hk
  interval_cases a <;> by_cases h : k < 4 <;> simp [proj, hh, h, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

def linearProj (k : ℕ) : P →+ R where
  toFun := proj k
  map_zero' := by unfold proj; split <;> split <;> simp
  map_add' := proj_add k

theorem proj_zero (k : ℕ) : proj k 0 = 0 := map_zero (linearProj k)
theorem proj_sub (k : ℕ) (p q : P) : proj k (p-q) = proj k p - proj k q :=
  map_sub (linearProj k) p q
theorem proj_mul (k i : ℕ) (p : P) : proj k (i • p) = i • proj k p :=
  map_nsmul (linearProj k) i p

theorem pass_up {e n m k : ℕ} {x y : R} (h : pass e n m k x = true)
    (hxy : x ≤ y) : pass e n m k y = true := by
  by_cases he : e = 0 <;> simp [pass, he] at h ⊢
  · exact lt_of_lt_of_le h hxy
  · exact h.trans hxy

def Check (e n m : ℕ) (p : P) : Prop :=
  ∃ k ∈ List.range 8, pass e n m k (proj k p) = true

theorem direct_ok {e : ℕ} {s z : Tile} (h : direct e s z = true)
    (i j l r : ℕ) (hij : l+r ≤ i+j) :
    Check e s.t z.t (s.pos i j - z.pos l r) := by
  obtain ⟨k, hk, ok⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨hp, ha, hb, hac, had, hbc, hbd⟩ := ok
  refine ⟨k, hk, pass_up hp ?_⟩
  let b := min (proj k s.u) (proj k s.v)
  have hc : proj k z.u ≤ b := le_min hac hbc
  have hd : proj k z.v ≤ b := le_min had hbd
  have h₁ : l • proj k z.u + r • proj k z.v ≤ (l+r) • b := by
    rw [add_nsmul]
    exact add_le_add (nsmul_le_nsmul_right hc l) (nsmul_le_nsmul_right hd r)
  have h₂ : (l+r) • b ≤ (i+j) • b := nsmul_le_nsmul_left (le_min ha hb) hij
  have h₃ : (i+j) • b ≤ i • proj k s.u + j • proj k s.v := by
    rw [add_nsmul]
    exact add_le_add (nsmul_le_nsmul_right (min_le_left _ _) i)
      (nsmul_le_nsmul_right (min_le_right _ _) j)
  have ht := h₁.trans (h₂.trans h₃)
  simp only [Tile.pos, proj_sub, proj_add, proj_mul]
  rw [add_assoc, add_assoc (proj k z.p)]
  rw [add_sub_add_comm]
  exact le_add_of_nonneg_right (sub_nonneg.mpr ht)

theorem ray_ok {e : ℕ} {s z : Tile} {w : P} (h : ray e s z w = true)
    (i j l : ℕ) :
    Check e s.t z.t (s.p - z.p + w + i • s.u + j • s.v + l • w) := by
  obtain ⟨k,hk,ok⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨hp, ha, hb, hw⟩ := ok
  refine ⟨k,hk,pass_up hp ?_⟩
  simp only [proj_add, proj_mul]
  exact le_trans (le_trans (le_add_of_nonneg_right (nsmul_nonneg ha i))
    (le_add_of_nonneg_right (nsmul_nonneg hb j))) (le_add_of_nonneg_right (nsmul_nonneg hw l))

theorem basic_ok {e : ℕ} {s z : Tile} (h : basic e s z = true)
    (i j l r : ℕ) (hij : l+r ≤ i+j) :
    Check e s.t z.t (s.pos i j - z.pos l r) := by
  simp only [basic, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h|⟨⟨⟨⟨hu,hv⟩,h₀⟩,h₁⟩,h₂⟩
  · exact direct_ok h i j l r hij
  unfold Tile.pos
  rw [← hu, ← hv]
  by_cases ha : i < l
  · obtain ⟨a,ea⟩ : ∃ a, l = i + (a+1) := ⟨l-i-1, by omega⟩
    obtain ⟨b,eb⟩ : ∃ b, j = r + (a+1) + b := ⟨j-r-(a+1), by omega⟩
    rw [ea, eb]
    convert ray_ok h₂ 0 b a using 1
    simp only [add_nsmul, one_nsmul, zero_nsmul, smul_sub]
    abel
  by_cases hb : j < r
  · obtain ⟨a,ea⟩ : ∃ a, r = j + (a+1) := ⟨r-j-1, by omega⟩
    obtain ⟨b,eb⟩ : ∃ b, i = l + (a+1) + b := ⟨i-l-(a+1), by omega⟩
    rw [ea, eb]
    convert ray_ok h₁ b 0 a using 1
    simp only [add_nsmul, one_nsmul, zero_nsmul, smul_sub]
    abel
  obtain ⟨a,ea⟩ : ∃ a, i = l+a := ⟨i-l, by omega⟩
  obtain ⟨b,eb⟩ : ∃ b, j = r+b := ⟨j-r, by omega⟩
  rw [ea,eb]
  convert ray_ok h₀ a b 0 using 1
  simp only [add_nsmul, zero_nsmul]
  abel

theorem check_mod {e n m n' m' : ℕ} {p : P}
    (h : Check e n m p) (hn : n % 4 = n' % 4) (hm : m % 4 = m' % 4) :
    Check e n' m' p := by
  obtain ⟨k,hk,hp⟩ := h
  refine ⟨k,hk,?_⟩
  have a : radius k n = radius k n' := by unfold radius; rw [hn]
  have b : radius k m = radius k m' := by unfold radius; rw [hm]
  by_cases he : e = 0 <;> simp [pass, he, a, b] at hp ⊢ <;> exact hp

theorem pos_u (s : Tile) (i j : ℕ) :
    s.pos (i+1) j = (s.bump s.u).pos i j := by
  simp only [Tile.pos, Tile.bump, add_nsmul, one_nsmul]
  abel

theorem pos_v (s : Tile) (i j : ℕ) :
    s.pos i (j+1) = (s.bump s.v).pos i j := by
  simp only [Tile.pos, Tile.bump, add_nsmul, one_nsmul]
  abel

theorem test_ok {e f : ℕ} {s z : Tile} (h : test e f s z = true)
    (i j l r : ℕ) (ht : z.time l r + e ≤ s.time i j) :
    Check e s.t z.t (s.pos i j - z.pos l r) := by
  induction f generalizing s z i j l r with
  | zero => simp [test] at h
  | succ f ih =>
    unfold Tile.time at ht
    rw [test] at h
    split at h
    · obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp h
      cases i with
      | succ i =>
        rw [pos_u]
        exact check_mod (ih hu i j l r (by simp only [Tile.time, Tile.bump]; omega))
          (by simp [Tile.bump, Nat.add_mod]) rfl
      | zero =>
        cases j with
        | zero => omega
        | succ j =>
          rw [pos_v]
          exact check_mod (ih hv 0 j l r (by simp only [Tile.time, Tile.bump]; omega))
            (by simp [Tile.bump, Nat.add_mod]) rfl
    split at h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hd,hu⟩,hv⟩ := h
      cases l with
      | succ l =>
        rw [pos_u z]
        exact check_mod (ih hu i j l r (by simp only [Tile.time, Tile.bump]; omega))
          rfl (by simp [Tile.bump, Nat.add_mod])
      | zero =>
        cases r with
        | zero =>
          simpa only [Tile.pos, zero_nsmul] using direct_ok hd i j 0 0 (by omega)
        | succ r =>
          rw [pos_v z]
          exact check_mod (ih hv i j 0 r (by simp only [Tile.time, Tile.bump]; omega))
            rfl (by simp [Tile.bump, Nat.add_mod])
    exact basic_ok h i j l r (by omega)

theorem pair_proof {s z : Tile} (hs : s ∈ seeds) (hz : z ∈ seeds) (h : s.t ≠ 0) :
    test 1 4 s z = true ∧ (s.t % 8 ≠ z.t % 8 ∨ s = z ∨ test 0 4 s z = true) := by
  have hv := List.all_eq_true.mp (List.all_eq_true.mp verified s hs) z hz
  simpa only [pairOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, h, false_or,
    or_assoc] using hv

theorem different {n m : ℕ} {p q : P} (hp : On n p) (hq : On m q) (lt : m < n) :
    apart n m (p-q) = true := by
  obtain ⟨s,hs,i,j,hij,rfl,rfl⟩ := hp
  obtain ⟨z,hz,l,r,_,rfl,rfl⟩ := hq
  have h : s.t ≠ 0 := by unfold Tile.time at lt; omega
  have hc := test_ok (pair_proof hs hz h).1 i j l r lt
  obtain ⟨k,hk,ok⟩ := check_mod (n' := s.time i j) (m' := z.time l r) hc
    (by unfold Tile.time; omega) (by unfold Tile.time; omega)
  exact List.any_eq_true.mpr ⟨k,hk,ok⟩

/- 各点的局部生长证书。一个子区域可按 i = 0 和 i > 0 切开，或按 j 切开。
   在叶子上，见证给出同一平移下的父位置、子位置或阻挡位置。 -/
def turnFn (k : ℕ) (p : P) : P :=
  let q := if k < 4 then p else (p.2,p.1)
  (if k % 4 < 2 then q.1 else -q.1, if k % 2 = 0 then q.2 else -q.2)

def turn (k : ℕ) : P →+ P where
  toFun := turnFn k
  map_zero' := by by_cases a : k < 4 <;> simp [turnFn, a]
  map_add' := by
    intro p q
    by_cases a : k < 4 <;> by_cases b : k % 4 < 2 <;> by_cases c : k % 2 = 0 <;>
      simp [turnFn, a, b, c, add_comm]
    rfl

theorem fold_turn (k : ℕ) (p : P) : foldPoint (turn k p) = foldPoint p := by
  change foldPoint (turnFn k p) = _
  by_cases a : k < 4 <;> by_cases b : k % 4 < 2 <;> by_cases c : k % 2 = 0 <;>
    simp [turnFn, foldPoint, a, b, c, max_comm, min_comm]

def sortedP (p : P) : Bool := decide (0 ≤ p.2 ∧ p.2 ≤ p.1)

theorem sorted_add {p q : P} (h : sortedP p = true) (g : sortedP q = true) :
    sortedP (p+q) = true := by
  simp only [sortedP, decide_eq_true_eq, Prod.fst_add, Prod.snd_add] at *
  exact ⟨add_nonneg h.1 g.1, add_le_add h.2 g.2⟩

theorem sorted_mul {p : P} (h : sortedP p = true) (i : ℕ) : sortedP (i • p) = true := by
  induction i with
  | zero => rw [zero_smul]; decide
  | succ i ih => rw [succ_nsmul]; exact sorted_add ih h

theorem fold_sorted {p : P} (h : sortedP p = true) : foldPoint p = p := by
  simp only [sortedP, decide_eq_true_eq] at h
  simp [foldPoint, abs_of_nonneg h.1, abs_of_nonneg (h.1.trans h.2),
    max_eq_left h.2, min_eq_right h.2]

theorem translated {k : ℕ} {p u v : P} (a : sortedP (turn k p) = true)
    (b : sortedP (turn k u) = true) (c : sortedP (turn k v) = true) (i j : ℕ) :
    foldPoint (p + i • u + j • v) = turn k p + i • turn k u + j • turn k v := by
  rw [← fold_turn k, map_add, map_add, map_nsmul, map_nsmul]
  exact fold_sorted (sorted_add (sorted_add a (sorted_mul b i)) (sorted_mul c j))

theorem turn_ne {k : ℕ} {p : P} (h : turn k p = 0) : p = 0 := by
  change turnFn k p = 0 at h
  rcases p with ⟨x,y⟩
  by_cases a : k < 4 <;> by_cases b : k % 4 < 2 <;> by_cases c : k % 2 = 0 <;>
    simp [turnFn, a, b, c, Prod.mk_eq_zero] at h ⊢ <;> tauto

def tileOK (s : Tile) : Bool :=
  decide (s.t = 0 → s.u = 0 ∧ s.v = 0 ∧ s.p = 0) &&
  decide (s.t ≠ 0 → s.u ≠ 0 ∧ s.v ≠ 0) &&
  sortedP s.p && sortedP s.u && sortedP s.v

theorem tiles_checked : seeds.all tileOK = true := by decide +kernel

theorem tile_props {s : Tile} (h : s ∈ seeds) :
    (((s.t = 0 → s.u = 0 ∧ s.v = 0 ∧ s.p = 0) ∧
       (s.t ≠ 0 → s.u ≠ 0 ∧ s.v ≠ 0)) ∧ sortedP s.p = true) ∧
       sortedP s.u = true ∧ sortedP s.v = true := by
  have hx := List.all_eq_true.mp tiles_checked s h
  simp only [tileOK, Bool.and_eq_true, decide_eq_true_eq] at hx
  exact ⟨hx.1.1, hx.1.2, hx.2⟩

def accepts (s : Tile) (w : P) : Bool := decide (w = 0 ∨ w = s.u ∨ w = s.v)

def Hit (s : Tile) (n : ℕ) (p : P) : Prop :=
  ∃ i j, (s.t = 0 → i+j = 0) ∧ n = s.time i j ∧ p = s.pos i j

theorem extend {s : Tile} {n : ℕ} {p w : P} (hs : s ∈ seeds) (h : Hit s n p)
    (hw : accepts s w = true) (a : ℕ) (ha : w = 0 → a = 0) :
    Hit s (n + 8*a) (p + a • w) := by
  by_cases hw0 : w = 0
  · simpa [ha hw0] using h
  obtain ⟨i,j,hij,rfl,rfl⟩ := h
  have h0 := (tile_props hs).1.1.1
  simp only [accepts, decide_eq_true_eq] at hw
  rcases hw with h|rfl|rfl
  · contradiction
  · refine ⟨i+a,j,fun he => (hw0 (h0 he).1).elim, by unfold Tile.time; omega, ?_⟩
    simp only [Tile.pos, add_nsmul]
    abel
  · refine ⟨i,j+a,fun he => (hw0 (h0 he).2.1).elim, by unfold Tile.time; omega, ?_⟩
    simp only [Tile.pos, add_nsmul]
    abel

theorem place {s : Tile} (hs : s ∈ seeds) {x y : ℕ} (ht : s.t = 0 → x+y = 0)
    {u v : P} (hu : accepts s u = true) (hv : accepts s v = true)
    (i j : ℕ) (hi : u = 0 → i = 0) (hj : v = 0 → j = 0) :
    On (s.time x y + 8 * (i+j)) (s.pos x y + i • u + j • v) := by
  refine ⟨s,hs,?_⟩
  rw [Nat.mul_add, ← Nat.add_assoc]
  exact extend hs (extend hs ⟨x,y,ht,rfl,rfl⟩ hu i hi) hv j hj

theorem steps_more (n a : ℕ) : steps (n + 8*a) = steps n := by
  have he : (n + 8*a) % 4 = n % 4 := by omega
  unfold steps
  rw [he]

theorem apart_more (n m a : ℕ) (p : P) :
    apart (n + 8*a) (m + 8*a) p = apart n m p := by
  have hr (k t : ℕ) : radius k (t + 8*a) = radius k t := by
    unfold radius
    rw [show (t + 8*a) % 4 = t % 4 by omega]
  unfold apart
  simp only [hr]

def Goal : Option P → ℕ → P → Prop
  | none, n, p => ∃ m q d, n = m+1 ∧ On m q ∧ d ∈ steps n ∧ foldPoint (q+d) = p
  | some d, n, p =>
    On (n+1) (foldPoint (p+d)) ∨
      ∃ m q, m < n+1 ∧ On m q ∧ apart (n+1) m (foldPoint (p+d)-q) = false

def leafOK (s z : Tile) (x y k : ℕ) (d : P) (mode : Option P) : Bool :=
  decide (z.t = 0 → x+y = 0) &&
  match mode with
  | none =>
    decide (s.t = z.time x y + 1 ∧ d ∈ steps s.t) &&
    (accepts z s.u && accepts z s.v) &&
    (sortedP s.p && sortedP s.u && sortedP s.v) &&
    decide (turn k (z.pos x y+d) = s.p ∧ turn k s.u = s.u ∧ turn k s.v = s.v)
  | some w =>
    (accepts z (turn k s.u) && accepts z (turn k s.v)) &&
    (sortedP (turn k (s.p+w)) && sortedP (turn k s.u) && sortedP (turn k s.v)) &&
    (decide (z.time x y = s.t+1 ∧ turn k (s.p+w) = z.pos x y) ||
      (decide (z.time x y < s.t+1) &&
       !(apart (s.t+1) (z.time x y) (turn k (s.p+w) - z.pos x y))))

def Valid (s : Tile) (mode : Option P) : Prop :=
  ∀ i j : ℕ, (s.u = 0 → i = 0) → (s.v = 0 → j = 0) →
    Goal mode (s.time i j) (s.pos i j)

theorem leaf_ok {s z : Tile} {x y k : ℕ} {d : P} {mode : Option P}
    (hz : z ∈ seeds) (h : leafOK s z x y k d mode = true) : Valid s mode := by
  intro i j hi hj
  cases mode with
  | none =>
    simp only [leafOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h0, ⟨⟨⟨ht,hd⟩,hu,hv⟩,⟨ha,hb⟩,hc⟩, hp,hu',hv'⟩ := h
    have hh := place hz h0 hu hv i j hi hj
    refine ⟨_,_,d,by unfold Tile.time at ht ⊢; omega, hh, ?_, ?_⟩
    · rwa [Tile.time, steps_more]
    · have hm : sortedP (turn k (z.pos x y + d)) = true := by rwa [hp]
      have hm' : sortedP (turn k s.u) = true := by rwa [hu']
      have hm'' : sortedP (turn k s.v) = true := by rwa [hv']
      rw [show z.pos x y + i • s.u + j • s.v + d =
        z.pos x y + d + i • s.u + j • s.v by abel,
        translated hm hm' hm'', hp, hu', hv']
      rfl
  | some w =>
    simp only [leafOK, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at h
    obtain ⟨h0, ⟨⟨hu,hv⟩,⟨ha,hb⟩,hc⟩, hq⟩ := h
    have hh := place hz h0 hu hv i j (fun e => hi (turn_ne e)) (fun e => hj (turn_ne e))
    rw [Goal, show s.pos i j + w = s.p+w+i • s.u+j • s.v by unfold Tile.pos; abel,
      translated ha hb hc, show s.time i j + 1 = s.t + 1 + 8*(i+j) by unfold Tile.time; omega]
    rcases hq with ⟨ht,hp⟩|⟨ht,hp⟩
    · left
      rw [hp, ← ht]
      exact hh
    · right
      refine ⟨_,_,Nat.add_lt_add_right ht _,hh,?_⟩
      rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, apart_more]
      exact hp

inductive Tree where
  | leaf (l x y k : ℕ) (d : P)
  | cutU (a b : Tree)
  | cutV (a b : Tree)

def treeOK (m : Option P) : Tree → Tile → Bool
  | .leaf l x y k d, s =>
    match seeds[l]? with
    | none => false
    | some z => leafOK s z x y k d m
  | .cutU a b, s => treeOK m a {s with u := 0} && treeOK m b (s.bump s.u)
  | .cutV a b, s => treeOK m a {s with v := 0} && treeOK m b (s.bump s.v)

theorem tree_ok {t : Tree} {m : Option P} {s : Tile} (h : treeOK m t s = true) :
    Valid s m := by
  induction t generalizing s with
  | leaf l x y k d =>
    rw [treeOK] at h
    split at h
    · contradiction
    · rename_i z he
      obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp he
      exact leaf_ok (List.getElem_mem hl) h
  | cutU a b ia ib =>
    simp only [treeOK, Bool.and_eq_true] at h
    intro i j hi hj
    cases i with
    | zero => simpa [Tile.time, Tile.pos] using ia h.1 0 j (fun _ => rfl) hj
    | succ i =>
      rw [pos_u, show s.time (i+1) j = (s.bump s.u).time i j by
        simp only [Tile.time, Tile.bump]; omega]
      exact ib h.2 i j (fun e => (Nat.succ_ne_zero _ (hi e)).elim) hj
  | cutV a b ia ib =>
    simp only [treeOK, Bool.and_eq_true] at h
    intro i j hi hj
    cases j with
    | zero => simpa [Tile.time, Tile.pos] using ia h.1 i 0 hi (fun _ => rfl)
    | succ j =>
      rw [pos_v, show s.time i (j+1) = (s.bump s.v).time i j by
        simp only [Tile.time, Tile.bump]; omega]
      exact ib h.2 i j hi (fun e => (Nat.succ_ne_zero _ (hj e)).elim)

structure Page where
  s : Tile
  prev : Tree
  next : List (P × Tree)

def pageOK (b : Page) : Bool :=
  (decide (b.s.t = 0) || treeOK none b.prev b.s) &&
  decide (b.next.map Prod.fst = steps (b.s.t+1)) &&
  b.next.all (fun e => treeOK (some e.1) e.2 b.s)

/- 每项依次记录起始数据、父位置证书和四个方向的证书。
   leaf l x y k d 选取 seeds 的第 l 项（从 0 计），取参数 x,y，
   用第 k 种对称变换折回代表区域。d 只用于指定从父位置出发的位移。
   cutU、cutV 分别先处理对应参数为零的部分，再处理正值部分。 -/
def pages : List Page :=
  [⟨⟨0, pt 0 0 0 0, 0, 0⟩, .leaf 0 0 0 0 0,
      [(pt 0 4 0 0, .leaf 1 0 0 0 0),
       (pt 0 0 0 4, .leaf 1 0 0 4 0),
       (pt 0 (-4) 0 0, .leaf 1 0 0 2 0),
       (pt 0 0 0 (-4), .leaf 1 0 0 6 0)]⟩,
   ⟨⟨1, pt 0 4 0 0, va, va⟩, .cutU (.cutV (.leaf 0 0 0 0 (pt 0 4 0 0)) (.leaf 24 0 0 0 (pt 0 4 0 0))) (.leaf 24 0 0 0 (pt 0 4 0 0)),
      [(pt 2 2 0 0, .leaf 3 0 0 0 0),
       (pt 0 0 2 2, .cutU (.cutV (.leaf 2 0 0 0 0) (.leaf 30 0 0 0 0)) (.leaf 30 0 0 0 0)),
       (pt (-2) (-2) 0 0, .cutU (.cutV (.leaf 0 0 0 0 0) (.leaf 24 0 0 0 0)) (.leaf 24 0 0 0 0)),
       (pt 0 0 (-2) (-2), .cutU (.cutV (.leaf 2 0 0 1 0) (.leaf 30 0 0 1 0)) (.leaf 30 0 0 1 0))]⟩,
   ⟨⟨2, pt 0 4 2 2, vb, vc⟩, .cutU (.cutV (.leaf 1 0 0 0 (pt 0 0 2 2)) (.leaf 27 0 0 0 (pt 0 0 2 2))) (.leaf 28 0 0 0 (pt 2 2 0 0)),
      [(pt 4 0 4 0, .leaf 4 0 0 0 0),
       (pt (-4) 0 4 0, .cutU (.leaf 2 0 0 4 0) (.leaf 28 0 0 0 0)),
       (pt (-4) 0 (-4) 0, .cutU (.cutV (.leaf 0 0 0 0 0) (.leaf 22 0 0 0 0)) (.leaf 28 0 0 0 0)),
       (pt 4 0 (-4) 0, .cutU (.cutV (.leaf 1 0 0 0 0) (.leaf 27 0 0 0 0)) (.cutV (.leaf 31 0 0 0 0) (.leaf 27 1 0 0 0)))]⟩,
   ⟨⟨2, pt 2 6 0 0, va, va⟩, .leaf 1 0 0 0 (pt 2 2 0 0),
      [(pt 4 0 4 0, .leaf 5 0 0 0 0),
       (pt (-4) 0 4 0, .leaf 1 0 0 0 0),
       (pt (-4) 0 (-4) 0, .leaf 1 0 0 1 0),
       (pt 4 0 (-4) 0, .leaf 5 0 0 1 0)]⟩,
   ⟨⟨3, pt 4 4 6 2, vb, vc⟩, .leaf 2 0 0 0 (pt 4 0 4 0),
      [(pt 2 1 2 1, .leaf 6 0 0 0 0),
       (pt (-2) (-1) 2 1, .cutU (.leaf 4 0 0 4 0) (.leaf 35 0 0 0 0)),
       (pt (-2) (-1) (-2) (-1), .leaf 2 0 0 0 0),
       (pt 2 1 (-2) (-1), .cutU (.cutV (.leaf 5 0 0 0 0) (.leaf 35 0 0 0 0)) (.cutV (.leaf 5 0 1 0 0) (.leaf 35 1 0 0 0)))]⟩,
   ⟨⟨3, pt 6 6 4 0, va, vb⟩, .cutU (.cutV (.leaf 3 0 0 0 (pt 4 0 4 0)) (.leaf 34 0 0 0 (pt 4 0 4 0))) (.leaf 33 0 0 0 (pt 4 0 (-4) 0)),
      [(pt 2 1 2 1, .leaf 8 0 0 0 0),
       (pt (-2) (-1) 2 1, .cutU (.leaf 4 0 0 0 0) (.leaf 33 0 0 0 0)),
       (pt (-2) (-1) (-2) (-1), .cutU (.cutV (.leaf 3 0 0 0 0) (.leaf 34 0 0 0 0)) (.cutV (.leaf 3 1 0 0 0) (.leaf 34 1 0 0 0))),
       (pt 2 1 (-2) (-1), .leaf 7 0 0 0 0)]⟩,
   ⟨⟨4, pt 6 5 8 3, vb, vc⟩, .leaf 4 0 0 0 (pt 2 1 2 1),
      [(pt 0 4 0 0, .leaf 9 0 0 0 0),
       (pt 0 0 0 4, .cutU (.leaf 10 0 0 4 0) (.leaf 39 0 0 0 0)),
       (pt 0 (-4) 0 0, .cutU (.leaf 4 0 0 4 0) (.leaf 4 1 0 0 0)),
       (pt 0 0 0 (-4), .leaf 4 0 0 0 0)]⟩,
   ⟨⟨4, pt 8 7 2 (-1), va, vb⟩, .leaf 5 0 0 0 (pt 2 1 (-2) (-1)),
      [(pt 0 4 0 0, .leaf 11 0 0 0 0),
       (pt 0 0 0 4, .leaf 5 0 0 0 0),
       (pt 0 (-4) 0 0, .leaf 5 0 0 0 0),
       (pt 0 0 0 (-4), .cutU (.cutV (.leaf 5 0 0 1 0) (.leaf 8 1 0 0 0)) (.cutV (.leaf 5 1 0 1 0) (.leaf 8 2 0 0 0)))]⟩,
   ⟨⟨4, pt 8 7 6 1, va, vb⟩, .leaf 5 0 0 0 (pt 2 1 2 1),
      [(pt 0 4 0 0, .leaf 12 0 0 0 0),
       (pt 0 0 0 4, .cutU (.leaf 10 0 0 0 0) (.leaf 7 0 1 0 0)),
       (pt 0 (-4) 0 0, .leaf 5 0 0 0 0),
       (pt 0 0 0 (-4), .leaf 5 0 0 0 0)]⟩,
   ⟨⟨5, pt 6 9 8 3, vb, vc⟩, .leaf 6 0 0 0 (pt 0 4 0 0),
      [(pt 2 2 0 0, .leaf 14 0 0 0 0),
       (pt 0 0 2 2, .leaf 10 0 0 0 0),
       (pt (-2) (-2) 0 0, .leaf 6 0 0 0 0),
       (pt 0 0 (-2) (-2), .cutU (.cutV (.leaf 8 0 0 0 0) (.leaf 38 0 0 0 0)) (.cutV (.leaf 8 0 1 0 0) (.leaf 38 1 0 0 0)))]⟩,
   ⟨⟨5, pt 8 7 6 5, vb, vc⟩, .cutU (.leaf 6 0 0 4 (pt 0 0 0 4)) (.cutV (.leaf 8 0 1 0 (pt 0 0 0 4)) (.leaf 38 1 0 0 (pt 0 0 0 4))),
      [(pt 2 2 0 0, .leaf 9 0 0 0 0),
       (pt 0 0 2 2, .cutU (.leaf 13 0 0 0 0) (.leaf 40 0 0 0 0)),
       (pt (-2) (-2) 0 0, .leaf 6 0 0 0 0),
       (pt 0 0 (-2) (-2), .leaf 9 0 0 0 0)]⟩,
   ⟨⟨5, pt 8 11 2 (-1), va, vb⟩, .leaf 7 0 0 0 (pt 0 4 0 0),
      [(pt 2 2 0 0, .leaf 15 0 0 0 0),
       (pt 0 0 2 2, .leaf 12 0 0 0 0),
       (pt (-2) (-2) 0 0, .leaf 7 0 0 0 0),
       (pt 0 0 (-2) (-2), .cutU (.cutV (.leaf 11 0 0 1 0) (.leaf 12 1 0 0 0)) (.cutV (.leaf 11 1 0 1 0) (.leaf 12 2 0 0 0)))]⟩,
   ⟨⟨5, pt 8 11 6 1, va, vb⟩, .leaf 8 0 0 0 (pt 0 4 0 0),
      [(pt 2 2 0 0, .leaf 16 0 0 0 0),
       (pt 0 0 2 2, .cutU (.leaf 14 0 0 0 0) (.leaf 11 0 1 0 0)),
       (pt (-2) (-2) 0 0, .leaf 8 0 0 0 0),
       (pt 0 0 (-2) (-2), .leaf 11 0 0 0 0)]⟩,
   ⟨⟨6, pt 8 7 8 7, vc, vc⟩, .leaf 10 0 0 0 (pt 0 0 2 2),
      [(pt 4 0 4 0, .leaf 17 0 0 0 0),
       (pt (-4) 0 4 0, .leaf 9 0 0 4 0),
       (pt (-4) 0 (-4) 0, .leaf 6 0 0 0 0),
       (pt 4 0 (-4) 0, .leaf 9 0 0 0 0)]⟩,
   ⟨⟨6, pt 8 11 8 3, vb, vc⟩, .leaf 9 0 0 0 (pt 2 2 0 0),
      [(pt 4 0 4 0, .leaf 18 0 0 0 0),
       (pt (-4) 0 4 0, .leaf 9 0 0 0 0),
       (pt (-4) 0 (-4) 0, .leaf 9 0 0 0 0),
       (pt 4 0 (-4) 0, .cutU (.cutV (.leaf 12 0 0 0 0) (.leaf 39 0 0 0 0)) (.cutV (.leaf 12 0 1 0 0) (.leaf 39 1 0 0 0)))]⟩,
   ⟨⟨6, pt 10 13 2 (-1), va, vb⟩, .leaf 11 0 0 0 (pt 2 2 0 0),
      [(pt 4 0 4 0, .leaf 20 0 0 0 0),
       (pt (-4) 0 4 0, .leaf 11 0 0 0 0),
       (pt (-4) 0 (-4) 0, .cutU (.cutV (.leaf 11 0 0 1 0) (.leaf 11 0 1 0 0)) (.cutV (.leaf 11 1 0 1 0) (.leaf 11 1 1 0 0))),
       (pt 4 0 (-4) 0, .cutU (.cutV (.leaf 19 0 0 1 0) (.leaf 21 1 0 0 0)) (.cutV (.leaf 19 1 0 1 0) (.leaf 21 2 0 0 0)))]⟩,
   ⟨⟨6, pt 10 13 6 1, va, vb⟩, .leaf 12 0 0 0 (pt 2 2 0 0),
      [(pt 4 0 4 0, .leaf 21 0 0 0 0),
       (pt (-4) 0 4 0, .leaf 12 0 0 0 0),
       (pt (-4) 0 (-4) 0, .leaf 11 0 0 0 0),
       (pt 4 0 (-4) 0, .leaf 19 0 0 0 0)]⟩,
   ⟨⟨7, pt 12 7 12 7, vc, vc⟩, .leaf 13 0 0 0 (pt 4 0 4 0),
      [(pt 2 1 2 1, .leaf 22 0 0 0 0),
       (pt (-2) (-1) 2 1, .leaf 18 0 0 4 0),
       (pt (-2) (-1) (-2) (-1), .leaf 13 0 0 0 0),
       (pt 2 1 (-2) (-1), .leaf 18 0 0 0 0)]⟩,
   ⟨⟨7, pt 12 11 12 3, vb, vc⟩, .leaf 14 0 0 0 (pt 4 0 4 0),
      [(pt 2 1 2 1, .leaf 23 0 0 0 0),
       (pt (-2) (-1) 2 1, .cutU (.leaf 17 0 0 0 0) (.leaf 41 0 0 0 0)),
       (pt (-2) (-1) (-2) (-1), .leaf 14 0 0 0 0),
       (pt 2 1 (-2) (-1), .cutU (.cutV (.leaf 21 0 0 0 0) (.leaf 41 0 0 0 0)) (.cutV (.leaf 21 0 1 0 0) (.leaf 41 1 0 0 0)))]⟩,
   ⟨⟨7, pt 14 13 2 1, va, vb⟩, .leaf 16 0 0 0 (pt 4 0 (-4) 0),
      [(pt 2 1 2 1, .leaf 20 0 0 0 0),
       (pt (-2) (-1) 2 1, .leaf 16 0 0 0 0),
       (pt (-2) (-1) (-2) (-1), .leaf 15 0 0 0 0),
       (pt 2 1 (-2) (-1), .cutU (.cutV (.leaf 24 0 0 0 0) (.leaf 26 1 0 0 0)) (.cutV (.leaf 24 1 0 0 0) (.leaf 26 2 0 0 0)))]⟩,
   ⟨⟨7, pt 14 13 6 (-1), va, vb⟩, .leaf 15 0 0 0 (pt 4 0 4 0),
      [(pt 2 1 2 1, .leaf 25 0 0 0 0),
       (pt (-2) (-1) 2 1, .leaf 16 0 0 0 0),
       (pt (-2) (-1) (-2) (-1), .leaf 15 0 0 0 0),
       (pt 2 1 (-2) (-1), .leaf 19 0 0 0 0)]⟩,
   ⟨⟨7, pt 14 13 10 1, va, vb⟩, .leaf 16 0 0 0 (pt 4 0 4 0),
      [(pt 2 1 2 1, .leaf 26 0 0 0 0),
       (pt (-2) (-1) 2 1, .cutU (.leaf 18 0 0 0 0) (.leaf 15 0 1 0 0)),
       (pt (-2) (-1) (-2) (-1), .leaf 16 0 0 0 0),
       (pt 2 1 (-2) (-1), .leaf 25 0 0 0 0)]⟩,
   ⟨⟨8, pt 14 8 14 8, vc, vc⟩, .leaf 17 0 0 0 (pt 2 1 2 1),
      [(pt 0 4 0 0, .leaf 27 0 0 0 0),
       (pt 0 0 0 4, .leaf 27 0 0 4 0),
       (pt 0 (-4) 0 0, .leaf 17 0 0 4 0),
       (pt 0 0 0 (-4), .leaf 17 0 0 0 0)]⟩,
   ⟨⟨8, pt 14 12 14 4, vb, vc⟩, .leaf 18 0 0 0 (pt 2 1 2 1),
      [(pt 0 4 0 0, .leaf 28 0 0 0 0),
       (pt 0 0 0 4, .leaf 27 0 0 0 0),
       (pt 0 (-4) 0 0, .leaf 18 0 0 0 0),
       (pt 0 0 0 (-4), .leaf 18 0 0 0 0)]⟩,
   ⟨⟨8, pt 16 14 0 0, va, va⟩, .leaf 19 0 0 0 (pt 2 1 (-2) (-1)),
      [(pt 0 4 0 0, .leaf 1 1 0 0 0),
       (pt 0 0 0 4, .leaf 19 0 0 0 0),
       (pt 0 (-4) 0 0, .leaf 15 0 0 0 0),
       (pt 0 0 0 (-4), .leaf 19 0 0 1 0)]⟩,
   ⟨⟨8, pt 16 14 8 0, va, vb⟩, .leaf 20 0 0 0 (pt 2 1 2 1),
      [(pt 0 4 0 0, .leaf 30 0 0 0 0),
       (pt 0 0 0 4, .leaf 21 0 0 0 0),
       (pt 0 (-4) 0 0, .leaf 16 0 0 0 0),
       (pt 0 0 0 (-4), .leaf 19 0 0 0 0)]⟩,
   ⟨⟨8, pt 16 14 12 2, va, vb⟩, .leaf 21 0 0 0 (pt 2 1 2 1),
      [(pt 0 4 0 0, .leaf 31 0 0 0 0),
       (pt 0 0 0 4, .cutU (.leaf 29 0 0 0 0) (.leaf 19 0 1 0 0)),
       (pt 0 (-4) 0 0, .leaf 21 0 0 0 0),
       (pt 0 0 0 (-4), .leaf 21 0 0 0 0)]⟩,
   ⟨⟨9, pt 14 12 14 8, vb, vc⟩, .leaf 23 0 0 0 (pt 0 0 0 4),
      [(pt 2 2 0 0, .leaf 32 0 0 0 0),
       (pt 0 0 2 2, .leaf 2 0 1 0 0),
       (pt (-2) (-2) 0 0, .cutU (.leaf 22 0 0 0 0) (.leaf 42 0 0 0 0)),
       (pt 0 0 (-2) (-2), .leaf 23 0 0 0 0)]⟩,
   ⟨⟨9, pt 14 16 14 4, vb, vc⟩, .leaf 23 0 0 0 (pt 0 4 0 0),
      [(pt 2 2 0 0, .leaf 2 1 0 0 0),
       (pt 0 0 2 2, .leaf 29 0 0 0 0),
       (pt (-2) (-2) 0 0, .leaf 23 0 0 0 0),
       (pt 0 0 (-2) (-2), .cutU (.cutV (.leaf 26 0 0 0 0) (.leaf 42 0 0 0 0)) (.cutV (.leaf 26 0 1 0 0) (.leaf 42 1 0 0 0)))]⟩,
   ⟨⟨9, pt 16 14 12 6, vb, vc⟩, .cutU (.cutV (.leaf 26 0 0 0 (pt 0 0 0 4)) (.leaf 42 0 0 0 (pt 0 0 0 4))) (.cutV (.leaf 26 0 1 0 (pt 0 0 0 4)) (.leaf 42 1 0 0 (pt 0 0 0 4))),
      [(pt 2 2 0 0, .leaf 28 0 0 0 0),
       (pt 0 0 2 2, .leaf 32 0 0 0 0),
       (pt (-2) (-2) 0 0, .leaf 23 0 0 0 0),
       (pt 0 0 (-2) (-2), .leaf 28 0 0 0 0)]⟩,
   ⟨⟨9, pt 16 18 8 0, va, vb⟩, .leaf 25 0 0 0 (pt 0 4 0 0),
      [(pt 2 2 0 0, .leaf 33 0 0 0 0),
       (pt 0 0 2 2, .leaf 31 0 0 0 0),
       (pt (-2) (-2) 0 0, .leaf 25 0 0 0 0),
       (pt 0 0 (-2) (-2), .cutU (.cutV (.leaf 1 1 0 0 0) (.leaf 31 1 0 0 0)) (.cutV (.leaf 1 2 0 0 0) (.leaf 31 2 0 0 0)))]⟩,
   ⟨⟨9, pt 16 18 12 2, va, vb⟩, .leaf 26 0 0 0 (pt 0 4 0 0),
      [(pt 2 2 0 0, .leaf 34 0 0 0 0),
       (pt 0 0 2 2, .cutU (.leaf 2 1 0 0 0) (.leaf 30 0 1 0 0)),
       (pt (-2) (-2) 0 0, .leaf 26 0 0 0 0),
       (pt 0 0 (-2) (-2), .leaf 30 0 0 0 0)]⟩,
   ⟨⟨10, pt 16 14 14 8, vb, vc⟩, .leaf 27 0 0 0 (pt 2 2 0 0),
      [(pt 4 0 4 0, .leaf 35 0 0 0 0),
       (pt (-4) 0 4 0, .leaf 2 0 1 0 0),
       (pt (-4) 0 (-4) 0, .leaf 23 0 0 0 0),
       (pt 4 0 (-4) 0, .leaf 2 1 0 0 0)]⟩,
   ⟨⟨10, pt 18 20 8 0, va, vb⟩, .leaf 30 0 0 0 (pt 2 2 0 0),
      [(pt 4 0 4 0, .leaf 37 0 0 0 0),
       (pt (-4) 0 4 0, .leaf 30 0 0 0 0),
       (pt (-4) 0 (-4) 0, .leaf 30 0 0 0 0),
       (pt 4 0 (-4) 0, .leaf 5 1 0 0 0)]⟩,
   ⟨⟨10, pt 18 20 12 2, va, vb⟩, .leaf 31 0 0 0 (pt 2 2 0 0),
      [(pt 4 0 4 0, .leaf 5 0 1 0 0),
       (pt (-4) 0 4 0, .leaf 31 0 0 0 0),
       (pt (-4) 0 (-4) 0, .leaf 30 0 0 0 0),
       (pt 4 0 (-4) 0, .leaf 36 0 0 0 0)]⟩,
   ⟨⟨11, pt 20 14 18 8, vb, vc⟩, .leaf 32 0 0 0 (pt 4 0 4 0),
      [(pt 2 1 2 1, .leaf 38 0 0 0 0),
       (pt (-2) (-1) 2 1, .leaf 4 0 1 0 0),
       (pt (-2) (-1) (-2) (-1), .leaf 32 0 0 0 0),
       (pt 2 1 (-2) (-1), .leaf 4 1 0 0 0)]⟩,
   ⟨⟨11, pt 22 20 8 2, va, vb⟩, .leaf 34 0 0 0 (pt 4 0 (-4) 0),
      [(pt 2 1 2 1, .leaf 37 0 0 0 0),
       (pt (-2) (-1) 2 1, .leaf 34 0 0 0 0),
       (pt (-2) (-1) (-2) (-1), .leaf 33 0 0 0 0),
       (pt 2 1 (-2) (-1), .leaf 8 1 0 0 0)]⟩,
   ⟨⟨11, pt 22 20 12 0, va, vb⟩, .leaf 33 0 0 0 (pt 4 0 4 0),
      [(pt 2 1 2 1, .leaf 7 0 1 0 0),
       (pt (-2) (-1) 2 1, .leaf 34 0 0 0 0),
       (pt (-2) (-1) (-2) (-1), .leaf 33 0 0 0 0),
       (pt 2 1 (-2) (-1), .leaf 36 0 0 0 0)]⟩,
   ⟨⟨12, pt 22 15 20 9, vb, vc⟩, .leaf 35 0 0 0 (pt 2 1 2 1),
      [(pt 0 4 0 0, .leaf 39 0 0 0 0),
       (pt 0 0 0 4, .leaf 10 0 1 0 0),
       (pt 0 (-4) 0 0, .leaf 4 0 1 0 0),
       (pt 0 0 0 (-4), .leaf 4 1 0 0 0)]⟩,
   ⟨⟨13, pt 22 19 20 9, vb, vc⟩, .leaf 6 1 0 0 (pt 0 0 0 4),
      [(pt 2 2 0 0, .leaf 40 0 0 0 0),
       (pt 0 0 2 2, .leaf 14 0 1 0 0),
       (pt (-2) (-2) 0 0, .leaf 38 0 0 0 0),
       (pt 0 0 (-2) (-2), .leaf 6 1 0 0 0)]⟩,
   ⟨⟨14, pt 24 21 20 9, vb, vc⟩, .leaf 10 1 0 0 (pt 0 0 2 2),
      [(pt 4 0 4 0, .leaf 41 0 0 0 0),
       (pt (-4) 0 4 0, .leaf 14 0 1 0 0),
       (pt (-4) 0 (-4) 0, .leaf 6 1 0 0 0),
       (pt 4 0 (-4) 0, .leaf 9 1 0 0 0)]⟩,
   ⟨⟨15, pt 28 21 24 9, vb, vc⟩, .leaf 40 0 0 0 (pt 4 0 4 0),
      [(pt 2 1 2 1, .leaf 42 0 0 0 0),
       (pt (-2) (-1) 2 1, .leaf 18 0 1 0 0),
       (pt (-2) (-1) (-2) (-1), .leaf 40 0 0 0 0),
       (pt 2 1 (-2) (-1), .leaf 18 1 0 0 0)]⟩,
   ⟨⟨16, pt 30 22 26 10, vb, vc⟩, .leaf 41 0 0 0 (pt 2 1 2 1),
      [(pt 0 4 0 0, .leaf 27 1 0 0 0),
       (pt 0 0 0 4, .leaf 29 0 1 0 0),
       (pt 0 (-4) 0 0, .leaf 18 0 1 0 0),
       (pt 0 0 0 (-4), .leaf 18 1 0 0 0)]⟩]

theorem page_seeds : pages.map Page.s = seeds := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem pages_checked : pages.all pageOK = true := by decide +kernel

theorem local_rules {s : Tile} (hs : s ∈ seeds) :
    (s.t ≠ 0 → Valid s none) ∧ ∀ d ∈ steps (s.t+1), Valid s (some d) := by
  rw [← page_seeds] at hs
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hs
  have h := List.all_eq_true.mp pages_checked b hb
  simp only [pageOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  constructor
  · intro ht
    exact tree_ok (h.1.1.resolve_left ht)
  · intro d hd
    rw [← h.1.2] at hd
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
    exact tree_ok (List.all_eq_true.mp h.2 e he)

theorem restrictions {s : Tile} {i j : ℕ} (hs : s ∈ seeds) (h : s.t = 0 → i+j = 0) :
    (s.u = 0 → i = 0) ∧ (s.v = 0 → j = 0) := by
  by_cases e : s.t = 0
  · specialize h e
    constructor <;> intro <;> omega
  · obtain ⟨hu,hv⟩ := (tile_props hs).1.1.2 e
    exact ⟨fun a => (hu a).elim, fun a => (hv a).elim⟩

theorem prev_rule {n : ℕ} {p : P} (hp : On (n+1) p) : Goal none (n+1) p := by
  obtain ⟨s,hs,i,j,hij,ht,rfl⟩ := hp
  have ht' : s.t ≠ 0 := by unfold Tile.time at ht; omega
  obtain ⟨hi,hj⟩ := restrictions hs hij
  rw [ht]
  exact (local_rules hs).1 ht' i j hi hj

theorem next_rule {n : ℕ} {p d : P} (hp : On n p) (hd : d ∈ steps (n+1)) :
    Goal (some d) n p := by
  obtain ⟨s,hs,i,j,hij,rfl,rfl⟩ := hp
  obtain ⟨hi,hj⟩ := restrictions hs hij
  rw [show s.time i j + 1 = s.t+1+8*(i+j) by unfold Tile.time; omega, steps_more] at hd
  exact (local_rules hs).2 d hd i j hi hj

theorem initial (p : P) : On 0 p ↔ p = 0 := by
  constructor
  · rintro ⟨s,hs,i,j,_,ht,rfl⟩
    unfold Tile.time at ht
    have h0 := (tile_props hs).1.1.1 (by omega)
    simp [Tile.pos,h0.1,h0.2.1,h0.2.2]
  · rintro rfl
    exact ⟨⟨0,0,0,0⟩, by decide, 0, 0, fun _ => rfl, rfl, by simp [Tile.pos]⟩

theorem layer_iff (n : ℕ) (p : P) : p ∈ layer n ↔ On n p := by
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    cases n with
    | zero => simp [layer, initial]
    | succ n =>
      rw [layer.eq_2]
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset]
      constructor
      · rintro ⟨⟨q,hq,d,hd,rfl⟩,hall⟩
        have hx := next_rule ((ih n (by omega) q).mp hq) hd
        rw [Goal] at hx
        rcases hx with hx|⟨m,z,hm,hz,ha⟩
        · exact hx
        · have h := hall ⟨m,hm⟩ z ((ih m hm z).mpr hz)
          exact absurd (ha.symm.trans h) (by decide)
      · intro hp
        constructor
        · obtain ⟨m,q,d,he,hq,hd,heq⟩ := prev_rule hp
          have em : m = n := by omega
          subst m
          exact ⟨q,(ih n (by omega) q).mpr hq,d,hd,heq⟩
        · intro m q hq
          exact different hp ((ih m m.isLt q).mp hq) m.isLt

/- 每组坐标的轨道大小不随参数变化。 -/
def shapeOK (s : Tile) : Bool :=
  decide (s.t ≤ 16 ∧ (s.u = s.v → s.t ≤ 8) ∧
    (s.p = 0 → s.u = 0 ∧ s.v = 0) ∧ (s.p ≠ 0 → 0 < s.p.1) ∧
    (s.p.2 = 0 → s.u.2 = 0 ∧ s.v.2 = 0) ∧
    (s.p.1 = s.p.2 → s.u.1 = s.u.2 ∧ s.v.1 = s.v.2))

theorem shape_checked : seeds.all shapeOK = true := by decide +kernel

theorem weight_pos {s : Tile} (hs : s ∈ seeds) (i j : ℕ) :
    weight (s.pos i j) = weight s.p := by
  have h := List.all_eq_true.mp shape_checked s hs
  simp only [shapeOK, decide_eq_true_eq] at h
  obtain ⟨_,_,h0,hp,hy,hxy⟩ := h
  by_cases e : s.p = 0
  · simp [Tile.pos,(h0 e).1,(h0 e).2]
  have hst := tile_props hs
  have h₁ := hst.1.2
  have h₂ := sorted_mul hst.2.1 i
  have h₃ := sorted_mul hst.2.2 j
  simp only [sortedP, decide_eq_true_eq] at h₁ h₂ h₃
  have pos : 0 < (s.pos i j).1 := by
    simp only [Tile.pos, Prod.fst_add]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (hp e)
      (h₂.1.trans h₂.2)) (h₃.1.trans h₃.2)
  have ne : s.pos i j ≠ 0 := fun he => pos.ne' (congrArg Prod.fst he)
  have ey : (s.pos i j).2 = 0 ↔ s.p.2 = 0 := by
    constructor
    · intro he
      by_contra hn
      exact (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
        (lt_of_le_of_ne h₁.1 (Ne.symm hn)) h₂.1) h₃.1).ne' he
    · intro he
      simp [Tile.pos,he,(hy he).1,(hy he).2]
  have exy : (s.pos i j).1 = (s.pos i j).2 ↔ s.p.1 = s.p.2 := by
    constructor
    · intro he
      by_contra hn
      exact (add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le
        (lt_of_le_of_ne h₁.2 (Ne.symm hn)) h₂.2) h₃.2).ne' he
    · intro he
      simp [Tile.pos,he,(hxy he).1,(hxy he).2]
  simp only [weight, ne, e, if_false, ey, exy]

/- 固定总参数 q = (n-t)/8，若两方向不同则有 q+1 个中心，
   若相同则只有一个。下面分别证明覆盖性、单射性与各组互不相交。 -/
def size (s : Tile) (n : ℕ) : ℕ :=
  if s.t ≤ n ∧ s.t % 8 = n % 8 ∧ (s.t = 0 → n = 0) then
    if s.u = s.v then 1 else (n-s.t)/8+1
  else 0

def atIndex (s : Tile) (n i : ℕ) : P := s.pos i ((n-s.t)/8-i)
def row (s : Tile) (n : ℕ) : Finset P :=
  (Finset.range (size s n)).image (atIndex s n)

theorem row_iff (s : Tile) (n : ℕ) (p : P) : p ∈ row s n ↔ Hit s n p := by
  simp only [row, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    unfold size at hi
    split at hi
    · have ha : i ≤ (n-s.t)/8 := by split at hi <;> omega
      refine ⟨i,(n-s.t)/8-i,?_,?_,rfl⟩
      · omega
      · unfold Tile.time
        omega
    · omega
  · rintro ⟨i,j,h0,rfl,rfl⟩
    have he : (s.time i j - s.t)/8 = i+j := by unfold Tile.time; omega
    have ha : s.t ≤ s.time i j ∧ s.t % 8 = s.time i j % 8 ∧
        (s.t = 0 → s.time i j = 0) := by unfold Tile.time; omega
    rw [size, if_pos ha]
    by_cases hu : s.u = s.v
    · refine ⟨0, by rw [if_pos hu]; omega, ?_⟩
      simp [atIndex,he,Tile.pos,hu,add_mul,add_assoc]
    · refine ⟨i, by rw [if_neg hu,he]; omega, ?_⟩
      rw [atIndex,he,Nat.add_sub_cancel_left]

theorem index_inj (s : Tile) (n : ℕ) :
    Set.InjOn (atIndex s n) (↑(Finset.range (size s n))) := by
  intro i hi j hj he
  simp only [Finset.mem_coe, Finset.mem_range, size] at hi hj
  by_cases hu : s.u = s.v
  · simp only [hu, if_true] at hi hj
    split at hi <;> split at hj <;> omega
  simp only [if_neg hu] at hi hj
  have hai : i ≤ (n-s.t)/8 := by split at hi <;> omega
  have haj : j ≤ (n-s.t)/8 := by split at hj <;> omega
  have eq (l : ℕ) (hl : l ≤ (n-s.t)/8) :
      atIndex s n l = s.p + ((n-s.t)/8) • s.v + l • (s.u - s.v) := by
    have a := congrArg (fun x : ℕ => x • s.v) (Nat.sub_add_cancel hl)
    simp only [add_nsmul] at a
    rw [atIndex, Tile.pos, smul_sub, ← a]
    abel
  rw [eq i hai, eq j haj, add_right_inj] at he
  have he' : (i : ℤ) • (s.u-s.v) = (j : ℤ) • (s.u-s.v) := by simpa using he
  exact Int.ofNat_inj.mp (smul_left_injective ℤ (sub_ne_zero.mpr hu) he')

theorem row_sum {s : Tile} (hs : s ∈ seeds) (n : ℕ) :
    ∑ p ∈ row s n, weight p = size s n * weight s.p := by
  rw [row, Finset.sum_image (index_inj s n)]
  simp [atIndex, weight_pos hs]

theorem rows_disjoint (n : ℕ) :
    (↑seeds.toFinset : Set Tile).PairwiseDisjoint (fun s => row s n) := by
  intro s hs z hz hne
  simp only [Finset.mem_coe, List.mem_toFinset] at hs hz
  apply Finset.disjoint_left.mpr
  intro p h₁ h₂
  obtain ⟨i,j,hs0,ht,hp⟩ := (row_iff s n p).mp h₁
  obtain ⟨l,r,hz0,ht',hp'⟩ := (row_iff z n p).mp h₂
  by_cases he : s.t = 0
  · have he' : z.t = 0 := by unfold Tile.time at ht ht'; omega
    have a := (tile_props hs).1.1.1 he
    have b := (tile_props hz).1.1.1 he'
    apply hne
    cases s
    cases z
    simp only at he he' a b
    simp [he,he',a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2]
  have hmod : s.t % 8 = z.t % 8 := by unfold Tile.time at ht ht'; omega
  have htst := ((pair_proof hs hz he).2.resolve_left (not_not.mpr hmod)).resolve_left hne
  obtain ⟨k,_,hk⟩ := test_ok htst i j l r (by omega)
  rw [← hp, ← hp', sub_self, proj_zero] at hk
  simp [pass] at hk

theorem by_rows (n : ℕ) : layer n = seeds.toFinset.biUnion (fun s => row s n) := by
  ext p
  simp only [layer_iff, Finset.mem_biUnion, List.mem_toFinset, row_iff, On, Hit]

def total (n : ℕ) := ∑ s ∈ seeds.toFinset, size s n * weight s.p

theorem count (n : ℕ) : a n = total n := by
  rw [a, by_rows, Finset.sum_biUnion (rows_disjoint n)]
  exact Finset.sum_congr rfl fun s hs => row_sum (List.mem_toFinset.mp hs) n

def gain (r : ℕ) (s : Tile) : ℕ :=
  if s.t % 8 = r ∧ s.u ≠ s.v then weight s.p else 0

theorem size_step {s : Tile} (hs : s ∈ seeds) (n : ℕ) (hn : 0 < n) :
    size s (n+8) * weight s.p = size s n * weight s.p + gain (n%8) s := by
  have h := List.all_eq_true.mp shape_checked s hs
  simp only [shapeOK, decide_eq_true_eq] at h
  obtain ⟨ht,hu,_⟩ := h
  by_cases eq : s.u = s.v
  · have hh := hu eq
    have he : size s (n+8) = size s n := by
      have hc : (s.t ≤ n+8 ∧ s.t % 8 = (n+8) % 8 ∧ (s.t = 0 → n+8 = 0)) ↔
          (s.t ≤ n ∧ s.t % 8 = n % 8 ∧ (s.t = 0 → n = 0)) := by
        rw [Nat.add_mod_right]
        constructor
        · rintro ⟨_,hm,h0⟩
          exact ⟨by omega, hm, fun h => by have := h0 h; omega⟩
        · rintro ⟨he,hm,h0⟩
          exact ⟨by omega, hm, fun h => by have := h0 h; omega⟩
      simp only [size, if_pos eq, hc]
    simp [he, gain, eq]
  by_cases hm : s.t % 8 = n % 8
  · have hz : s.t ≠ 0 := by
      intro h0
      obtain ⟨u,v,_⟩ := (tile_props hs).1.1.1 h0
      exact eq (u.trans v.symm)
    have he : size s (n+8) = size s n + 1 := by
      simp only [size, if_neg eq]
      split_ifs <;> omega
    simp [he, gain, hm, eq, add_mul]
  · have he : size s (n+8) = size s n := by
      unfold size
      split_ifs <;> omega
    simp [he, gain, hm]

theorem distinct : seeds.Nodup := by decide +kernel

theorem gains (r : ℕ) (hr : r < 8) :
    ∑ s ∈ seeds.toFinset, gain r s = if r % 2 = 0 then 32 else 40 := by
  rw [List.sum_toFinset _ distinct]
  interval_cases r <;> decide +kernel

theorem jump (n : ℕ) (hn : 0 < n) :
    a (n+8) = a n + if n % 2 = 0 then 32 else 40 := by
  rw [count, count, total, total]
  have hm : n % 8 % 2 = n % 2 := by omega
  rw [← hm, ← gains (n%8) (by omega), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s hs => size_step (List.mem_toFinset.mp hs) n hn

theorem recurrence (n : ℕ) (hn : 10 < n) :
    (a n : ℤ) = a (n - 2) + a (n - 8) - a (n - 10) := by
  have h := jump (n-8) (by omega)
  have g := jump (n-10) (by omega)
  rw [show n-8+8 = n by omega, show (n-8)%2 = (n-10)%2 by omega] at h
  rw [show n-10+8 = n-2 by omega] at g
  omega

open PowerSeries

theorem numerator (n : ℕ) :
    coeff n (X ^ 10 + 4 * X ^ 9 + 3 * X ^ 8 + 4 * X ^ 7 + 4 * X ^ 6 + 16 * X ^ 5 +
      12 * X ^ 4 + 12 * X ^ 3 + 11 * X ^ 2 + 4 * X + 1 : PowerSeries ℤ) =
      (if n = 10 then 1 else 0) + (if n = 9 then 4 else 0) +
      (if n = 8 then 3 else 0) + (if n = 7 then 4 else 0) +
      (if n = 6 then 4 else 0) + (if n = 5 then 16 else 0) +
      (if n = 4 then 12 else 0) + (if n = 3 then 12 else 0) +
      (if n = 2 then 11 else 0) + (if n = 1 then 4 else 0) + (if n = 0 then 1 else 0) := by
  rw [show (4 * X : PowerSeries ℤ) = 4 * X ^ 1 by rw [pow_one]]
  simp only [map_add, show (4 : PowerSeries ℤ) = C 4 by norm_num,
    show (3 : PowerSeries ℤ) = C 3 by norm_num, show (12 : PowerSeries ℤ) = C 12 by norm_num,
    show (11 : PowerSeries ℤ) = C 11 by norm_num, show (16 : PowerSeries ℤ) = C 16 by norm_num,
    coeff_X_pow, coeff_C_mul_X_pow, coeff_one]

end SquareGrowth

open SquareGrowth PowerSeries

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a261958_c2.main := by
  refine ⟨recurrence, PowerSeries.ext fun n => ?_⟩
  rw [show ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) * (X ^ 4 + 1) : PowerSeries ℤ) =
    1 - X ^ 2 - X ^ 8 + X ^ 10 by ring, numerator]
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, coeff_mul_X_pow', coeff_mk]
  by_cases hn : 10 < n
  · have h := recurrence n hn
    simp only [if_pos (show 2 ≤ n by omega), if_pos (show 8 ≤ n by omega),
      if_pos hn.le, if_neg (show n ≠ 10 by omega), if_neg (show n ≠ 9 by omega),
      if_neg (show n ≠ 8 by omega), if_neg (show n ≠ 7 by omega),
      if_neg (show n ≠ 6 by omega), if_neg (show n ≠ 5 by omega),
      if_neg (show n ≠ 4 by omega), if_neg (show n ≠ 3 by omega),
      if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 1 by omega),
      if_neg (show n ≠ 0 by omega)]
    omega
  · have hle : n ≤ 10 := by omega
    simp only [count, total, List.sum_toFinset _ distinct]
    interval_cases n <;> decide +kernel

