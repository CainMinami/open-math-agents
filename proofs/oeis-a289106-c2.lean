import OMAStatements.S_oeis_a289106_c2

/-!
七块替换的构造参考了 A289104 长度证明中的带邻居标记的替换
（@agchua，https://github.com/lefttosolve2/open-math-agents/pull/34034）。
这里直接验证两轮替换，并对任意前缀证明一致的计数误差界。
-/

namespace A289106

open OMA.S_oeis_a289106_c2 Filter Topology

inductive Tile where
  | A | B | C | D | E | F | G
  deriving DecidableEq

open Tile

def bits : Tile → List Bool
  | A => [false,false]
  | B => [false,true,false,false]
  | C => [true]
  | D => [true,false,false,true,false,false]
  | E => [true,false,false,true,false,true,false,false]
  | F => [true,false,true]
  | G => [false,true,false,true,false,false]

def mid : Tile → List Bool
  | A | F => [false,false,false,true]
  | B => [false,false,true,true,false,false,true]
  | C => [false,true]
  | D => [false,false,false,false,true,true,false,false,true]
  | E => [false,false,false,false,true,true,false,true,true,false,false,true]
  | G => [false,false,true,true,false,true,true,false,false,true]

def sub : Tile → List Tile
  | A | F => [D,C]
  | B => [E,A,C]
  | C => [F]
  | D => [D,G,A,C]
  | E => [D,G,B,A,C]
  | G => [E,B,A,C]

def seed := [A,B,B,C]

def blocks : ℕ → List Tile
  | 0 => []
  | k+1 => seed ++ (blocks k).flatMap sub

def front := [false,false,true,false,false,false]
def center := [false,false,true,false,false,false,false,false,false,true]
def word (k : ℕ) := front ++ (blocks k).flatMap bits

/- 第一轮的块边界有时要从左边借一个 0，第二轮总是借一个 1。 -/
def src : Tile → Bool
  | A | B | C | G => true
  | _ => false

def dst : Tile → Bool
  | C | F => false
  | _ => true

def carry : Bool → List Bool
  | true => [false]
  | false => []

inductive Fits : Bool → List Tile → Prop
  | nil : Fits false []
  | cons (t : Tile) {ts : List Tile} : Fits (dst t) ts → Fits (src t) (t :: ts)

lemma fitSub (ts : List Tile) : Fits false (ts.flatMap sub) := by
  induction ts with
  | nil => exact .nil
  | cons t ts ih =>
    cases t
    · exact .cons D (.cons C ih)
    · exact .cons E (.cons A (.cons C ih))
    · exact .cons F ih
    · exact .cons D (.cons G (.cons A (.cons C ih)))
    · exact .cons D (.cons G (.cons B (.cons A (.cons C ih))))
    · exact .cons D (.cons C ih)
    · exact .cons E (.cons B (.cons A (.cons C ih)))

lemma fitBlocks (k : ℕ) : Fits true (blocks (k+1)) :=
  .cons A (.cons B (.cons B (.cons C (fitSub (blocks k)))))

lemma starts {ts : List Tile} (h : Fits false ts) (v : List Bool) :
    ∃ r, ts.flatMap bits ++ true :: v = true :: r := by
  generalize he : (false : Bool) = b at h
  cases h with
  | nil => exact ⟨v, rfl⟩
  | cons t h =>
    cases t <;> cases he
    all_goals exact ⟨_, rfl⟩

lemma firstTile (t : Tile) (w : List Bool) (hw : dst t = false → ∃ r, w = true :: r) :
    carry (src t) ++ step (bits t ++ w) = mid t ++ (carry (dst t) ++ step w) := by
  cases t <;> first | rfl | (obtain ⟨r, rfl⟩ := hw rfl; rfl)

lemma firstPass {b : Bool} {ts : List Tile} (h : Fits b ts) (v : List Bool) :
    ∃ r, carry b ++ step (ts.flatMap bits ++ true :: v) = ts.flatMap mid ++ r := by
  induction h with
  | nil => exact ⟨_, rfl⟩
  | @cons t ts h ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r, ?_⟩
    simp only [List.flatMap_cons, List.append_assoc]
    rw [firstTile t _ (fun he => starts (he ▸ h) v), hr]

def image (t : Tile) := (sub t).flatMap bits

lemma secondTile (t : Tile) (v : List Bool) :
    true :: step (mid t ++ v) = image t ++ true :: step v := by
  cases t <;> rfl

lemma secondPass (ts : List Tile) (v : List Bool) :
    true :: step (ts.flatMap mid ++ v) = (ts.flatMap sub).flatMap bits ++ true :: step v := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.flatMap_cons, List.flatMap_append, List.append_assoc]
    rw [secondTile, ih]
    rfl

lemma twoPass (k : ℕ) (v : List Bool) :
    ∃ r, step (step (word (k+1) ++ true :: v)) = word (k+2) ++ true :: r := by
  obtain ⟨r, hr⟩ := firstPass (fitBlocks k) v
  have h₁ : step (word (k+1) ++ true :: v) = center ++ ((blocks (k+1)).flatMap mid ++ r) :=
    congrArg (center ++ ·) hr
  rw [h₁]
  refine ⟨step r, ?_⟩
  have h₂ := congrArg ((front ++ seed.flatMap bits) ++ ·) (secondPass (blocks (k+1)) r)
  unfold word
  rw [blocks, List.flatMap_append]
  simp only [List.append_assoc] at h₂ ⊢
  exact h₂

lemma initial (k : ℕ) : ∃ r, iter k = false :: false :: r := by
  induction k with
  | zero => exact ⟨[], rfl⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih
    rw [iter, hr]
    exact ⟨true :: false :: step r, rfl⟩

lemma stable (k : ℕ) : ∀ᶠ j in atTop, ∃ r, iter j = word (k+1) ++ true :: r := by
  induction k with
  | zero =>
    refine eventually_atTop.2 ⟨4, ?_⟩
    intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 4 := ⟨j-4, by omega⟩
    obtain ⟨r, hr⟩ := initial i
    rw [iter, iter, iter, iter, hr]
    exact ⟨_, rfl⟩
  | succ k ih =>
    obtain ⟨N, hN⟩ := eventually_atTop.1 ih
    refine eventually_atTop.2 ⟨N+2, ?_⟩
    intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j-2, by omega⟩
    obtain ⟨v, hv⟩ := hN i (by omega)
    rw [iter, iter, hv]
    exact twoPass k v

/- 任意平铺前缀分成若干完整块及至多一个块的真前缀。 -/
lemma splitPrefix {α β : Type} (f : α → List β) {ts : List α} {u : List β}
    (h : u <+: ts.flatMap f) :
    ∃ x y, x <+: ts ∧ u = x.flatMap f ++ y ∧
      (y = [] ∨ ∃ t : α, y <+: f t ∧ y.length < (f t).length) := by
  induction ts generalizing u with
  | nil =>
    have hu : u = [] := h.eq_of_length (by simpa using h.length_le)
    exact ⟨[], [], by simp, hu, .inl rfl⟩
  | cons t ts ih =>
    rw [List.flatMap_cons] at h
    by_cases h₁ : (f t).length ≤ u.length
    · have h₂ : f t <+: u := by
        rcases List.prefix_or_prefix_of_prefix h (List.prefix_append (f t) (ts.flatMap f)) with a | a
        · rw [a.eq_of_length (le_antisymm a.length_le h₁)]
        · exact a
      obtain ⟨v, hv⟩ := h₂
      rw [← hv, List.prefix_append_right_inj] at h
      obtain ⟨x, y, hx, he, hy⟩ := ih h
      refine ⟨t :: x, y, ?_, ?_, hy⟩
      · obtain ⟨z, hz⟩ := hx
        exact ⟨z, by simp [hz]⟩
      · rw [← hv, he, List.flatMap_cons, List.append_assoc]
    · refine ⟨[], u, by simp, rfl, .inr ⟨t, ?_, by omega⟩⟩
      rcases List.prefix_or_prefix_of_prefix h (List.prefix_append (f t) (ts.flatMap f)) with a | a
      · exact a
      · exact False.elim (h₁ a.length_le)

noncomputable def R : ℝ := (3 + Real.sqrt 5) / 2
noncomputable def err (w : List Bool) : ℝ := w.length - R * w.count true
noncomputable def wt (x : List Tile) := err (x.flatMap image)

lemma rQuad : R ^ 2 = 3 * R - 1 := by
  unfold R
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

lemma rBounds : 261 / 100 ≤ R ∧ R ≤ 263 / 100 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hp := Real.sqrt_nonneg (5 : ℝ)
  unfold R
  constructor <;> nlinarith

lemma err_append (a b : List Bool) : err (a ++ b) = err a + err b := by
  simp only [err, List.length_append, List.count_append, Nat.cast_add]
  ring

lemma wt_append (a b : List Tile) : wt (a ++ b) = wt a + wt b := by
  rw [wt, List.flatMap_append, err_append]
  rfl

lemma image_counts (t : Tile) :
    ((sub t).flatMap image).length + (image t).count true = 3 * (image t).length ∧
    ((sub t).flatMap image).count true = (image t).length := by
  cases t <;> decide

lemma contract_one (t : Tile) : wt (sub t) = (3 - R) * err (image t) := by
  obtain ⟨hl, hc⟩ := image_counts t
  have hl' : (((sub t).flatMap image).length : ℝ) + (image t).count true =
      3 * (image t).length := by exact_mod_cast hl
  unfold wt err
  rw [hc]
  linarith only [hl', congrArg (fun x : ℝ => x * (image t).count true) rQuad]

lemma contract (ts : List Tile) : wt (ts.flatMap sub) = (3 - R) * wt ts := by
  induction ts with
  | nil => simp [wt, err]
  | cons t ts ih =>
    rw [List.flatMap_cons, wt_append, ih, contract_one, ← mul_add]
    simp only [wt, List.flatMap_cons, err_append]

/- 用有理端点检验短块。两个整数不等式分别给出误差的下界和上界，单位为 1/100。 -/
def box (l h : ℤ) (w : List Bool) : Prop :=
  l ≤ 100 * (w.length : ℤ) - 263 * w.count true ∧
  100 * (w.length : ℤ) - 261 * w.count true ≤ h

instance (l h : ℤ) (w : List Bool) : Decidable (box l h w) := by
  unfold box
  infer_instance

lemma box_bound {l h : ℤ} {w : List Bool} (b : box l h w) :
    (l : ℝ) / 100 ≤ err w ∧ err w ≤ (h : ℝ) / 100 := by
  have hl : (l : ℝ) ≤ 100 * w.length - 263 * (w.count true : ℝ) := by exact_mod_cast b.1
  have hh : 100 * (w.length : ℝ) - 261 * w.count true ≤ (h : ℝ) := by exact_mod_cast b.2
  have hc : 0 ≤ (w.count true : ℝ) := by positivity
  unfold err
  constructor
  · linarith only [hl, mul_le_mul_of_nonneg_right rBounds.2 hc]
  · linarith only [hh, mul_le_mul_of_nonneg_right rBounds.1 hc]

lemma subCheck (t : Tile) : ∀ i : Fin (sub t).length,
    box 0 450 (((sub t).take i.val).flatMap image) := by
  cases t <;> decide

lemma seedCheck : ∀ i : Fin seed.length, box (-100) 100 ((seed.take i.val).flatMap image) := by
  decide

lemma imageCheck (t : Tile) : ∀ i : Fin (image t).length,
    box (-200) 500 ((image t).take i.val) := by
  cases t <;> decide

lemma seedBound : -219 / 100 ≤ wt seed ∧ wt seed ≤ -193 / 100 := by
  have h := box_bound (show box (-219) (-193) (seed.flatMap image) by decide)
  norm_num [wt] at h ⊢
  exact h

lemma subBound {y : List Tile}
    (h : y = [] ∨ ∃ t : Tile, y <+: sub t ∧ y.length < (sub t).length) :
    0 ≤ wt y ∧ wt y ≤ 45 / 10 := by
  rcases h with rfl | ⟨t, hp, hl⟩
  · norm_num [wt, err]
  have hb := box_bound (subCheck t ⟨y.length, hl⟩)
  change 0 ≤ err (y.flatMap image) ∧ err (y.flatMap image) ≤ 45 / 10
  rw [List.prefix_iff_eq_take.mp hp]
  norm_num at hb ⊢
  exact hb

lemma imageBound {y : List Bool}
    (h : y = [] ∨ ∃ t : Tile, y <+: image t ∧ y.length < (image t).length) :
    -2 ≤ err y ∧ err y ≤ 5 := by
  rcases h with rfl | ⟨t, hp, hl⟩
  · norm_num [err]
  have hb := box_bound (imageCheck t ⟨y.length, hl⟩)
  rw [List.prefix_iff_eq_take.mp hp]
  norm_num at hb ⊢
  exact hb

lemma cut {α : Type} {u x y : List α} (h : u <+: x ++ y) :
    (u <+: x ∧ u.length < x.length) ∨ ∃ v, u = x ++ v ∧ v <+: y := by
  have h' : x <+: u → ∃ v, u = x ++ v ∧ v <+: y := by
    rintro ⟨v, hv⟩
    rw [← hv, List.prefix_append_right_inj] at h
    exact ⟨v, hv.symm, h⟩
  rcases List.prefix_or_prefix_of_prefix h (List.prefix_append x y) with a | a
  · rcases lt_or_eq_of_le a.length_le with hl | hl
    · exact .inl ⟨a, hl⟩
    · exact .inr (h' (by rw [a.eq_of_length hl]))
  · exact .inr (h' a)

lemma weightBound (k : ℕ) {u : List Tile} (hu : u <+: blocks k) :
    -37 / 10 ≤ wt u ∧ wt u ≤ 45 / 10 := by
  induction k generalizing u with
  | zero =>
    have he : u = [] := hu.eq_of_length (by simpa [blocks] using hu.length_le)
    rw [he]
    norm_num [wt, err]
  | succ k ih =>
    rw [blocks] at hu
    rcases cut hu with ⟨hp, hl⟩ | ⟨v, rfl, hv⟩
    · have hb := box_bound (seedCheck ⟨u.length, hl⟩)
      unfold wt
      rw [List.prefix_iff_eq_take.mp hp]
      norm_num at hb
      constructor <;> linarith [hb.1, hb.2]
    obtain ⟨x, y, hx, rfl, hy⟩ := splitPrefix sub hv
    rw [wt_append, wt_append, contract]
    obtain ⟨hxl, hxh⟩ := ih hx
    obtain ⟨hyl, hyh⟩ := subBound hy
    obtain ⟨hsl, hsh⟩ := seedBound
    have hpos : 0 ≤ 3 - R := by linarith [rBounds.2]
    constructor
    · linarith only [hsl, hyl, rBounds.1, mul_le_mul_of_nonneg_left hxl hpos]
    · linarith only [hsh, hyh, rBounds.1, mul_le_mul_of_nonneg_left hxh hpos]

def base := front ++ seed.flatMap bits

lemma word_eq (k : ℕ) : word (k+1) = base ++ (blocks k).flatMap image := by
  have hh (ts : List Tile) : (ts.flatMap sub).flatMap bits = ts.flatMap image := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.flatMap_cons, List.flatMap_append, ih, image]
  unfold word base
  rw [blocks, List.flatMap_append, hh, List.append_assoc]

lemma discrepancy (k : ℕ) {u : List Bool} (hu : u <+: word (k+1)) (hn : 5 ≤ u.count true) :
    0 < err u ∧ err u < 17 := by
  rw [word_eq] at hu
  rcases cut hu with ⟨⟨v, hv⟩, _⟩ | ⟨v, rfl, hv⟩
  · have hc : base.count true = 4 := by decide
    rw [← hv, List.count_append] at hc
    omega
  obtain ⟨x, y, hx, rfl, hy⟩ := splitPrefix image hv
  have hb := box_bound (show box 648 656 base by decide)
  norm_num at hb
  obtain ⟨hl, hh⟩ := weightBound k hx
  obtain ⟨hyl, hyh⟩ := imageBound hy
  unfold wt at hl hh
  rw [err_append, err_append]
  constructor <;> linarith [hb.1, hb.2]

lemma grows (k : ℕ) : k ≤ (blocks k).length := by
  have aux (ts : List Tile) : ts.length ≤ (ts.flatMap sub).length := by
    induction ts with
    | nil => exact le_rfl
    | cons t ts ih =>
      have ht : 1 ≤ (sub t).length := by cases t <;> decide
      rw [List.length_cons, List.flatMap_cons, List.length_append]
      omega
  induction k with
  | zero => omega
  | succ k ih =>
    rw [blocks, List.length_append]
    have hs : seed.length = 4 := rfl
    have := aux (blocks k)
    omega

lemma enough (k : ℕ) : k < (word (k+1)).count true := by
  have aux (ts : List Tile) : ts.length ≤ (ts.flatMap image).count true := by
    induction ts with
    | nil => exact le_rfl
    | cons t ts ih =>
      have ht : 1 ≤ (image t).count true := by cases t <;> decide
      rw [List.length_cons, List.flatMap_cons, List.count_append]
      omega
  rw [word_eq, List.count_append]
  have hb : base.count true = 4 := by decide
  have := (grows k).trans (aux (blocks k))
  omega

lemma locate {w : List Bool} {n : ℕ} (h : n < w.count true) :
    ∃ u v, w = u ++ true :: v ∧ u.count true = n := by
  induction w generalizing n with
  | nil => simp at h
  | cons b w ih =>
    cases b
    · simp at h
      obtain ⟨u, v, hu, hn⟩ := ih h
      exact ⟨false :: u, v, by simp [hu], by simp [hn]⟩
    · cases n with
      | zero => exact ⟨[], w, rfl, rfl⟩
      | succ n =>
        simp at h
        obtain ⟨u, v, hu, hn⟩ := ih h
        exact ⟨true :: u, v, by simp [hu], by simp [hn]⟩

lemma toPosition {k n p : ℕ} {u v : List Bool} (he : word (k+1) = u ++ true :: v)
    (hn : u.count true + 1 = n) (hp : u.length + 1 = p) : Position n p := by
  filter_upwards [stable k] with j hj
  obtain ⟨r, hr⟩ := hj
  exact ⟨u, v ++ true :: r, by simp [hr, he], hn, hp⟩

def Result (n p : ℕ) : Prop :=
  (1 ≤ n → Position n p) ∧ (n = 4 → p = 17) ∧
  (5 ≤ n → R * n < (p : ℝ) ∧ (p : ℝ) < 4 * n ∧ (p : ℝ) < R * n + 17)

lemma large (n : ℕ) (hn : 13 ≤ n) : ∃ p, Result n p := by
  obtain ⟨u, v, he, hc⟩ := locate (show n-1 < (word (n+1)).count true by
    have := enough n
    omega)
  have hc' : u.count true + 1 = n := by omega
  refine ⟨u.length + 1, fun _ => toPosition he hc' rfl, by omega, fun _ => ?_⟩
  have hp : u ++ [true] <+: word (n+1) := ⟨v, by simp [he]⟩
  have hc'' : (u ++ [true]).count true = n := by simpa using hc'
  have hb := discrepancy n hp (by omega)
  unfold err at hb
  rw [hc'', List.length_append, List.length_singleton] at hb
  have hn' : (13 : ℝ) ≤ n := by exact_mod_cast hn
  have hR := mul_le_mul_of_nonneg_right rBounds.2 (Nat.cast_nonneg (α := ℝ) n)
  refine ⟨by linarith [hb.1], by linarith [hb.2], by linarith [hb.2]⟩

/- 直接在第二个稳定前缀中核对前十二个位置。 -/
def early : Fin 13 → ℕ := ![0, 3, 10, 14, 17, 18, 21, 24, 25, 28, 30, 35, 36]

set_option maxRecDepth 4000 in
lemma earlyCheck : ∀ i : Fin 13,
    (1 ≤ i.val →
      word 2 = (word 2).take (early i - 1) ++ true :: (word 2).drop (early i) ∧
      ((word 2).take (early i - 1)).count true + 1 = i.val ∧
      ((word 2).take (early i - 1)).length + 1 = early i) ∧
    (i.val = 4 → early i = 17) ∧
    (5 ≤ i.val → 263 * i.val < 100 * early i ∧ early i < 4 * i.val ∧
      100 * early i < 261 * i.val + 1700) := by
  decide

lemma small (i : Fin 13) : Result i.val (early i) := by
  obtain ⟨hpos, h4, h5⟩ := earlyCheck i
  refine ⟨?_, h4, ?_⟩
  · intro hn
    obtain ⟨he, hc, hl⟩ := hpos hn
    exact toPosition (k := 1) he hc hl
  intro hn
  obtain ⟨ha, hb, hc⟩ := h5 hn
  have ha' : 263 * (i.val : ℝ) < 100 * early i := by exact_mod_cast ha
  have hc' : 100 * (early i : ℝ) < 261 * i.val + 1700 := by exact_mod_cast hc
  have hi := Nat.cast_nonneg (α := ℝ) i.val
  refine ⟨?_, by exact_mod_cast hb, ?_⟩
  · linarith only [ha', mul_le_mul_of_nonneg_right rBounds.2 hi]
  · linarith only [hc', mul_le_mul_of_nonneg_right rBounds.1 hi]

lemma allResults (n : ℕ) : ∃ p, Result n p := by
  by_cases h : 13 ≤ n
  · exact large n h
  · exact ⟨_, small ⟨n, by omega⟩⟩

lemma squeeze (a : ℕ → ℕ) (ha : ∀ n, Result n (a n)) :
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 R) := by
  have hzero : Tendsto (fun n : ℕ => (17 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have htop : Tendsto (fun n : ℕ => R + 17 / (n : ℝ)) atTop (𝓝 R) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := R)).add hzero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [eventually_ge_atTop 5] with n hn
    have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact (le_div_iff₀ hp).2 ((ha n).2.2 hn).1.le
  · filter_upwards [eventually_ge_atTop 5] with n hn
    have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    apply (div_le_iff₀ hp).2
    rw [add_mul, div_mul_cancel₀ _ hp.ne']
    exact ((ha n).2.2 hn).2.2.le

end A289106

open A289106

theorem OMA.solution : type_of% @OMA.S_oeis_a289106_c2.main := by
  choose a ha using allResults
  refine ⟨a, fun n => (ha n).1, (ha 4).2.1 rfl, squeeze a ha, ?_⟩
  intro n hn
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hl, hu, _⟩ := (ha n).2.2 hn
  rw [show 1 + (1 + Real.sqrt 5) / 2 = R by unfold R; ring]
  exact ⟨(lt_div_iff₀ hp).2 hl, (div_lt_iff₀ hp).2 hu⟩
