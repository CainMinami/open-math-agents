import OMAStatements.S_oeis_a289114_c2

open List hiding iter
open Filter Topology OMA.S_oeis_a289114_c2

namespace Kimberling

/- 固定的开头 P 之后，按六种字块编码。替换时须把一个 1 从左端移到右端。 -/
inductive Tile where
  | X | Y | Z | U | V | W

open Tile

def code : Tile → List Bool
  | X => [true, false, false, true]
  | Y => [true, false, false, true, false, true]
  | Z => [true, false, true]
  | U => [false, false, false, true, true, false, false, true]
  | V => [false, false, true, true, false, false, true, false, true]
  | W => [false, false, true, false, true, true, false, true]

def sub : Tile → List Tile
  | X => [Y]
  | Y => [Y, Z]
  | Z => [X]
  | U => [X, V]
  | V => [Y, W]
  | W => [X, U]

def P : List Bool :=
  [false, false, true, false, false, false, true, false, false, true,
   false, false, false, true, false, true, true, false, false, true,
   false, false, true, true, false, true, true, false, false, true,
   false, true, true, false, false, true, false, true, false, false,
   true, true, false, false, true, false, true, true, false, true,
   true, false, false, true, false, true, true, false, true, true,
   false, false, true, false, true]
def D := [W, X, Y, Z, X, Y, Z]

def tailWord : ℕ → List Tile
  | 0 => []
  | k+1 => D ++ (tailWord k).flatMap sub

def word (k : ℕ) := P ++ (tailWord k).flatMap code

def Aligned (l : List Tile) : Prop :=
  ∀ t, true :: step (l.flatMap code ++ true :: t) =
    (l.flatMap sub).flatMap code ++ true :: step (true :: t)

lemma joinAligned {a b : List Tile} (ha : Aligned a) (hb : Aligned b)
    (h : ∀ t, ∃ s, b.flatMap code ++ true :: t = true :: s) : Aligned (a ++ b) := by
  intro t
  simp only [flatMap_append, append_assoc]
  rw [← hb t]
  obtain ⟨s, hs⟩ := h t
  rw [hs]
  exact ha s

lemma headSub (l : List Tile) (t : List Bool) :
    ∃ s, (l.flatMap sub).flatMap code ++ true :: t = true :: s := by
  cases l with
  | nil => exact ⟨t, rfl⟩
  | cons a l => cases a <;> exact ⟨_, rfl⟩

lemma alignedSub (l : List Tile) : Aligned (l.flatMap sub) := by
  induction l with
  | nil => intro t; rfl
  | cons a l ih =>
    rw [flatMap_cons]
    exact joinAligned (by intro t; cases a <;> rfl) ih (headSub l)

lemma alignedTail (k : ℕ) : Aligned (tailWord k) := by
  cases k with
  | zero => intro t; rfl
  | succ k =>
    rw [tailWord]
    exact joinAligned (by intro t; rfl) (alignedSub _) (headSub _)

lemma stepP (s : List Bool) : step (P ++ s) = P ++ D.flatMap code ++ true :: step s := by
  rfl

lemma actual (k : ℕ) : ∃ t, iter (k+8) = word (k+1) ++ true :: t := by
  induction k with
  | zero =>
    have h : ∃ s, iter 7 = P ++ s := by
      exact ⟨[false, false, true, false, true, true, false, true, true, true, true, true], by decide⟩
    obtain ⟨s, hs⟩ := h
    refine ⟨step s, ?_⟩
    change step (iter 7) = _
    rw [hs, stepP]
    rfl
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨step (true :: t), ?_⟩
    rw [show k+1+8 = k+8+1 by omega, iter, ht]
    unfold word
    rw [append_assoc, stepP, alignedTail (k+1) t, show tailWord (k+1+1) = D ++ (tailWord (k+1)).flatMap sub from rfl, flatMap_append]
    simp only [append_assoc]

lemma tailMono (k : ℕ) : tailWord k <+: tailWord (k+1) := by
  induction k with
  | zero => exact ⟨D, rfl⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r.flatMap sub, ?_⟩
    conv_rhs =>
      rw [tailWord, ← hr, flatMap_append, ← append_assoc]
    rfl

lemma stable (k : ℕ) : ∀ᶠ j in atTop, word k <+: iter j := by
  filter_upwards [eventually_ge_atTop (k+8)] with j hj
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨s, hs⟩ := actual (k+i)
  rw [show k+8+i = k+i+8 by omega, hs]
  apply prefix_append_of_prefix
  have aux : ∀ n, k ≤ n → tailWord k <+: tailWord n := by
    intro n hn
    induction hn with
    | refl => simp
    | step h ih => exact ih.trans (tailMono _)
  obtain ⟨r, hr⟩ := aux (k+i+1) (by omega)
  refine ⟨r.flatMap code, ?_⟩
  unfold word
  rw [← hr, flatMap_append, append_assoc]

lemma many (k : ℕ) : k ≤ (word k).count true := by
  have grow (l : List Tile) : l.length ≤ (l.flatMap sub).length := by
    induction l with
    | nil => exact le_rfl
    | cons a l ih =>
      rw [flatMap_cons, length_append, length_cons]
      have : 1 ≤ (sub a).length := by cases a <;> decide
      omega
  have size : k ≤ (tailWord k).length := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      rw [tailWord, length_append]
      have := grow (tailWord k)
      have : D.length = 7 := rfl
      omega
  have ones (l : List Tile) : l.length ≤ (l.flatMap code).count true := by
    induction l with
    | nil => exact le_rfl
    | cons a l ih =>
      rw [flatMap_cons, count_append, length_cons]
      have : 1 ≤ (code a).count true := by cases a <;> decide
      omega
  unfold word
  rw [count_append]
  exact size.trans ((ones _).trans (Nat.le_add_left _ _))

lemma locate (l : List Bool) (n : ℕ) (hn : 1 ≤ n) (h : n ≤ l.count true) :
    ∃ u : List Bool, u.count true + 1 = n ∧ (u ++ [true]) <+: l := by
  induction l generalizing n with
  | nil => simp at h; omega
  | cons b l ih =>
    by_cases hb : b = true ∧ n = 1
    · exact ⟨[], by simp [hb.2], by simp [hb.1]⟩
    rw [count_cons] at h
    obtain ⟨u, hu, hp⟩ := ih (n - (if b == true then 1 else 0))
      (by cases b <;> simp_all; omega) (by omega)
    exact ⟨b :: u, by rw [count_cons]; omega, (prefix_cons_inj b).mpr hp⟩

lemma existsPos (n : ℕ) (hn : 1 ≤ n) : Position n (a n) := by
  obtain ⟨u, hu, hp⟩ := locate _ n hn (many n)
  apply Nat.sInf_mem (s := {p | Position n p})
  exact ⟨u.length+1, u, hu, rfl, (stable n).mono fun _ h => hp.trans h⟩

lemma cover (l : List Bool) (h : ∀ᶠ j in atTop, l <+: iter j) :
    ∃ k, l <+: word k := by
  obtain ⟨j, hj, hj'⟩ := (h.and (stable l.length)).exists
  refine ⟨l.length, ?_⟩
  rcases prefix_or_prefix_of_prefix hj hj' with he|he
  · exact he
  · rw [he.eq_of_length_le ((many l.length).trans count_le_length)]

lemma splitPref {α : Type} {l a b : List α} (h : l <+: a ++ b) :
    l <+: a ∨ ∃ r, r <+: b ∧ l = a ++ r := by
  rcases prefix_or_prefix_of_prefix h (prefix_append a b) with hl|⟨r, rfl⟩
  · exact Or.inl hl
  · obtain ⟨s, hs⟩ := h
    rw [append_assoc] at hs
    exact Or.inr ⟨r, ⟨s, List.append_cancel_left hs⟩, rfl⟩

lemma splitMap {α β : Type} (f : α → List β) (l : List α) {p : List β}
    (h : p <+: l.flatMap f) :
    ∃ u r, u <+: l ∧ p = u.flatMap f ++ r ∧
      (r = [] ∨ ∃ a, r <+: f a ∧ r.length < (f a).length) := by
  induction l generalizing p with
  | nil => exact ⟨[], p, by simp, rfl, .inl (by simpa using h)⟩
  | cons a l ih =>
    rw [flatMap_cons] at h
    by_cases hh : p.length < (f a).length
    · have hp : p <+: f a := by
        rcases splitPref h with he|⟨r, _, rfl⟩
        · exact he
        · rw [length_append] at hh; omega
      exact ⟨[], p, by simp, rfl, .inr ⟨a, hp, hh⟩⟩
    obtain ⟨s, hs, he⟩ : ∃ s, s <+: l.flatMap f ∧ p = f a ++ s := by
      rcases splitPref h with he|he
      · exact ⟨[], by simp, by rw [append_nil]; exact he.eq_of_length_le (by omega)⟩
      · exact he
    obtain ⟨u, r, hu, hr, ht⟩ := ih hs
    exact ⟨a :: u, r, (prefix_cons_inj a).mpr hu, by rw [he, hr, flatMap_cons, append_assoc], ht⟩


/- x,y,z 是三个普通字块的长度减去 m 倍的 1 数。下面的区域在
   (x,y,z) ↦ (y,y+z,x) 下不变，斜平面方程排除了指数增长的方向。 -/
structure Slope (m r : ℝ) : Prop where
  lo : 1.8711 ≤ m
  hi : m ≤ 1.8712
  rlo : 0.68232 ≤ r
  rhi : r ≤ 0.68234
  root : r^3 + r = 1

structure Box (r x y z : ℝ) : Prop where
  plane : z + r*x + (1+r^2)*y = 0
  xl : -0.36 ≤ x
  xu : x ≤ 0.39
  yl : -0.36 ≤ y
  yu : y ≤ 0.39
  sl : -0.36 ≤ y+z
  su : y+z ≤ 0.32
  edge : y ≤ 0.32 + 0.14*(x+0.36)

lemma chooseSlope : ∃ m r : ℝ, Slope m r ∧ Box r (4-2*m) (6-3*m) (3-2*m) := by
  obtain ⟨r, ⟨hl, hu⟩, he⟩ := intermediate_value_Icc
    (f := fun x : ℝ => x^3+x) (show (0.68232 : ℝ) ≤ 0.68234 by norm_num)
    (by fun_prop) (show (1 : ℝ) ∈ Set.Icc _ _ from
      ⟨by norm_num, by norm_num⟩)
  change r^3+r = 1 at he
  let m := (3+4*r+6*(1+r^2))/(2+2*r+3*(1+r^2))
  have den : 0 < 2+2*r+3*(1+r^2) := by nlinarith
  have ml : 1.8711 ≤ m := by
    unfold m
    rw [le_div_iff₀ den]
    nlinarith
  have mu : m ≤ 1.8712 := by
    unfold m
    rw [div_le_iff₀ den]
    nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ r) hu]
  refine ⟨m, r, ⟨ml, mu, hl, hu, he⟩, ?_⟩
  constructor
  · unfold m
    field_simp
    ring
  all_goals linarith only [ml, mu]

variable {m r x y z : ℝ}

lemma approxPlane (s : Slope m r) (b : Box r x y z) :
    -0.001 ≤ z + 0.682*x + 1.465*y ∧ z + 0.682*x + 1.465*y ≤ 0.001 := by
  have aux (a t : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 0.001)
      (ht : -0.36 ≤ t) (ht' : t ≤ 0.39) :
      -0.0004 ≤ a*t ∧ a*t ≤ 0.0004 := by constructor <;> nlinarith
  have hl := s.rlo
  have hu := s.rhi
  obtain ⟨h₁,h₂⟩ := aux (r-0.682) x (by linarith) (by linarith) b.xl b.xu
  obtain ⟨h₃,h₄⟩ := aux (r^2-0.465) y (by nlinarith)
    (by nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ r) hu]) b.yl b.yu
  constructor <;> linarith only [h₁,h₂,h₃,h₄,b.plane]

lemma nextBox (s : Slope m r) (b : Box r x y z) : Box r y (y+z) x := by
  obtain ⟨hl,hu⟩ := approxPlane s b
  refine ⟨?_, b.yl, b.yu, b.sl, by linarith [b.su], ?_, ?_, ?_⟩
  · linear_combination (1+r^2)*b.plane - (x+r*y)*s.root
  · linarith [b.xl, b.yu]
  · linarith [b.xu, b.yl]
  · linarith [b.su, b.yl]

def val (m x y z : ℝ) : Tile → ℝ
  | X => x
  | Y => y
  | Z => z
  | U => 2*m-2+x+y
  | V => 2*m-2+2*y+z-x
  | W => 2*m-2+x+2*z

def wt : Tile → ℝ
  | X => 3
  | Y => 4
  | Z => 2
  | _ => 3

def total (f : Tile → ℝ) (l : List Tile) := (l.map f).sum

@[simp] lemma totNil (f : Tile → ℝ) : total f [] = 0 := rfl
@[simp] lemma totCons (f : Tile → ℝ) (a : Tile) (l : List Tile) :
    total f (a::l) = f a + total f l := rfl
@[simp] lemma totApp (f : Tile → ℝ) (a b : List Tile) :
    total f (a++b) = total f a + total f b := by simp [total]

lemma substVal (m x y z : ℝ) (l : List Tile) :
    total (val m x y z) (l.flatMap sub) = total (val m y (y+z) x) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [flatMap_cons, totApp, ih, totCons]
    congr 1
    cases a <;> simp [sub, val] <;> ring

lemma substWeight (l : List Tile) :
    4 * total wt l ≤ 3 * total wt (l.flatMap sub) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [flatMap_cons, totApp, totCons]
    have h : 4 * wt a ≤ 3 * total wt (sub a) := by cases a <;> norm_num [sub,wt]
    linarith

lemma wtPos (l : List Tile) : 0 ≤ total wt l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [totCons]
    exact add_nonneg (by cases a <;> norm_num [wt]) ih


lemma shortBounds (s : Slope m r) (b : Box r x y z) (p : List Tile) (hp : p <+: D) :
    -5.25 ≤ total (val m x y z) p ∧ total (val m x y z) p ≤ 28 := by
  have aux (l : List Tile) :
      -0.75 * l.length ≤ total (val m x y z) l ∧
      total (val m x y z) l ≤ 4 * (l.length : ℝ) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have ha : -0.75 ≤ val m x y z a ∧ val m x y z a ≤ 4 := by
        cases a <;> simp only [val] <;> constructor <;>
          linarith only [s.lo,s.hi,b.xl,b.xu,b.yl,b.yu,b.sl,b.su]
      rw [totCons, length_cons, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith [ha.1,ha.2,ih.1,ih.2]
  have len : (p.length : ℝ) ≤ 7 := by exact_mod_cast (show p.length ≤ 7 from hp.length_le)
  constructor <;> linarith [(aux p).1,(aux p).2]

lemma fragment {q : List Tile} (h : q = [] ∨ ∃ a, q <+: sub a ∧ q.length < (sub a).length) :
    q = [] ∨ q = [X] ∨ q = [Y] := by
  rcases h with h|⟨a,hp,hl⟩
  · exact .inl h
  have le : (sub a).length ≤ 2 := by cases a <;> decide
  have hq := prefix_iff_eq_take.mp hp
  have hlen : q.length ≤ 1 := by omega
  interval_cases n : q.length
  · exact .inl (by simpa [n] using hq)
  · cases a <;> simp [sub] at hq <;> simp [hq]

lemma increment (s : Slope m r) (b : Box r x y z) {q : List Tile}
    (hq : q = [] ∨ q = [X] ∨ q = [Y]) :
    0 ≤ total (val m x y z) D + total (val m x y z) q ∧
    total (val m x y z) D + total (val m x y z) q ≤ 10 := by
  obtain ⟨hl,hu⟩ := approxPlane s b
  rcases hq with rfl|rfl|rfl <;> simp only [D, totCons, totNil, val] <;>
    constructor <;> linarith only [hl,hu,b.xl,b.xu,b.yl,b.yu,b.edge,s.lo,s.hi]

lemma squareStep {a d w v : ℝ} (ha : a^2 ≤ 1000*(w+1)) (hd : 0 ≤ d)
    (hd' : d ≤ 10) (hv : 4*w + 30 ≤ 3*v) : (a+d)^2 ≤ 1000*(v+1) := by
  nlinarith [sq_nonneg (a-3*d), mul_self_le_mul_self hd hd']

/- 每层递归只会留下一个不完整的替换块。新增误差非负而且有界，
   同时权重至少扩张 4/3 倍。 -/
lemma control (s : Slope m r) (b : Box r x y z) (k : ℕ) (p : List Tile)
    (hp : p <+: tailWord k) :
    -5.25 ≤ total (val m x y z) p ∧
    (total (val m x y z) p)^2 ≤ 1000 * (total wt p + 1) := by
  induction k generalizing x y z p with
  | zero =>
    have he : p = [] := by simpa [tailWord] using hp
    norm_num [he]
  | succ k ih =>
    rw [tailWord] at hp
    rcases splitPref hp with h|⟨l,hl,rfl⟩
    · obtain ⟨h₁,h₂⟩ := shortBounds s b p h
      exact ⟨h₁, by nlinarith [wtPos p]⟩
    obtain ⟨u,q,hu,rfl,hq⟩ := splitMap sub _ hl
    obtain ⟨h₁,h₂⟩ := ih (nextBox s b) u hu
    obtain ⟨h₃,h₄⟩ := increment s b (fragment hq)
    simp only [totApp, substVal]
    constructor
    · linarith
    · rw [show ∀ a b c : ℝ, a+(b+c) = b+(a+c) by intros; ring]
      apply squareStep h₂ h₃ h₄
      have hw : total wt D = 21 := by norm_num [D, wt]
      linarith [substWeight u, wtPos q]


lemma evaluate (m : ℝ) (l : List Tile) :
    total (val m (4-2*m) (6-3*m) (3-2*m)) l =
      ((l.flatMap code).length : ℝ) - m * (l.flatMap code).count true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [totCons, ih, flatMap_cons, length_append, count_append, Nat.cast_add, Nat.cast_add]
    cases a <;> norm_num [val, code, count_cons] <;> ring

lemma codeSize (l : List Tile) :
    (l.flatMap code).length ≤ 3 * (l.flatMap code).count true ∧
    total wt l ≤ 2 * ((l.flatMap code).count true : ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [flatMap_cons, length_append, count_append, totCons, Nat.cast_add]
    have h₁ : (code a).length ≤ 3 * (code a).count true := by cases a <;> decide
    have h₂ : wt a ≤ 2 * ((code a).count true : ℝ) := by
      cases a <;> norm_num [code,wt,count_cons]
    exact ⟨by omega, by linarith [ih.2]⟩

lemma lastBits {q : List Bool} (hq : q = [] ∨ ∃ a, q <+: code a ∧ q.length < (code a).length) :
    q.length ≤ 8 ∧ q.count true ≤ 4 := by
  rcases hq with rfl|⟨a,⟨t,ht⟩,hl⟩
  · simp
  have h₁ : (code a).length ≤ 9 := by cases a <;> decide
  have h₂ : (code a).count true ≤ 4 := by cases a <;> decide
  rw [← ht, count_append] at h₂
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma firstBits (l : List Bool) (h : l <+: P) (he : l.getLast? = some true) :
    2 * l.count true ≤ l.length ∧ 2 * l.length ≤ 7 * l.count true := by
  have table : ∀ i : Fin 66, (P.take i.val).getLast? = some true →
      2 * (P.take i.val).count true ≤ (P.take i.val).length ∧
      2 * (P.take i.val).length ≤ 7 * (P.take i.val).count true := by decide
  have hl : l.length ≤ 65 := h.length_le
  have hh := table ⟨l.length, by omega⟩
  change (P.take l.length).getLast? = some true → _ at hh
  simp only [← prefix_iff_eq_take.mp h] at hh
  exact hh he


def Estimate (m p n : ℝ) : Prop :=
  0 < p-m*n ∧ p-m*n < 2*n ∧ (p-m*n)^2 ≤ 5000*n

lemma early (s : Slope m r) {p n : ℝ} (hn : 1 ≤ n)
    (h₁ : 2*n ≤ p) (h₂ : 2*p ≤ 7*n) (h₃ : p ≤ 65) : Estimate m p n := by
  have lo : 0 < p-m*n := by nlinarith [s.hi]
  have hi : p-m*n < 2*n := by nlinarith [s.lo]
  have ht : p-m*n ≤ 65 := by nlinarith [s.lo]
  exact ⟨lo, hi, by nlinarith [mul_self_le_mul_self lo.le ht]⟩

lemma later (s : Slope m r) {p n i j w : ℝ} (hn : 0 ≤ n) (hp : p ≤ 3*n)
    (hj : 0 ≤ j) (hji : j ≤ i) (hi : i ≤ 8) (hj' : j ≤ 4)
    (hw : w ≤ 2*n) (h₁ : -5.25 ≤ p-m*n) (h₂ : (p-m*n)^2 ≤ 1000*(w+1)) :
    Estimate m (65+(p+i)) (30+(n+j)) := by
  have small : 5.25 < 65+i-m*(30+j) := by nlinarith [s.hi]
  have large : 65+i-m*(30+j) ≤ 17 := by nlinarith [s.lo]
  have sq : (65+i-m*(30+j))^2 ≤ 17^2 := by
    exact pow_le_pow_left₀ (by linarith) large 2
  refine ⟨by linarith, ?_, ?_⟩
  · nlinarith [s.lo]
  · linarith only [hw,hn,hj,h₂,sq,sq_nonneg ((65+i-m*(30+j)) - (p-m*n))]

lemma estimatePos (s : Slope m r) (b : Box r (4-2*m) (6-3*m) (3-2*m))
    {n p : ℕ} (hn : 1 ≤ n) (h : Position n p) : Estimate m p n := by
  obtain ⟨u,hu,hp,hs⟩ := h
  obtain ⟨k,hk⟩ := cover _ hs
  have hc : (u ++ [true]).count true = n := by simpa [count_append] using hu
  have hl : (u ++ [true]).length = p := by simpa using hp
  unfold word at hk
  rcases splitPref hk with hP|⟨l,hl',he⟩
  · obtain ⟨h₁,h₂⟩ := firstBits _ hP (by simp)
    have h₃ : (u ++ [true]).length ≤ 65 := hP.length_le
    rw [hl,hc] at h₁ h₂
    rw [hl] at h₃
    exact early s (by exact_mod_cast hn) (by exact_mod_cast h₁)
      (by exact_mod_cast h₂) (by exact_mod_cast h₃)
  obtain ⟨v,q,hv,rfl,hq⟩ := splitMap code _ hl'
  obtain ⟨hi,hj⟩ := lastBits hq
  obtain ⟨ha,hw⟩ := codeSize v
  obtain ⟨h₁,h₂⟩ := control s b k v hv
  rw [evaluate] at h₁ h₂
  rw [← hl, ← hc, he, length_append, length_append, count_append, count_append,
    show P.length = 65 from rfl, show P.count true = 30 from rfl]
  push_cast
  exact later s (by positivity) (by exact_mod_cast ha) (by positivity)
    (by exact_mod_cast (show q.count true ≤ q.length from count_le_length))
    (by exact_mod_cast hi) (by exact_mod_cast hj) hw h₁ h₂

lemma converge (h : ∀ n : ℕ, 1 ≤ n → Estimate m (a n) n) :
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (5000 / ε^2)
  refine ⟨N+1, fun n hn => ?_⟩
  have hn' : 1 ≤ n := by omega
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn'
  have hnN : (N : ℝ) < n := by exact_mod_cast hn
  obtain ⟨lo,_,hs⟩ := h n hn'
  have hb := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp (hN.trans hnN)
  have ht : ((a n : ℝ) - m*n)^2 < (ε*n)^2 := by
    linarith only [hs, mul_lt_mul_of_pos_right hb hn0]
  change dist ((a n : ℝ) / n) m < ε
  rw [Real.dist_eq, div_sub' hn0.ne', mul_comm (n : ℝ) m, abs_of_pos (div_pos lo hn0), div_lt_iff₀ hn0]
  nlinarith [mul_pos hε hn0]

end Kimberling

open Kimberling

theorem OMA.solution : type_of% @OMA.S_oeis_a289114_c2.main := by
  obtain ⟨m,r,s,b⟩ := chooseSlope
  have h (n : ℕ) (hn : 1 ≤ n) := estimatePos s b hn (existsPos n hn)
  refine ⟨m, ⟨by linarith [s.lo], by linarith [s.hi]⟩, converge h, ?_⟩
  intro n hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨lo,hi,_⟩ := h n hn
  refine ⟨existsPos n hn, ?_, ?_⟩
  · have ht : (a n : ℝ) / n < m+2 := (div_lt_iff₀ hn0).mpr (by linarith)
    linarith
  · exact sub_neg.mpr ((lt_div_iff₀ hn0).mpr (by linarith))

