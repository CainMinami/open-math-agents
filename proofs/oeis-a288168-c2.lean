import OMAStatements.S_oeis_a288168_c2

open OMA.S_oeis_a288168_c2
open Filter

namespace ZeroPositions

inductive Tile where
  | A | B | C

open Tile

-- 每块在一个 1 后的第二个零处切开。这样 00 不会跨越切口。
def block : Tile → List ℕ
  | A => [0,1,0,0]
  | B => [0,0,0,0,1,0,0]
  | C => [0,0,0,0,0,1,0,0]

def sub : Tile → List Tile
  | A => [C]
  | B => [A,A,B]
  | C => [A,A,C]

def word : ℕ → List Tile
  | 0 => []
  | k + 1 => B :: (word k).flatMap sub

def seed : List ℕ := [0,0,1,0,0]

def core (k : ℕ) := seed ++ (word k).flatMap block

-- 替换后切口向右平移一个零。
lemma shift (w : List Tile) (t r : List ℕ) (h : step t = 0 :: r) :
    step (w.flatMap block ++ t) = 0 :: ((w.flatMap sub).flatMap block ++ r) := by
  induction w with
  | nil => exact h
  | cons x w ih =>
    rw [List.flatMap_cons, List.append_assoc, List.flatMap_cons, List.flatMap_append,
      List.append_assoc]
    cases x <;> simp only [block, sub, List.flatMap_cons, List.flatMap_nil,
      List.cons_append, List.nil_append, step, ih]

lemma next_core (k : ℕ) (t r : List ℕ) (h : step t = 0 :: r) :
    step (core k ++ t) = core (k+1) ++ r := by
  unfold core
  rw [List.append_assoc, word, List.flatMap_cons]
  simp only [seed, block, List.cons_append, List.nil_append, step, shift _ _ _ h]

lemma aligned (k : ℕ) :
    ∃ t : List ℕ, iter (k+2) = core k ++ 0 :: 0 :: t ∨
      iter (k+2) = core k ++ 0 :: 1 :: t := by
  induction k with
  | zero => exact ⟨[0], Or.inl rfl⟩
  | succ k ih =>
    obtain ⟨t, ht | ht⟩ := ih
    · refine ⟨0 :: step t, Or.inr ?_⟩
      rw [iter, ht]
      exact next_core k _ _ (by rfl)
    · refine ⟨0 :: step t, Or.inl ?_⟩
      rw [iter, ht]
      exact next_core k _ _ (by rfl)

lemma word_grows (k : ℕ) : word k <+: word (k+1) := by
  induction k with
  | zero => exact ⟨[B], rfl⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih.flatMap sub
    exact ⟨r, congrArg (List.cons B) hr⟩

lemma stable {n k : ℕ} (h : n + 2 ≤ k) : core n <+: iter k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  rw [show n + 2 + j = n + j + 2 by omega]
  have hw : word n <+: word (n+j) := by
    induction j with
    | zero => exact ⟨[], List.append_nil _⟩
    | succ j ih => exact ih.trans (word_grows _)
  obtain ⟨r,hr⟩ := hw.flatMap block
  have hc : core n <+: core (n+j) := ⟨r, by unfold core; rw [List.append_assoc, hr]⟩
  apply hc.trans
  obtain ⟨t, ht | ht⟩ := aligned (n+j)
  · exact ⟨0 :: 0 :: t, ht.symm⟩
  · exact ⟨0 :: 1 :: t, ht.symm⟩

lemma size_block (w : List Tile) :
    w.length ≤ (w.flatMap block).count 0 ∧
    (w.flatMap block).length = (w.flatMap block).count 0 + w.length := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [List.flatMap_cons, List.count_append, List.length_append, List.length_cons]
    have h : 1 ≤ (block x).count 0 ∧ (block x).length = (block x).count 0 + 1 := by
      cases x <;> decide
    omega

lemma size_word (k : ℕ) : k ≤ (word k).length := by
  have aux (w : List Tile) : w.length ≤ (w.flatMap sub).length := by
    induction w with
    | nil => simp
    | cons x w ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have h : 1 ≤ (sub x).length := by cases x <;> decide
      omega
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [word, List.length_cons]
    exact Nat.succ_le_succ (ih.trans (aux _))

lemma split_zero (w : List ℕ) (m : ℕ) (h : m < w.count 0) :
    ∃ u v : List ℕ, w = u ++ 0 :: v ∧ u.count 0 = m := by
  induction w generalizing m with
  | nil => simp at h
  | cons x w ih =>
    by_cases hx : x = 0
    · subst x
      cases m with
      | zero => exact ⟨[], w, rfl, rfl⟩
      | succ m =>
        simp at h
        obtain ⟨u,v,hu,hm⟩ := ih m h
        exact ⟨0 :: u, v, by rw [hu]; rfl, by simp [hm]⟩
    · simp [hx] at h
      obtain ⟨u,v,hu,hm⟩ := ih m h
      exact ⟨x :: u, v, by rw [hu]; rfl, by simp [hx, hm]⟩

lemma get_positions : ∃ a, Positions a ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ u : List ℕ, u <+: core n ∧ u.count 0 + 1 = n ∧ u.length + 1 = a n := by
  have aux (n : ℕ) : ∃ u v : List ℕ, core n = u ++ 0 :: v ∧ u.count 0 = n-1 := by
    apply split_zero
    have := (size_word n).trans (size_block (word n)).1
    rw [core, List.count_append]
    have hs : seed.count 0 = 4 := by decide
    omega
  choose u v huv hc using aux
  refine ⟨fun n => (u n).length + 1, ?_, ?_⟩
  · intro n hn k hk
    obtain ⟨t,ht⟩ := stable hk
    refine ⟨u n, v n ++ t, ?_, by rw [hc]; omega, rfl⟩
    rw [← ht, huv, List.append_assoc, List.cons_append]
  · intro n hn
    exact ⟨u n, ⟨0 :: v n, (huv n).symm⟩, by rw [hc]; omega, rfl⟩

lemma cut {α : Type} {p u w : List α} (h : u <+: p ++ w) :
    u <+: p ∨ ∃ v, v <+: w ∧ u = p ++ v := by
  rcases List.prefix_or_prefix_of_prefix h (show p <+: p ++ w from ⟨w, rfl⟩) with hp | hp
  · exact Or.inl hp
  · obtain ⟨v,rfl⟩ := hp
    obtain ⟨t,ht⟩ := h
    rw [List.append_assoc] at ht
    exact Or.inr ⟨v, ⟨t, List.append_cancel_left ht⟩, rfl⟩

lemma cut_map {α β : Type} (f : α → List β) {u : List β} {w : List α}
    (h : u <+: w.flatMap f) :
    ∃ v t, v <+: w ∧ u = v.flatMap f ++ t ∧ (t = [] ∨ ∃ x, t <+: f x) := by
  induction w generalizing u with
  | nil =>
    exact ⟨[], u, ⟨[], rfl⟩, rfl, Or.inl (by simpa using h)⟩
  | cons x w ih =>
    rw [List.flatMap_cons] at h
    rcases cut h with hu | ⟨z,hz,rfl⟩
    · exact ⟨[], u, ⟨x :: w, rfl⟩, rfl, Or.inr ⟨x,hu⟩⟩
    · obtain ⟨v,t,⟨s,hs⟩,rfl,ht⟩ := ih hz
      exact ⟨x :: v, t, ⟨s, congrArg (List.cons x) hs⟩,
        by rw [List.flatMap_cons, List.append_assoc], ht⟩

-- E 为完整字块中零的个数减去 1 的个数的五倍。
noncomputable def weight : Tile → ℝ
  | A => -2
  | B => 1
  | C => 2

noncomputable def E (w : List Tile) : ℝ := (w.map weight).sum

lemma E_append (v w : List Tile) : E (v ++ w) = E v + E w := by
  simp [E]

lemma E_count (v : List Tile) :
    E v = ((v.flatMap block).count 0 : ℝ) - 5 * (v.length : ℝ) := by
  induction v with
  | nil => simp [E]
  | cons x v ih =>
    have hx : weight x = ((block x).count 0 : ℝ) - 5 := by
      cases x <;> norm_num [weight, block]
    change weight x + E v = _
    rw [List.flatMap_cons, List.count_append, List.length_cons, hx, ih]
    push_cast
    ring

lemma coarse (v : List Tile) : |E v| ≤ 2 * (v.length : ℝ) := by
  induction v with
  | nil => simp [E]
  | cons x v ih =>
    have hx : |weight x| ≤ 2 := by cases x <;> norm_num [weight]
    change |weight x + E v| ≤ _
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [abs_add_le (weight x) (E v)]

def twice (x : Tile) := (sub x).flatMap sub

lemma double_word (k : ℕ) :
    word (k+2) = [B,A,A,B] ++ (word k).flatMap twice := by
  rw [word, word, List.flatMap_cons, List.flatMap_assoc]
  rfl

lemma double_E (v : List Tile) : E (v.flatMap twice) = E v := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    have hx : E (twice x) = weight x := by
      cases x <;> norm_num [E, twice, sub, weight]
    rw [List.flatMap_cons, E_append, hx, ih]
    rfl

lemma double_size (v : List Tile) : 2 * v.length ≤ (v.flatMap twice).length := by
  induction v with
  | nil => simp
  | cons x v ih =>
    have hx : 2 ≤ (twice x).length := by cases x <;> decide
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    omega

lemma shrink {k : ℕ} {u : List Tile} (hu : u <+: word (k+2)) :
    ∃ v, v <+: word k ∧ 2 * (v.length : ℝ) ≤ u.length ∧ |E u| ≤ |E v| + 20 := by
  rw [double_word] at hu
  rcases cut hu with h | ⟨z,hz,rfl⟩
  · have hl : (u.length : ℝ) ≤ 4 := by exact_mod_cast h.length_le
    refine ⟨[], ⟨word k,rfl⟩, by simp, ?_⟩
    linarith [coarse u, abs_nonneg (E [])]
  obtain ⟨v,t,hv,rfl,ht⟩ := cut_map twice hz
  have ht' : t.length ≤ 5 := by
    rcases ht with rfl | ⟨x,hx⟩
    · decide
    · exact hx.length_le.trans (by cases x <;> decide)
  refine ⟨v,hv,?_,?_⟩
  · have hl := double_size v
    rw [List.length_append, List.length_append]
    exact_mod_cast (show 2 * v.length ≤ [B,A,A,B].length +
      ((v.flatMap twice).length + t.length) by omega)
  · rw [E_append, E_append, double_E]
    have h1 : |E [B,A,A,B]| ≤ 8 := by convert coarse [B,A,A,B] using 1; norm_num
    have h2 : (t.length : ℝ) ≤ 5 := by exact_mod_cast ht'
    linarith [abs_add_le (E [B,A,A,B]) (E v + E t), abs_add_le (E v) (E t), coarse t]

-- 向前追溯两轮，前缀长度至少减半，误差至多增加一个常数。
lemma small_error (δ : ℝ) (hd : 0 < δ) :
    ∃ K : ℝ, 20 ≤ K ∧ ∀ (k : ℕ) (u : List Tile), u <+: word k →
      |E u| ≤ δ * (u.length : ℝ) + K := by
  let K := 2 * (20 / δ) + 20
  have hK : 20 ≤ K := by
    unfold K
    linarith [show 0 ≤ 20 / δ by positivity]
  refine ⟨K,hK,?_⟩
  intro k
  induction k using Nat.twoStepInduction with
  | zero =>
    intro u hu
    have h : u = [] := by simpa [word] using hu
    subst u
    simp only [E, List.map_nil, List.sum_nil, abs_zero, List.length_nil,
      Nat.cast_zero, mul_zero, zero_add]
    linarith
  | one =>
    intro u hu
    have h : u.length ≤ 1 := hu.length_le
    have hr : (u.length : ℝ) ≤ 1 := by exact_mod_cast h
    linarith [coarse u, show 0 ≤ δ * (u.length : ℝ) by positivity]
  | more k ih _ =>
    intro u hu
    obtain ⟨v,hv,hl,he⟩ := shrink hu
    by_cases h : 20 ≤ δ * (v.length : ℝ)
    · linarith [ih v hv, mul_le_mul_of_nonneg_left hl hd.le]
    · have h' : (v.length : ℝ) < 20 / δ := by
        rw [lt_div_iff₀ hd, mul_comm]
        exact lt_of_not_ge h
      unfold K
      linarith [coarse v, show 0 ≤ δ * (u.length : ℝ) by positivity]

lemma fragment {t w : List ℕ} (h : t <+: w) (h1 : w.length = w.count 0 + 1)
    (h2 : w.length ≤ 8) : t.length ≤ t.count 0 + 1 ∧ t.length ≤ 8 := by
  obtain ⟨s,rfl⟩ := h
  rw [List.length_append, List.count_append] at h1
  rw [List.length_append] at h2
  have hs : s.count 0 ≤ s.length := List.count_le_length
  omega

lemma core_estimate {δ K : ℝ} (hd : 0 < δ) (hK : 20 ≤ K)
    (he : ∀ (k : ℕ) (v : List Tile), v <+: word k → |E v| ≤ δ * (v.length : ℝ) + K)
    {k : ℕ} {u : List ℕ} (hu : u <+: core k) :
    u.length + 1 ≤ 2 * (u.count 0 + 1) ∧
    |6 * ((u.count 0 : ℝ) + 1) - 5 * ((u.length : ℝ) + 1)| ≤
      δ * ((u.count 0 : ℝ) + 1) + K + 50 := by
  unfold core at hu
  rcases cut hu with h | ⟨z,hz,rfl⟩
  · obtain ⟨h1,h2⟩ := fragment h (by decide) (by decide)
    have h3 : u.count 0 ≤ u.length := List.count_le_length
    have h4 : (u.count 0 : ℝ) ≤ u.length := by exact_mod_cast h3
    have h5 : (u.length : ℝ) ≤ 8 := by exact_mod_cast h2
    have h6 : 0 ≤ δ * ((u.count 0 : ℝ) + 1) := by positivity
    refine ⟨by omega, ?_⟩
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (u.count 0)]
  obtain ⟨v,t,hv,rfl,ht⟩ := cut_map block hz
  have ht' : t.length ≤ t.count 0 + 1 ∧ t.length ≤ 8 := by
    rcases ht with rfl | ⟨x,hx⟩
    · decide
    · exact fragment hx (by cases x <;> decide) (by cases x <;> decide)
  obtain ⟨hv1,hv2⟩ := size_block v
  have ht1 : t.count 0 ≤ t.length := List.count_le_length
  have hs1 : seed.count 0 = 4 := by decide
  have hs2 : seed.length = 5 := rfl
  simp only [List.length_append, List.count_append, hs1, hs2, hv2]
  refine ⟨by omega, ?_⟩
  have hdv : δ * (v.length : ℝ) ≤
      δ * (4 + (((v.flatMap block).count 0 : ℝ) + t.count 0) + 1) := by
    apply mul_le_mul_of_nonneg_left _ hd.le
    exact_mod_cast (show v.length ≤ 4 + ((v.flatMap block).count 0 + t.count 0) + 1 by omega)
  have ht2 : (t.count 0 : ℝ) ≤ t.length := by exact_mod_cast ht1
  have ht3 : (t.length : ℝ) ≤ 8 := by exact_mod_cast ht'.2
  have hh := he k v hv
  rw [E_count, abs_le] at hh
  push_cast
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (t.count 0)]

lemma estimates (a : ℕ → ℕ)
    (ha : ∀ n : ℕ, 1 ≤ n →
      ∃ u : List ℕ, u <+: core n ∧ u.count 0 + 1 = n ∧ u.length + 1 = a n)
    (δ : ℝ) (hd : 0 < δ) :
    ∃ D : ℝ, ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ≤ a n ∧ (a n : ℝ) ≤ 2 * n ∧
      |6 * (n : ℝ) - 5 * (a n : ℝ)| ≤ δ * n + D := by
  obtain ⟨K,hK,he⟩ := small_error δ hd
  refine ⟨K+50, ?_⟩
  intro n hn
  obtain ⟨u,hu,hc,hl⟩ := ha n hn
  obtain ⟨h1,h2⟩ := core_estimate hd hK he hu
  have h3 : u.count 0 ≤ u.length := List.count_le_length
  refine ⟨by exact_mod_cast (show n ≤ a n by omega),
    by exact_mod_cast (show a n ≤ 2 * n by omega), ?_⟩
  rw [← hl, ← hc]
  push_cast
  linarith

end ZeroPositions

open ZeroPositions

theorem OMA.solution : type_of% @OMA.S_oeis_a288168_c2.main := by
  obtain ⟨a,pa,ha⟩ := get_positions
  refine ⟨a,pa,?_,?_⟩
  · obtain ⟨_,he⟩ := estimates a ha 1 (by norm_num)
    intro n hn
    obtain ⟨hl,hu,_⟩ := he n hn
    have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hr : 1 ≤ (a n : ℝ) / n := (le_div_iff₀ hp).mpr (by linarith)
    have hs : (a n : ℝ) / n ≤ 2 := (div_le_iff₀ hp).mpr hu
    constructor <;> linarith
  · apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨D,he⟩ := estimates a ha ε hε
    obtain ⟨N,hN⟩ := exists_nat_gt (D / ε)
    refine ⟨N+1, ?_⟩
    intro n hn
    have hpos : 1 ≤ n := by omega
    have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hD : D < n * ε := by
      apply (div_lt_iff₀ hε).mp
      exact hN.trans_le (by exact_mod_cast (show N ≤ n by omega))
    have hb := (he n hpos).2.2
    rw [abs_le] at hb
    rw [Real.dist_eq, abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hp]
      linarith [mul_pos hε hp]
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hp]
      linarith [mul_pos hε hp]
