import OMAStatements.S_oeis_a289105_c2

open OMA.S_oeis_a289105_c2 Filter Topology
namespace ZeroBounds

/-!
对任意前缀 P，令 x = φ · #₀(P) - |P|，β = φ - 1。
把尚未配对的末位留在 buf，已输出的前缀记为 Q。状态记录
d = #₀(Q) - |P|，以及 x 的千分位区间。由
|Q| + wt(buf) = |P| + #₀(P) 得到 Q 的误差为 φ · d + wt(buf) - β · x。
partners 给出读完 Q 可能所在的状态。

双层扫描的思路参考了同库 proofs/oeis-a289107.lean。这里跟踪零的个数和
每个前缀的实数误差。下表的正确性只依赖初值和逐边验证。
-/

abbrev State := Fin 16
structure Row where
  buf : Option Bool
  d : ℤ
  lo : ℤ
  hi : ℤ
  zero : Option State
  one : Option State
  partners : List State

def row : State → Row :=
  ![
    ⟨none, 0, -100, 100, some 7, none, [0]⟩,
    ⟨none, 1, 1136, 1336, none, some 13, [2]⟩,
    ⟨none, 2, 754, 954, some 8, none, [9]⟩,
    ⟨none, 3, 1990, 4954, some 9, none, [12]⟩,
    ⟨none, 4, 1518, 6190, some 10, some 15, [9, 12]⟩,
    ⟨none, 2, 1608, 3718, some 11, none, [14]⟩,
    ⟨none, 3, 1136, 4426, some 12, none, [14]⟩,
    ⟨some false, -1, 518, 718, some 1, none, [0]⟩,
    ⟨some false, 1, 1372, 1572, some 3, none, [9]⟩,
    ⟨some false, 2, 2608, 5572, some 4, some 5, [12]⟩,
    ⟨some false, 3, 2136, 5426, none, some 6, [9, 12]⟩,
    ⟨some false, 1, 2226, 4336, some 3, none, [14]⟩,
    ⟨some false, 2, 1754, 5572, some 4, some 5, [14]⟩,
    ⟨some true, 0, 136, 336, some 2, none, [2]⟩,
    ⟨some true, 2, 900, 4190, some 4, none, [5]⟩,
    ⟨some true, 3, 1372, 5190, none, some 14, [9, 12]⟩]

def edge (q : State) (b : Bool) := if b then (row q).one else (row q).zero

def wt : Option Bool → ℤ
  | none => 0
  | some false => 2
  | some true => 1

/-- 以百万分之一为单位，用 0.618 近似 β。由 |d - x| ≤ 8 可知
预留的 12000 个单位足以覆盖舍入误差。 -/
def box (q : State) : ℤ × ℤ :=
  let c := 1618000 * (row q).d + 1000000 * wt (row q).buf
  (c - 618 * (row q).hi - 12000, c - 618 * (row q).lo + 12000)

/-- 逐位检查输出串上的区间包含关系，并检查终点与下一输入状态匹配。 -/
def check (t r : State) (l u : ℤ) : List Bool → Bool
  | [] => decide (r ∈ (row t).partners)
  | b :: w =>
    match edge r b with
    | none => false
    | some s =>
      let j := if b then (-1000000 : ℤ) else 618000
      let k := if b then (-1000000 : ℤ) else 619000
      decide (1000 * (row r).lo ≤ l ∧ u ≤ 1000 * (row r).hi) &&
        check t s (l + j) (u + k) w

def test (q r : State) (b : Bool) : Bool :=
  match edge q b with
  | none => true
  | some t =>
    let o := tick (row q).buf b
    decide (o.1 = (row t).buf ∧ (row t).d = (row q).d + (o.2.count false : ℤ) - 1) &&
      check t r (box q).1 (box q).2 o.2

set_option maxHeartbeats 1200000 in
lemma table : ∀ (q r : State) (b : Bool), r ∈ (row q).partners → test q r b = true := by
  decide


noncomputable section

def β : ℝ := (Real.sqrt 5 - 1) / 2

lemma beta_sq : β * β = 1 - β := by
  unfold β
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

lemma beta_bounds : 618 / 1000 ≤ β ∧ β ≤ 619 / 1000 := by
  have hb : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg _
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  unfold β
  constructor <;> nlinarith

def cost (b : Bool) : ℝ := if b then -1 else β

def score (w : List Bool) : ℝ := (w.count false : ℝ) * (1 + β) - w.length

lemma score_cons (b : Bool) (w : List Bool) : score (b :: w) = cost b + score w := by
  cases b <;> simp [score, cost] <;> ring

def band (q : State) (x : ℝ) : Prop :=
  (row q).lo ≤ 1000 * x ∧ 1000 * x ≤ (row q).hi

def Good (q : State) (x : ℝ) : List Bool → Prop
  | [] => True
  | b :: w => band q x ∧ ∃ t, edge q b = some t ∧ Good t (x + cost b) w

def shift (q : State) (x : ℝ) :=
  (1 + β) * (row q).d + wt (row q).buf - β * x

lemma limits : ∀ q : State, -100 ≤ (row q).lo ∧ (row q).hi ≤ 7000 ∧
    -1 ≤ (row q).d ∧ (row q).d ≤ 4 := by decide

lemma coarse {q : State} {x : ℝ} (h : band q x) : -1 / 10 ≤ x ∧ x ≤ 7 := by
  obtain ⟨l, u, _⟩ := limits q
  have l' : (-100 : ℝ) ≤ (row q).lo := by exact_mod_cast l
  have u' : ((row q).hi : ℝ) ≤ 7000 := by exact_mod_cast u
  constructor <;> linarith [h.1, h.2]

lemma boxed {q : State} {x : ℝ} (h : band q x) :
    (box q).1 ≤ 1000000 * shift q x ∧ 1000000 * shift q x ≤ (box q).2 := by
  obtain ⟨_, _, a, b⟩ := limits q
  have a' : (-1 : ℝ) ≤ (row q).d := by exact_mod_cast a
  have b' : ((row q).d : ℝ) ≤ 4 := by exact_mod_cast b
  obtain ⟨xl, xu⟩ := coarse h
  have dl : -8 ≤ ((row q).d : ℝ) - x := by linarith
  have du : ((row q).d : ℝ) - x ≤ 8 := by linarith
  obtain ⟨bl, bu⟩ := beta_bounds
  have el := mul_le_mul_of_nonneg_left dl (sub_nonneg.mpr bl)
  have eu := mul_le_mul_of_nonneg_left du (sub_nonneg.mpr bl)
  simp only [box, shift]
  push_cast
  constructor <;> linarith only [el, eu, bu, h.1, h.2]

lemma check_sound {t r : State} {l u : ℤ} {x : ℝ} {v w : List Bool}
    (hc : check t r l u v = true)
    (hx : l ≤ 1000000 * x ∧ 1000000 * x ≤ u)
    (hw : ∀ s ∈ (row t).partners, Good s (x + score v) w) :
    Good r x (v ++ w) := by
  induction v generalizing r l u x with
  | nil =>
    have hr : r ∈ (row t).partners := by simpa [check] using hc
    simpa [score] using hw r hr
  | cons b v ih =>
    cases he : edge r b with
    | none => simp [check, he] at hc
    | some s =>
      simp only [check, he, Bool.and_eq_true, decide_eq_true_eq] at hc
      have hl : (1000 : ℝ) * (row r).lo ≤ l := by exact_mod_cast hc.1.1
      have hu : (u : ℝ) ≤ 1000 * (row r).hi := by exact_mod_cast hc.1.2
      refine ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, s, he, ih hc.2 ?_ ?_⟩
      · obtain ⟨bl, bu⟩ := beta_bounds
        cases b <;> simp only [cost, Bool.false_eq_true, ↓reduceIte] <;>
          push_cast <;> constructor <;> linarith [hx.1, hx.2]
      · rw [score_cons, ← add_assoc] at hw
        exact hw

lemma tick_length (p : Option Bool) (b : Bool) :
    ((tick p b).2.length : ℤ) + wt (tick p b).1 =
      wt p + (if b then 1 else 2) := by
  cases p with
  | none => cases b <;> decide
  | some c => cases c <;> cases b <;> decide

lemma shift_step {q t : State} {b : Bool} (x : ℝ)
    (hp : (tick (row q).buf b).1 = (row t).buf)
    (hd : (row t).d = (row q).d + ((tick (row q).buf b).2.count false : ℤ) - 1) :
    shift q x + score (tick (row q).buf b).2 = shift t (x + cost b) := by
  have hl := tick_length (row q).buf b
  rw [hp] at hl
  have hl' := congrArg (Int.cast (R := ℝ)) hl
  unfold shift score
  rw [hd]
  cases b <;> simp only [cost, Bool.false_eq_true, ↓reduceIte] at * <;>
    push_cast at * <;> linarith only [hl', beta_sq]

def emit (p : Option Bool) : List Bool → List Bool
  | [] => []
  | b :: w => (tick p b).2 ++ emit (tick p b).1 w

lemma preserved {q r : State} {x : ℝ} {w : List Bool}
    (hr : r ∈ (row q).partners) (hw : Good q x w) :
    Good r (shift q x) (emit (row q).buf w) := by
  induction w generalizing q r x with
  | nil => trivial
  | cons b w ih =>
    obtain ⟨hx, t, he, ht⟩ := hw
    have hc := table q r b hr
    simp only [test, he, Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [emit, hc.1.1]
    apply check_sound hc.2 (boxed hx)
    intro s hs
    rw [shift_step x hc.1.1 hc.1.2]
    exact ih hs ht

def coreWord : ℕ → List Bool
  | 0 => [false, false]
  | k + 1 => emit none (coreWord k)

lemma good_core (k : ℕ) : Good 0 0 (coreWord k) := by
  induction k with
  | zero =>
    refine ⟨?_, 7, rfl, ?_, 1, rfl, trivial⟩
    · change (-100 : ℤ) ≤ (1000 : ℝ) * 0 ∧ (1000 : ℝ) * 0 ≤ (100 : ℤ)
      norm_num
    · change (518 : ℤ) ≤ (1000 : ℝ) * (0 + β) ∧ (1000 : ℝ) * (0 + β) ≤ (718 : ℤ)
      push_cast
      constructor <;> linarith [beta_bounds.1, beta_bounds.2]
  | succ k ih =>
    have h := preserved (r := 0) (by decide) ih
    have e : shift 0 0 = 0 := by
      change (1 + β) * ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) - β * 0 = 0
      simp
    rw [e] at h
    exact h

/- emit 不输出尚未配对的末位，因此它的结果在追加输入后仍是前缀。 -/
lemma extend_pass (u v : List Bool) (p : Option Bool) :
    ∃ z, pass p (u ++ v) = emit p u ++ z := by
  induction u generalizing p with
  | nil => exact ⟨pass p v, rfl⟩
  | cons b u ih =>
    obtain ⟨z, hz⟩ := ih (tick p b).1
    exact ⟨z, by rw [List.cons_append, OMA.S_oeis_a289105_c2.pass, emit, hz, List.append_assoc]⟩

lemma iter_start (k : ℕ) : ∃ v, iter k = [false, false] ++ v := by
  induction k with
  | zero => exact ⟨[], rfl⟩
  | succ k ih =>
    obtain ⟨v, hv⟩ := ih
    rw [iter, hv]
    exact ⟨true :: false :: pass none v, rfl⟩

lemma stable (k j : ℕ) (h : k ≤ j) : ∃ v, iter j = coreWord k ++ v := by
  induction k generalizing j with
  | zero => exact iter_start j
  | succ k ih =>
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨v, hv⟩ := ih j (by omega)
      rw [iter, hv, coreWord]
      exact extend_pass _ _ _

lemma core_start (k : ℕ) : ∃ v, coreWord (k + 1) = [false, false, true, false] ++ v := by
  induction k with
  | zero => exact ⟨[], rfl⟩
  | succ k ih =>
    obtain ⟨v, hv⟩ := ih
    rw [coreWord, hv]
    exact ⟨emit none (true :: false :: v), rfl⟩

lemma zeros_emit (p : Option Bool) (w : List Bool) :
    w.count false + p.toList.count false ≤ (emit p w).count false + 1 := by
  induction w generalizing p with
  | nil => cases p with
    | none => decide
    | some c => cases c <;> decide
  | cons b w ih =>
    have h := ih (tick p b).1
    rw [emit, List.count_append]
    cases p with
    | none => cases b <;> simp [tick] at h ⊢ <;> omega
    | some c => cases c <;> cases b <;> simp [tick] at h ⊢ <;> omega

lemma enough (k : ℕ) : k < (coreWord (k + 1)).count false := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨v, hv⟩ := core_start k
    rw [coreWord, hv]
    rw [hv] at ih
    have e : emit none ([false, false, true, false] ++ v) =
        [false, false, true, false, false, false, false] ++ emit none v := rfl
    rw [e]
    have h := zeros_emit none v
    simp at h ih ⊢
    omega

lemma split_zero (n : ℕ) (w : List Bool) (h : n < w.count false) :
    ∃ u v, w = u ++ false :: v ∧ u.count false = n := by
  induction w generalizing n with
  | nil => simp at h
  | cons b w ih =>
    cases b with
    | true =>
      obtain ⟨u, v, he, hu⟩ := ih n (by simpa using h)
      exact ⟨true :: u, v, by rw [he]; rfl, by simp [hu]⟩
    | false =>
      cases n with
      | zero => exact ⟨[], w, rfl, rfl⟩
      | succ n =>
        obtain ⟨u, v, he, hu⟩ := ih n (by simpa using h)
        exact ⟨false :: u, v, by rw [he]; rfl, by simp [hu]⟩

lemma locate (u v : List Bool) :
    nthZero (u.count false) (u ++ false :: v) = u.length + 1 := by
  induction u with
  | nil => rfl
  | cons b u ih => cases b <;> simp [nthZero, ih]

lemma of_eventual {n m : ℕ} (h : ∀ᶠ k in atTop, nthZero (n - 1) (iter k) = m) :
    a n = m := by
  have hm : ({j : ℕ | ∀ᶠ k in atTop, nthZero (n - 1) (iter k) = j} : Set ℕ).Nonempty :=
    ⟨m, h⟩
  have ha : ∀ᶠ k in atTop, nthZero (n - 1) (iter k) = a n := Nat.sInf_mem hm
  obtain ⟨_, he, hf⟩ := (ha.and h).exists
  exact he.symm.trans hf

lemma position (n : ℕ) :
    a (n + 1) = nthZero n (coreWord (n + 1)) := by
  obtain ⟨u, v, huv, hu⟩ := split_zero n _ (enough n)
  apply of_eventual
  filter_upwards [eventually_ge_atTop (n + 1)] with j hj
  obtain ⟨z, hz⟩ := stable _ _ hj
  rw [hz, huv, List.append_assoc, List.cons_append, Nat.add_sub_cancel]
  rw [← hu, locate, locate]

lemma strict (n : ℕ) : n + 3 < a (n + 3) := by
  rw [position (n + 2)]
  obtain ⟨v, hv⟩ := core_start (n + 2)
  have h := enough (n + 2)
  rw [hv] at h ⊢
  have hn : n < (false :: v).count false := by simp at h ⊢; omega
  obtain ⟨u, z, he, hu⟩ := split_zero n _ hn
  change n + 3 < nthZero n (false :: v) + 1 + 1 + 1
  rw [he, ← hu, locate]
  have hc : u.count false ≤ u.length := List.count_le_length
  omega

lemma before {q : State} {x : ℝ} {u v : List Bool}
    (h : Good q x (u ++ false :: v)) :
    -1 / 10 ≤ x + score u ∧ x + score u ≤ 7 := by
  induction u generalizing q x with
  | nil =>
    change Good q x (false :: v) at h
    rw [Good] at h
    simpa [score] using coarse h.1
  | cons b u ih =>
    rw [List.cons_append, Good] at h
    obtain ⟨_, s, _, hs⟩ := h
    rw [score_cons, ← add_assoc]
    exact ih hs

lemma error_bound (n : ℕ) :
    0 < (↑(n + 1 : ℕ) : ℝ) * ((1 + Real.sqrt 5) / 2) - a (n + 1) ∧
    (↑(n + 1 : ℕ) : ℝ) * ((1 + Real.sqrt 5) / 2) - a (n + 1) ≤ 8 := by
  rw [position]
  obtain ⟨u, v, huv, hu⟩ := split_zero n _ (enough n)
  have hg := good_core (n + 1)
  rw [huv] at hg ⊢
  have hb := before hg
  rw [← hu, locate]
  have hφ : (1 + Real.sqrt 5) / 2 = 1 + β := by unfold β; ring
  rw [hφ]
  unfold score at hb
  push_cast
  constructor <;> linarith [hb.1, hb.2, beta_bounds.1, beta_bounds.2]

end
end ZeroBounds

open ZeroBounds

theorem OMA.solution : type_of% @OMA.S_oeis_a289105_c2.main := by
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  have bounds (n : ℕ) (hn : 1 ≤ n) :
      φ - 8 / n ≤ (a n : ℝ) / n ∧ (a n : ℝ) / n < φ := by
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨hl, hu⟩ := error_bound k
    constructor
    · apply (le_div_iff₀ hpos).2
      rw [sub_mul, div_mul_cancel₀ _ hpos.ne']
      dsimp [φ]
      linarith
    · apply (div_lt_iff₀ hpos).2
      dsimp [φ]
      linarith
  refine ⟨?_, ?_, ?_, fun n hn => (bounds n hn).2, ?_⟩
  · have hlim : Tendsto (fun n : ℕ => φ - 8 / (n : ℝ)) atTop (𝓝 φ) := by
      simpa using (tendsto_const_nhds (x := φ) (f := (atTop : Filter ℕ))).sub
        (tendsto_const_div_atTop_nhds_zero_nat (8 : ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
      ((eventually_ge_atTop 1).mono fun n hn => (bounds n hn).1)
      ((eventually_ge_atTop 1).mono fun n hn => (bounds n hn).2.le)
  · exact position 0
  · exact position 1
  · intro n hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [lt_div_iff₀ hpos, one_mul]
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 3 := ⟨n - 3, by omega⟩
    exact_mod_cast strict k
