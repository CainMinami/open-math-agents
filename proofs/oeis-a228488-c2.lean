import OMAStatements.S_oeis_a228488_c2

open OMA.S_oeis_a228488_c2 Filter Topology

namespace TraceProof

noncomputable section

private lemma near_bounds {x : ℝ} (h : Irrational x) :
    (nearest x : ℝ) - 1 / 2 < x ∧ x < (nearest x : ℝ) + 1 / 2 := by
  have h₁ := Int.ceil_lt_add_one (x - 1 / 2)
  have h₂ := Int.le_ceil (x - 1 / 2)
  change (nearest x : ℝ) < _ at h₁
  change _ ≤ (nearest x : ℝ) at h₂
  constructor
  · linarith
  · apply lt_of_le_of_ne (by linarith)
    intro e
    apply h.ne_rational (2 * nearest x + 1) 2
    push_cast
    linarith

private lemma step_irr {x : ℝ} (h : Irrational x) : Irrational (step x) := by
  apply Irrational.inv
  rintro ⟨q, hq⟩
  rcases le_total (nearest x : ℝ) x with he | he
  · rw [abs_of_nonneg (sub_nonneg.mpr he)] at hq
    apply h.ne_rat (q + nearest x)
    push_cast
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr he)] at hq
    apply h.ne_rat (nearest x - q)
    push_cast
    linarith

private lemma step_big {x : ℝ} (h : Irrational x) : 2 < step x := by
  obtain ⟨hl, hu⟩ := near_bounds h
  have hp := abs_pos.mpr (sub_ne_zero.mpr (h.ne_int (nearest x)))
  apply (lt_inv_comm₀ (by norm_num : (0 : ℝ) < 2) hp).mpr
  rw [abs_lt]
  constructor <;> linarith

private lemma stable {x : ℝ} {f : ℕ → ℝ} (h : Irrational x)
    (hf : Tendsto f atTop (𝓝 x)) :
    Tendsto (fun k => step (f k)) atTop (𝓝 (step x)) ∧
      ∀ᶠ k in atTop, digit (f k) = digit x := by
  obtain ⟨hl, hu⟩ := near_bounds h
  obtain ⟨lo, hi⟩ := tendsto_order.mp hf
  have ha : ∀ᶠ k in atTop, nearest (f k) = nearest x := by
    filter_upwards [lo _ hl, hi _ hu] with k hk h'k
    apply Int.ceil_eq_iff.mpr
    constructor <;> linarith
  constructor
  · have ht := ((hf.sub (tendsto_const_nhds (x := (nearest x : ℝ)))).abs).inv₀
      (abs_ne_zero.mpr (sub_ne_zero.mpr (h.ne_int _)))
    refine ht.congr' ?_
    filter_upwards [ha] with k hk
    simp only [step, hk]
  · rcases (h.ne_int (nearest x)).lt_or_gt with e | e
    · filter_upwards [ha, hi _ e] with k hk hk'
      simp [digit, hk, hk'.ne, e.ne, hk', e]
    · filter_upwards [ha, lo _ e] with k hk hk'
      simp [digit, hk, hk'.ne', e.ne', not_lt.mpr hk'.le, not_lt.mpr e.le]

private lemma limit_digit {x : ℝ} {f : ℕ → ℝ} (h : Irrational x)
    (hf : Tendsto f atTop (𝓝 x)) (i : ℕ) :
    ∀ᶠ k in atTop, traceWord (f k) i = traceWord x i := by
  have ht : Irrational (step^[i] x) ∧
      Tendsto (fun k => step^[i] (f k)) atTop (𝓝 (step^[i] x)) := by
    induction i with
    | zero => exact ⟨h, hf⟩
    | succ i ih =>
      simp only [Function.iterate_succ_apply']
      exact ⟨step_irr ih.1, (stable ih.1 ih.2).1⟩
  exact (stable ht.1 ht.2).2

/- 共轭值的约化区间为 (-g, 1-g)，宽度恰为 1。 -/
private def g : ℝ := (Real.sqrt 5 - 1) / 2

private lemma golden : 1 / 2 < g ∧ g < 2 / 3 ∧ g ^ 2 + g = 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hp := Real.sqrt_nonneg 5
  unfold g
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

private def turn (x : ℝ) : ℤ := if x < (nearest x : ℝ) then 1 else -1

private def dual (x y : ℝ) : ℝ := (turn x : ℝ) / ((nearest x : ℝ) - y)

private def reduced (x y : ℝ) : Prop := 2 < x ∧ -g < y ∧ y < 1 - g

private def domain (x y : ℝ) : Prop := (1 ≤ x ∧ y ≤ -1) ∨ reduced x y

private lemma gap {x y : ℝ} (h : Irrational x) (d : domain x y) :
    1 + g < (nearest x : ℝ) - y ∧
      (x < (nearest x : ℝ) → 2 + g < (nearest x : ℝ) - y) := by
  obtain ⟨hg, hg', -⟩ := golden
  obtain ⟨-, hu⟩ := near_bounds h
  rcases d with ⟨hx, hy⟩ | ⟨hx, -, hy⟩
  · have ha : 0 < nearest x := by exact_mod_cast (show (0 : ℝ) < nearest x by linarith)
    have ha' : (1 : ℝ) ≤ nearest x := by exact_mod_cast (show 1 ≤ nearest x by omega)
    refine ⟨by linarith, fun e => ?_⟩
    have hb : 1 < nearest x := by exact_mod_cast (show (1 : ℝ) < nearest x by linarith)
    have hb' : (2 : ℝ) ≤ nearest x := by exact_mod_cast (show 2 ≤ nearest x by omega)
    linarith
  · have ha : 1 < nearest x := by exact_mod_cast (show (1 : ℝ) < nearest x by linarith)
    have ha' : (2 : ℝ) ≤ nearest x := by exact_mod_cast (show 2 ≤ nearest x by omega)
    refine ⟨by linarith, fun e => ?_⟩
    have hb : 2 < nearest x := by exact_mod_cast (show (2 : ℝ) < nearest x by linarith)
    have hb' : (3 : ℝ) ≤ nearest x := by exact_mod_cast (show 3 ≤ nearest x by omega)
    linarith

private lemma reduce {x y : ℝ} (h : Irrational x) (d : domain x y) :
    reduced (step x) (dual x y) := by
  obtain ⟨hg, hg', he⟩ := golden
  obtain ⟨hd, hd'⟩ := gap h d
  have hp : 0 < (nearest x : ℝ) - y := by linarith
  refine ⟨step_big h, ?_⟩
  unfold dual turn
  split_ifs with e
  · push_cast
    constructor
    · exact lt_trans (by linarith) (div_pos one_pos hp)
    · apply (div_lt_iff₀ hp).mpr
      nlinarith [mul_lt_mul_of_pos_left (hd' e) (show 0 < 1 - g by linarith)]
  · push_cast
    constructor
    · apply (lt_div_iff₀ hp).mpr
      nlinarith [mul_lt_mul_of_pos_left hd (show 0 < g by linarith)]
    · exact lt_trans (div_neg_of_neg_of_pos (by norm_num) hp) (by linarith)

private lemma step_mul {x : ℝ} (h : Irrational x) :
    step x * ((nearest x : ℝ) - x) = turn x := by
  unfold step turn
  split_ifs with e
  · rw [abs_of_neg (sub_neg.mpr e), neg_sub, inv_mul_cancel₀ (sub_ne_zero.mpr e.ne')]
    norm_num
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt e)), ← neg_sub x,
      mul_neg, inv_mul_cancel₀ (sub_ne_zero.mpr (h.ne_int _))]
    norm_num

private lemma dual_mul {x y : ℝ} (h : Irrational x) (d : domain x y) :
    dual x y * ((nearest x : ℝ) - y) = turn x := by
  have hp : 0 < (nearest x : ℝ) - y := by linarith [(gap h d).1, golden.1]
  exact div_mul_cancel₀ _ hp.ne'

/- A、B、C 分别为二次多项式的首项系数、中间系数的相反数和常数项。
   换元后保持 A(x-y) = 2r，故可在约化区间内控制系数。 -/
private def lattice (r x y : ℝ) : Prop :=
  ∃ A B C : ℤ, (A : ℝ) * (x - y) = 2 * r ∧
    (A : ℝ) * (x + y) = B ∧ (A : ℝ) * x * y = C

private lemma transform {r x y X Y : ℝ} (a s : ℤ)
    (hs : (s : ℝ) ^ 2 = 1) (hx : X * ((a : ℝ) - x) = s)
    (hy : Y * ((a : ℝ) - y) = s) (hl : lattice r x y) :
    lattice r X Y := by
  obtain ⟨A, B, C, hr, hb, hc⟩ := hl
  refine ⟨s * (A * a ^ 2 - B * a + C), 2 * a * A - B, s * A, ?_⟩
  push_cast
  rw [← hb, ← hc, ← hr]
  have he : (s : ℝ) * (A * (a : ℝ) ^ 2 - A * (x + y) * a + A * x * y) =
      s * (A : ℝ) * (a - x) * (a - y) := by ring
  rw [he]
  have hX : (s : ℝ) * A * (a - x) * (a - y) * X = A * (a - y) := by
    calc
      _ = (s : ℝ) * (X * (a - x)) * A * (a - y) := by ring
      _ = _ := by rw [hx, ← sq, hs, one_mul]
  have hY : (s : ℝ) * A * (a - x) * (a - y) * Y = A * (a - x) := by
    calc
      _ = (s : ℝ) * (Y * (a - y)) * A * (a - x) := by ring
      _ = _ := by rw [hy, ← sq, hs, one_mul]
  rw [mul_sub _ X Y, mul_add _ X Y, hX, hY]
  refine ⟨by ring, by ring, ?_⟩
  rw [mul_assoc, mul_comm ((a : ℝ) - y), hy, mul_comm]

private lemma keep {r x y : ℝ} (h : Irrational x) (d : domain x y) (hl : lattice r x y) :
    lattice r (step x) (dual x y) := by
  apply transform (nearest x) (turn x) _ (step_mul h) (dual_mul h d) hl
  unfold turn
  split <;> norm_num

private lemma bounded {r x y : ℝ} (hr : 0 < r) (hd : reduced x y) (hl : lattice r x y) :
    ∃ A B : ℤ, A ∈ Set.Icc 0 ⌈4 * r⌉ ∧ B ∈ Set.Icc 0 ⌈4 * r⌉ ∧
      (x, y) = (((B : ℝ) + 2 * r) / (2 * A), ((B : ℝ) - 2 * r) / (2 * A)) := by
  obtain ⟨A, B, C, ha, hb, -⟩ := hl
  obtain ⟨hx, hy, hy'⟩ := hd
  obtain ⟨hg, hg', -⟩ := golden
  have hxy : 1 < x - y := by linarith
  have hap : 0 < (A : ℝ) := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ x - y by linarith)
    linarith
  have hau : (A : ℝ) < 2 * r := by
    linarith [mul_lt_mul_of_pos_left hxy hap]
  have hbp : 0 < (B : ℝ) := by
    rw [← hb]
    exact mul_pos hap (by linarith)
  have hbu : (B : ℝ) < 4 * r := by
    linarith [mul_lt_mul_of_pos_left (show y < 1 / 2 by linarith) hap]
  have hu := Int.le_ceil (4 * r)
  have az : 0 < A := by exact_mod_cast hap
  have bz : 0 < B := by exact_mod_cast hbp
  refine ⟨A, B, ⟨az.le, Int.cast_le (R := ℝ) |>.mp (by linarith)⟩,
    ⟨bz.le, Int.cast_le (R := ℝ) |>.mp (by linarith)⟩, ?_⟩
  apply Prod.ext <;> dsimp only <;>
    apply (eq_div_iff (by positivity : (2 : ℝ) * A ≠ 0)).mpr <;> linarith

private lemma sign_dual {x y : ℝ} (h : Irrational x) (d : domain x y) :
    (0 < dual x y ↔ x < (nearest x : ℝ)) ∧ dual x y ≠ 0 := by
  have hp : 0 < (nearest x : ℝ) - y := by linarith [(gap h d).1, golden.1]
  unfold dual turn
  split_ifs with e
  · push_cast
    have t := div_pos one_pos hp
    exact ⟨iff_of_true t e, t.ne'⟩
  · push_cast
    have t := div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hp
    exact ⟨iff_of_false (not_lt.mpr t.le) e, t.ne⟩

private lemma backwards {x y u v : ℝ} (hx : Irrational x) (hu : Irrational u)
    (hd : reduced x y) (he : reduced u v)
    (hX : step x = step u) (hY : dual x y = dual u v) :
    x = u ∧ y = v := by
  have dx : domain x y := Or.inr hd
  have du : domain u v := Or.inr he
  have ht : turn x = turn u := by
    unfold turn
    have e : x < (nearest x : ℝ) ↔ u < (nearest u : ℝ) := by
      rw [← (sign_dual hx dx).1, ← (sign_dual hu du).1, hY]
    simp only [e]
  have hdif : (nearest x : ℝ) - y = (nearest u : ℝ) - v := by
    apply mul_left_cancel₀ (sign_dual hx dx).2
    rw [dual_mul hx dx, ht, hY, dual_mul hu du]
  have ha : nearest x = nearest u := by
    rcases lt_trichotomy (nearest x) (nearest u) with h | h | h
    · have hl : (nearest x : ℝ) + 1 ≤ nearest u := by
        exact_mod_cast (show nearest x + 1 ≤ nearest u by omega)
      linarith [hd.2.1, he.2.2]
    · exact h
    · have hl : (nearest u : ℝ) + 1 ≤ nearest x := by
        exact_mod_cast (show nearest u + 1 ≤ nearest x by omega)
      linarith [he.2.1, hd.2.2]
  have hdif' : (nearest x : ℝ) - x = (nearest u : ℝ) - u := by
    apply mul_left_cancel₀ (show step x ≠ 0 by linarith [step_big hx])
    rw [step_mul hx, ht, hX, step_mul hu]
  rw [ha] at hdif hdif'
  constructor <;> linarith

private def conjVal (r : ℝ) : ℕ → ℝ
  | 0 => -r
  | i + 1 => dual (step^[i] r) (conjVal r i)

private lemma orbit {r : ℝ} (hr : 1 ≤ r) (hi : Irrational r)
    (hl : lattice r r (-r)) (i : ℕ) :
    Irrational (step^[i] r) ∧ domain (step^[i] r) (conjVal r i) ∧
      lattice r (step^[i] r) (conjVal r i) := by
  induction i with
  | zero => exact ⟨hi, Or.inl ⟨hr, neg_le_neg hr⟩, hl⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply', conjVal]
    exact ⟨step_irr ih.1, Or.inr (reduce ih.1 ih.2.1), keep ih.1 ih.2.1 ih.2.2⟩

private lemma collision {r : ℝ} (hr : 1 ≤ r) (hi : Irrational r)
    (hl : lattice r r (-r)) :
    ∃ i L : ℕ, 0 < L ∧ step^[i+1] r = step^[i+L+1] r ∧
      conjVal r (i+1) = conjVal r (i+L+1) := by
  let I := Set.Icc (0 : ℤ) ⌈4 * r⌉
  let decode : ℤ × ℤ → ℝ × ℝ := fun p =>
    (((p.2 : ℝ) + 2 * r) / (2 * p.1), ((p.2 : ℝ) - 2 * r) / (2 * p.1))
  let S := decode '' (I ×ˢ I)
  have hf : I.Finite := Set.finite_Icc _ _
  have : Finite S := ((hf.prod hf).image decode).to_subtype
  have mem (i : ℕ) : (step^[i+1] r, conjVal r (i+1)) ∈ S := by
    obtain ⟨hx, hd, hlat⟩ := orbit hr hi hl i
    rw [Function.iterate_succ_apply', conjVal]
    obtain ⟨A, B, hA, hB, e⟩ :=
      bounded (by linarith : 0 < r) (reduce hx hd) (keep hx hd hlat)
    exact ⟨(A, B), ⟨hA, hB⟩, e.symm⟩
  let f : ℕ → S := fun i => ⟨_, mem i⟩
  obtain ⟨i, j, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have aux (a b : ℕ) (lt : a < b) (eq : f a = f b) :
      ∃ i L : ℕ, 0 < L ∧ step^[i+1] r = step^[i+L+1] r ∧
        conjVal r (i+1) = conjVal r (i+L+1) := by
    refine ⟨a, b - a, by omega, ?_⟩
    rw [Nat.add_sub_of_le lt.le]
    exact Prod.mk.inj (congrArg Subtype.val eq)
  rcases hne.lt_or_gt with h | h
  · exact aux i j h he
  · exact aux j i h he.symm

private lemma to_first {r : ℝ} (hr : 1 ≤ r) (hi : Irrational r)
    (hl : lattice r r (-r)) (L i : ℕ)
    (hx : step^[i+1] r = step^[i+L+1] r)
    (hy : conjVal r (i+1) = conjVal r (i+L+1)) :
    step r = step^[L+1] r ∧ conjVal r 1 = conjVal r (L+1) := by
  induction i with
  | zero =>
    simp only [zero_add, Function.iterate_one] at hx hy
    exact ⟨hx, hy⟩
  | succ i ih =>
    have red (j : ℕ) : reduced (step^[j+1] r) (conjVal r (j+1)) := by
      rw [Function.iterate_succ_apply', conjVal]
      exact reduce (orbit hr hi hl j).1 (orbit hr hi hl j).2.1
    rw [show i+1+L = i+L+1 by omega] at hx hy
    rw [Function.iterate_succ_apply' step (i+1),
      Function.iterate_succ_apply' step (i+L+1)] at hx
    change dual (step^[i+1] r) (conjVal r (i+1)) =
      dual (step^[i+L+1] r) (conjVal r (i+L+1)) at hy
    obtain ⟨a,b⟩ := backwards (orbit hr hi hl (i+1)).1 (orbit hr hi hl (i+L+1)).1
      (red i) (red (i+L)) hx hy
    exact ih a b

/- 第一次变换之后状态已经约化。首位由第一次变换所得共轭值的符号恢复。 -/
private lemma periodic {r : ℝ} (hr : 1 ≤ r) (hi : Irrational r)
    (hl : lattice r r (-r)) :
    ∃ (w : ℕ → Bool) (L : ℕ), 0 < L ∧ Function.Periodic w L ∧
      ∀ i, traceWord r i = some (w i) := by
  obtain ⟨i, L, hp, hx, hy⟩ := collision hr hi hl
  obtain ⟨hstep, hconj⟩ := to_first hr hi hl L i hx hy
  let bit : ℝ → Bool := fun x => decide (x < (nearest x : ℝ))
  refine ⟨fun j => bit (step^[j] r), L, hp, ?_, ?_⟩
  · intro j
    change bit (step^[j+L] r) = bit (step^[j] r)
    cases j with
    | zero =>
      rw [zero_add, Function.iterate_zero_apply]
      have hsign (k : ℕ) :
          0 < conjVal r (k+1) ↔ step^[k] r < (nearest (step^[k] r) : ℝ) :=
        (sign_dual (orbit hr hi hl k).1 (orbit hr hi hl k).2.1).1
      have he : step^[L] r < (nearest (step^[L] r) : ℝ) ↔ r < (nearest r : ℝ) := by
        rw [← hsign L, ← hconj]
        exact hsign 0
      simp only [bit, he]
    | succ j =>
      rw [show j.succ + L = j + (L + 1) by omega, Function.iterate_add_apply,
        ← hstep, Function.iterate_succ_apply]
  · intro j
    have he := (orbit hr hi hl j).1.ne_int (nearest (step^[j] r))
    simp only [traceWord, digit, if_neg he]
    rfl

private lemma empty (z : ℤ) (i : ℕ) : traceWord z i = none := by
  have hn (a : ℤ) : nearest a = a := by
    apply Int.ceil_eq_iff.mpr
    constructor <;> linarith
  induction i generalizing z with
  | zero => simp [traceWord, digit, hn]
  | succ i ih =>
    have hs : step z = ((0 : ℤ) : ℝ) := by simp [step, hn]
    unfold traceWord
    rw [Function.iterate_succ_apply, hs]
    exact ih 0

end

end TraceProof

open TraceProof

theorem OMA.solution : type_of% @OMA.S_oeis_a228488_c2.main := by
  intro n hn
  constructor
  · rintro ⟨a, rfl⟩ i
    rw [Nat.cast_mul, Real.sqrt_mul_self (by positivity)]
    simpa only [Int.cast_natCast] using TraceProof.empty (a : ℤ) i
  · intro hns
    have hr : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
    have hi : Irrational (Real.sqrt n) := irrational_sqrt_natCast_iff.mpr hns
    have hl : lattice (Real.sqrt n) (Real.sqrt n) (-Real.sqrt n) := by
      refine ⟨1, 0, -(n : ℤ), ?_⟩
      push_cast
      refine ⟨by ring, by ring, ?_⟩
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
    obtain ⟨w, L, hp, hw, hd⟩ := periodic hr hi hl
    refine ⟨w, L, hp, hw, hd, ?_⟩
    intro p q _ _ ht i
    filter_upwards [limit_digit hi ht i] with k hk
    exact hk.trans (hd i)
