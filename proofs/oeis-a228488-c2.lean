import OMAStatements.S_oeis_a228488_c2

namespace TraceProof

open OMA.S_oeis_a228488_c2 Filter Topology

noncomputable section

private lemma near_bounds {x : ℝ} (h : Irrational x) :
    (nearest x : ℝ) - 1 / 2 < x ∧ x < nearest x + 1 / 2 := by
  have h₁ : (nearest x : ℝ) < x - 1 / 2 + 1 := Int.ceil_lt_add_one _
  have h₂ : x - 1 / 2 ≤ nearest x := Int.le_ceil _
  refine ⟨by linarith, lt_of_le_of_ne (by linarith) fun e => h.ne_rational (2 * nearest x + 1) 2 ?_⟩
  push_cast
  linarith

private lemma step_irr {x : ℝ} (h : Irrational x) : Irrational (step x) := by
  apply Irrational.inv
  rcases abs_choice (x - nearest x) with e | e <;> rw [e]
  exacts [h.sub_intCast _, (h.sub_intCast _).neg]

private lemma step_big {x : ℝ} (h : Irrational x) : 2 < step x := by
  obtain ⟨hl, hu⟩ := near_bounds h
  refine (lt_inv_comm₀ two_pos (abs_pos.2 (sub_ne_zero.2 (h.ne_int _)))).2 (abs_lt.2 ?_)
  constructor <;> linarith

private lemma stable {x : ℝ} {f : ℕ → ℝ} (h : Irrational x)
    (hf : Tendsto f atTop (𝓝 x)) :
    Tendsto (fun k => step (f k)) atTop (𝓝 (step x)) ∧
      ∀ᶠ k in atTop, digit (f k) = digit x := by
  obtain ⟨hl, hu⟩ := near_bounds h
  obtain ⟨lo, hi⟩ := tendsto_order.mp hf
  have ha : ∀ᶠ k in atTop, nearest (f k) = nearest x := by
    filter_upwards [lo _ hl, hi _ hu] with k hk h'k
    exact Int.ceil_eq_iff.2 ⟨by linarith, by linarith⟩
  constructor
  · refine ((hf.sub_const (nearest x : ℝ)).abs.inv₀
      (abs_ne_zero.2 (sub_ne_zero.2 (h.ne_int _)))).congr' (ha.mono fun k hk => ?_)
    simp only [step, hk]
  · rcases (h.ne_int (nearest x)).lt_or_gt with e | e
    · filter_upwards [ha, hi _ e] with k hk hk'
      simp [digit, hk, hk'.ne, e.ne, hk', e]
    · filter_upwards [ha, lo _ e] with k hk hk'
      simp [digit, hk, hk'.ne', e.ne', hk'.asymm, e.asymm]

private lemma limit_digit {x : ℝ} {f : ℕ → ℝ} (h : Irrational x)
    (hf : Tendsto f atTop (𝓝 x)) (i : ℕ) :
    ∀ᶠ k in atTop, traceWord (f k) i = traceWord x i := by
  induction i generalizing x f with
  | zero => exact (stable h hf).2
  | succ i ih => exact ih (step_irr h) (stable h hf).1

/- 共轭值的约化区间为 (-g, 1-g)，宽度恰为 1。 -/
private def g : ℝ := (Real.sqrt 5 - 1) / 2

private lemma golden : 1 / 2 < g ∧ g < 2 / 3 ∧ g ^ 2 + g = 1 := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have := Real.sqrt_nonneg 5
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
  have key (n : ℤ) (hn : (n : ℝ) < nearest x) : (n : ℝ) + 1 ≤ nearest x := by
    exact_mod_cast Int.cast_lt.1 hn
  rcases d with ⟨hx, hy⟩ | ⟨hx, -, hy⟩
  · have := key 0 (by push_cast; linarith)
    push_cast at this
    refine ⟨by linarith, fun e => ?_⟩
    have := key 1 (by push_cast; linarith)
    push_cast at this
    linarith
  · have := key 1 (by push_cast; linarith)
    push_cast at this
    refine ⟨by linarith, fun e => ?_⟩
    have := key 2 (by push_cast; linarith)
    push_cast at this
    linarith

private lemma den_pos {x y : ℝ} (h : Irrational x) (d : domain x y) :
    0 < (nearest x : ℝ) - y := by
  linarith [(gap h d).1, golden.1]

private lemma reduce {x y : ℝ} (h : Irrational x) (d : domain x y) :
    reduced (step x) (dual x y) := by
  obtain ⟨hg, hg', he⟩ := golden
  obtain ⟨hd, hd'⟩ := gap h d
  have hp := den_pos h d
  refine ⟨step_big h, ?_⟩
  rw [dual, lt_div_iff₀ hp, div_lt_iff₀ hp, turn]
  split_ifs with e <;> push_cast
  · have := mul_lt_mul_of_pos_left (hd' e) (show 0 < 1 - g by linarith)
    constructor <;> nlinarith
  · have := mul_lt_mul_of_pos_left hd (show 0 < g by linarith)
    constructor <;> nlinarith

private lemma step_mul {x : ℝ} (h : Irrational x) :
    step x * ((nearest x : ℝ) - x) = turn x := by
  rw [step, turn, inv_mul_eq_iff_eq_mul₀ (abs_ne_zero.2 (sub_ne_zero.2 (h.ne_int _)))]
  split_ifs with e
  · simp [abs_of_neg (sub_neg.2 e)]
  · simp [abs_of_nonneg (sub_nonneg.2 (not_lt.1 e))]

private lemma dual_mul {x y : ℝ} (h : Irrational x) (d : domain x y) :
    dual x y * ((nearest x : ℝ) - y) = turn x :=
  div_mul_cancel₀ _ (den_pos h d).ne'

/- A、B、C 分别为二次多项式的首项系数、中间系数的相反数和常数项。
   换元后保持 A(x-y) = 2r，故可在约化区间内控制系数。 -/
private def lattice (r x y : ℝ) : Prop :=
  ∃ A B C : ℤ, (A : ℝ) * (x - y) = 2 * r ∧
    (A : ℝ) * (x + y) = B ∧ (A : ℝ) * x * y = C

private lemma keep {r x y : ℝ} (h : Irrational x) (d : domain x y) (hl : lattice r x y) :
    lattice r (step x) (dual x y) := by
  obtain ⟨A, B, C, hr, hb, hc⟩ := hl
  have hs : (turn x : ℝ) ^ 2 = 1 := by unfold turn; split <;> norm_num
  have hx := step_mul h
  have hy := dual_mul h d
  generalize turn x = s, nearest x = a, step x = X, dual x y = Y at *
  refine ⟨s * (A * a ^ 2 - B * a + C), 2 * a * A - B, s * A, ?_⟩
  push_cast
  rw [← hb, ← hc, ← hr]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (s : ℝ) * A * (a - y) * hx - s * A * (a - x) * hy + A * (x - y) * hs
  · linear_combination (s : ℝ) * A * (a - y) * hx + s * A * (a - x) * hy + A * (2 * a - x - y) * hs
  · linear_combination (s : ℝ) * A * (Y * (a - y)) * hx + (s : ℝ) ^ 2 * A * hy + s * A * hs

private lemma bounded {r : ℝ} (hr : 0 < r) :
    {p : ℝ × ℝ | reduced p.1 p.2 ∧ lattice r p.1 p.2}.Finite := by
  have hI := Set.finite_Icc 0 ⌈4 * r⌉
  refine ((hI.prod hI).image fun p => (((p.2 : ℝ) + 2 * r) / (2 * p.1),
    ((p.2 : ℝ) - 2 * r) / (2 * p.1))).subset ?_
  rintro ⟨x, y⟩ ⟨⟨hx, hy, hy'⟩, A, B, -, ha, hb, -⟩
  obtain ⟨hg, hg', -⟩ := golden
  dsimp only at hx hy hy' ha hb
  have hap : 0 < (A : ℝ) := pos_of_mul_pos_left (b := x - y) (by linarith) (by linarith)
  have hau : (A : ℝ) < 2 * r := by
    linarith [mul_lt_mul_of_pos_left (show 1 < x - y by linarith) hap]
  have hbp : 0 < (B : ℝ) := hb ▸ mul_pos hap (by linarith)
  have hbu : (B : ℝ) < 4 * r := by
    linarith [mul_lt_mul_of_pos_left (show y < 1 / 2 by linarith) hap]
  refine ⟨(A, B), ⟨⟨(Int.cast_pos.1 hap).le, (Int.lt_ceil.2 (by linarith)).le⟩,
    (Int.cast_pos.1 hbp).le, (Int.lt_ceil.2 (by linarith)).le⟩, ?_⟩
  have : (2 : ℝ) * A ≠ 0 := by positivity
  refine Prod.ext ?_ ?_ <;> dsimp only <;> rw [div_eq_iff this] <;> linarith

private lemma sign_dual {x y : ℝ} (h : Irrational x) (d : domain x y) :
    0 < dual x y ↔ x < (nearest x : ℝ) := by
  rw [dual, div_pos_iff_of_pos_right (den_pos h d), turn]
  split_ifs with e <;> norm_num [e]

private lemma backwards {x y u v : ℝ} (hx : Irrational x) (hu : Irrational u)
    (hd : reduced x y) (he : reduced u v)
    (hX : step x = step u) (hY : dual x y = dual u v) :
    x = u ∧ y = v := by
  have ht : turn x = turn u := by
    simp only [turn, ← sign_dual hx (.inr hd), ← sign_dual hu (.inr he), hY]
  simp only [dual, ht, div_eq_mul_inv] at hY
  have hdif := inv_inj.1 (mul_left_cancel₀
    (show (turn u : ℝ) ≠ 0 by unfold turn; split <;> norm_num) hY)
  have ha : nearest x = nearest u :=
    sub_eq_zero.1 <| Int.abs_lt_one_iff.1 <| (Int.cast_lt (R := ℝ)).1 <| by
      push_cast
      exact abs_lt.2 ⟨by linarith [hd.2.1, he.2.2], by linarith [he.2.1, hd.2.2]⟩
  have hdif' : (nearest x : ℝ) - x = (nearest u : ℝ) - u := by
    apply mul_left_cancel₀ (show step x ≠ 0 by linarith [step_big hx])
    rw [step_mul hx, ht, hX, step_mul hu]
  rw [ha] at hdif hdif'
  constructor <;> linarith

private def F (p : ℝ × ℝ) : ℝ × ℝ := (step p.1, dual p.1 p.2)

/- 第一次变换之后状态已经约化。约化状态有限且变换在其上单射，故纯周期。
   首位由第一次变换所得共轭值的符号恢复。 -/
private lemma periodic {r : ℝ} (hr : 1 ≤ r) (hi : Irrational r)
    (hl : lattice r r (-r)) :
    ∃ (w : ℕ → Bool) (L : ℕ), 0 < L ∧ Function.Periodic w L ∧
      ∀ i, traceWord r i = some (w i) := by
  let S := {p : ℝ × ℝ | Irrational p.1 ∧ reduced p.1 p.2 ∧ lattice r p.1 p.2}
  have enter (p : ℝ × ℝ) (h : Irrational p.1) (d : domain p.1 p.2)
      (l : lattice r p.1 p.2) : F p ∈ S := ⟨step_irr h, reduce h d, keep h d l⟩
  have maps : Set.MapsTo F S S := fun p h => enter p h.1 (.inr h.2.1) h.2.2
  have inj : Set.InjOn F S := fun p hp q hq e => by
    obtain ⟨a, b⟩ := backwards hp.1 hq.1 hp.2.1 hq.2.1 (congrArg Prod.fst e) (congrArg Prod.snd e)
    exact Prod.ext a b
  have fin : S.Finite := (bounded (zero_lt_one.trans_le hr)).subset fun p h => h.2
  have h0 : domain r (-r) := .inl ⟨hr, neg_le_neg hr⟩
  have h1 : F (r, -r) ∈ S := enter (r, -r) hi h0 hl
  obtain ⟨m, n, hmn, e⟩ := fin.exists_lt_map_eq_of_forall_mem fun k => maps.iterate k h1
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  rw [add_assoc, Function.iterate_add_apply] at e
  have per := inj.iterate maps m (maps.iterate (L + 1) h1) h1 e.symm
  refine ⟨fun j => decide (0 < (F^[j] (F (r, -r))).2), L + 1, L.succ_pos, fun j => ?_, fun j => ?_⟩
  · dsimp only
    rw [Function.iterate_add_apply, per]
  · have orbit : Irrational (F^[j] (r, -r)).1 ∧ domain (F^[j] (r, -r)).1 (F^[j] (r, -r)).2 := by
      cases j with
      | zero => exact ⟨hi, h0⟩
      | succ k => exact ⟨(maps.iterate k h1).1, .inr (maps.iterate k h1).2.1⟩
    have fst : (F^[j] (r, -r)).1 = step^[j] r :=
      Function.Semiconj.iterate_right (f := Prod.fst) (ga := F) (gb := step) (fun _ => rfl) j (r, -r)
    dsimp only
    rw [traceWord, ← fst, digit, if_neg (orbit.1.ne_int _), ← Function.iterate_succ_apply,
      Function.iterate_succ_apply']
    exact congrArg some (decide_eq_decide.2 (sign_dual orbit.1 orbit.2).symm)

private lemma empty (z i : ℕ) : traceWord z i = none := by
  have hn (a : ℕ) : nearest a = a :=
    Int.ceil_eq_iff.2 (by push_cast; constructor <;> linarith)
  induction i generalizing z with
  | zero => simp [traceWord, digit, hn]
  | succ i ih =>
    have hs : step z = (0 : ℕ) := by simp [step, hn]
    simpa only [traceWord, Function.iterate_succ_apply, hs] using ih 0

end

end TraceProof

theorem OMA.solution : type_of% @OMA.S_oeis_a228488_c2.main := by
  intro n hn
  constructor
  · rintro ⟨a, rfl⟩ i
    rw [Nat.cast_mul, Real.sqrt_mul_self (by positivity)]
    exact TraceProof.empty a i
  · intro hns
    have hr : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
    have hi : Irrational (Real.sqrt n) := irrational_sqrt_natCast_iff.mpr hns
    obtain ⟨w, L, hp, hw, hd⟩ :=
      TraceProof.periodic hr hi ⟨1, 0, -n, by push_cast; ring, by simp, by simp⟩
    exact ⟨w, L, hp, hw, hd, fun p q _ _ ht i =>
      (TraceProof.limit_digit hi ht i).mono fun k hk => hk.trans (hd i)⟩
