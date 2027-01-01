import OMAStatements.S_mo_65931_c2

open MeasureTheory Filter
open scoped Topology
open OMA.S_mo_65931_c2

namespace Thinning
noncomputable section

abbrev Tail := ℕ → ℝ
def hit (v : Tail) : ℝ := v 0 - v 1
def shift (v : Tail) : Tail := fun n => v (n+1)
def advance (g v : Tail) : Tail := hit v • g + shift v

/-- 若上方过程刚输出一，从下方可用的零中扣去质量 δ 后，归一化得到的条件尾分布。 -/
def miss (g : Tail) (δ : ℝ) (v : Tail) : Tail :=
  (1-δ)⁻¹ • ((hit v - δ) • g + shift v)

structure Policy (g : Tail) where
  δ : ℝ
  pos : 0 < δ
  lt : δ < 1
  good : Tail → Prop
  reset : good g
  norm : ∀ {v}, good v → v 0 = 1
  enough : ∀ {v}, good v → δ ≤ hit v
  closed : ∀ {v}, good v → good (miss g δ v)

variable {α β : ℝ} {g e : Tail}

lemma eq_tail (hb : 0 ≤ β) (hb' : β < 1) (he : TailLaw e)
    (eq : advance g e = e) (hg : ∀ n, g (n+1) ≤ β^n) (n : ℕ) :
    (1-β) * e (n+1) ≤ β^n := by
  let f := fun k : ℕ => (1-β) * e (k+1) - β^k
  have m : Monotone f := by
    apply monotone_nat_of_le_succ
    intro k
    have h := congrFun eq (k+1)
    change hit e * g (k+1) + e (k+1+1) = e (k+1) at h
    have bound : hit e * g (k+1) ≤ β^k := by
      have h0 : 0 ≤ hit e := sub_nonneg.mpr (he.2.1 (Nat.zero_le _))
      have h1 : hit e ≤ 1 := by unfold hit; rw [he.1]; exact sub_le_self _ (he.2.2.1 _)
      exact (mul_le_mul_of_nonneg_left (hg k) h0).trans
        (mul_le_of_le_one_left (pow_nonneg hb _) h1)
    dsimp [f]
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr hb'.le),
      congrArg (fun x => (1-β) * x) h]
  have lim : Tendsto f atTop (𝓝 0) := by
    have h := (he.2.2.2.comp (tendsto_add_atTop_nat 1)).const_mul (1-β)
    simpa [f, Function.comp_def] using h.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hb hb')
  exact sub_nonpos.mp (m.ge_of_tendsto lim n)

lemma hit_pos (he : TailLaw e) (eq : advance g e = e) : 0 < hit e := by
  have hn : 0 ≤ hit e := sub_nonneg.mpr (he.2.1 (Nat.zero_le _))
  by_contra! h
  have hz := le_antisymm h hn
  have all : ∀ n, e n = 1 := by
    intro n
    induction n with
    | zero => exact he.1
    | succ n ih =>
      have step := congrFun eq n
      change hit e * g n + e (n+1) = e n at step
      simpa [hz, ih] using step
  have : (1 : ℝ) ≤ 0 := ge_of_tendsto he.2.2.2 (Eventually.of_forall fun n => (all n).ge)
  linarith

/-- 要保持 d * v (n+1) ≤ β^n 和 b n ≤ 1 - v (n+1)。
当 n 较大时第一式保证第二式。其余情形利用 α 从 n+1 反推到 n，
每步留出至少 δ 的余量供抽取零点。 -/
structure Barrier (α β : ℝ) where
  d : ℝ
  b : ℕ → ℝ
  δ : ℝ
  dp : 0 < d
  slack : d + β ≤ 1 - δ
  pos : 0 < δ
  small : ∀ n, δ ≤ b n
  bound : ∀ n, b n ≤ 1/2
  alt : ∀ n, β^n ≤ d/2 ∨ b n + δ ≤ α * b (n+1)

namespace Barrier

variable (B : Barrier α β)

def Good (v : Tail) : Prop :=
  v 0 = 1 ∧ Antitone v ∧ (∀ n, 0 ≤ v n) ∧
    (∀ n, B.d * v (n+1) ≤ β^n) ∧ (∀ n, B.b n ≤ 1 - v (n+1))

lemma enough {v : Tail} (hv : B.Good v) : B.δ ≤ hit v := by
  unfold hit
  rw [hv.1]
  exact (B.small 0).trans (hv.2.2.2.2 0)

lemma lt : B.δ < 1 := by linarith [B.small 0, B.bound 0]

lemma stable (ha : α ≤ 1) (hg : B.Good g) (hg1 : g 1 = 1-α)
    (hgβ : ∀ n, g (n+1) ≤ β^n) {v : Tail} (hv : B.Good v) :
    B.Good (miss g B.δ v) := by
  have hd : 0 < 1 - B.δ := sub_pos.mpr B.lt
  have h0 := B.pos
  have hp := B.dp
  have hc : 0 ≤ hit v - B.δ := sub_nonneg.mpr (B.enough hv)
  have hc' : hit v - B.δ ≤ 1 := by
    unfold hit
    rw [hv.1]
    linarith [hv.2.2.1 1]
  have formula (n : ℕ) : (1-B.δ) * miss g B.δ v n =
      (hit v - B.δ) * g n + v (n+1) := by
    change (1-B.δ) * ((1-B.δ)⁻¹ * _) = _
    rw [mul_inv_cancel_left₀ hd.ne']
    rfl
  have tail (n : ℕ) : B.d * miss g B.δ v (n+1) ≤ β^n := by
    apply (mul_le_mul_iff_right₀ hd).mp
    rw [mul_left_comm, formula, mul_add]
    have h : (hit v - B.δ) * g (n+1) ≤ β^n :=
      (mul_le_of_le_one_left (hg.2.2.1 _) hc').trans (hgβ _)
    have t := hv.2.2.2.1 (n+1)
    rw [pow_succ] at t
    have hβ : 0 ≤ β^n := (hg.2.2.1 _).trans (hgβ n)
    nlinarith only [t, mul_le_mul_of_nonneg_left h hp.le,
      mul_le_mul_of_nonneg_right B.slack hβ]
  refine ⟨?_, ?_, ?_, tail, ?_⟩
  · apply mul_left_cancel₀ hd.ne'
    rw [formula, hg.1, hit, hv.1]
    ring
  · intro i j hij
    apply (mul_le_mul_iff_right₀ hd).mp
    rw [formula, formula]
    exact add_le_add (mul_le_mul_of_nonneg_left (hg.2.1 hij) hc)
      (hv.2.1 (Nat.add_le_add_right hij 1))
  · intro n
    apply (mul_le_mul_iff_right₀ hd).mp
    rw [mul_zero, formula]
    exact add_nonneg (mul_nonneg hc (hg.2.2.1 _)) (hv.2.2.1 _)
  · intro n
    rcases B.alt n with h | h
    · have half : miss g B.δ v (n+1) ≤ 1/2 := by
        apply (mul_le_mul_iff_right₀ hp).mp
        linarith [tail n]
      linarith [B.bound n]
    · have h1 : g (n+1) ≤ 1-α := (hg.2.1 (Nat.succ_le_succ (Nat.zero_le n))).trans_eq hg1
      have h2 : v (n+1+1) ≤ v 1 := hv.2.1 (Nat.succ_le_succ (Nat.zero_le _))
      have h3 := mul_le_mul_of_nonneg_left h1 hc
      rw [hit, hv.1] at h3
      have h4 : 0 ≤ α := by linarith [hg.2.1 (show 0 ≤ (1 : ℕ) by decide), hg.1]
      have h5 := formula (n+1)
      rw [hit, hv.1] at h5
      have h6 : B.b n ≤ 1 - B.δ - (1-B.δ) * miss g B.δ v (n+1) := by
        nlinarith only [h, h3, h5, mul_le_mul_of_nonneg_left (hv.2.2.2.2 (n+1)) h4,
          mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h2),
          mul_nonneg (sub_nonneg.mpr ha) h0.le]
      apply (mul_le_mul_iff_right₀ hd).mp
      nlinarith only [h6, mul_nonneg h0.le (h0.le.trans (B.small n))]

end Barrier

lemma make_policy (ha : 0 < α) (ha' : α ≤ 1) (hb : 0 ≤ β) (hb' : β < 1)
    (hg : TailLaw g) (hg1 : g 1 = 1-α) (hgt : ∀ n, g (n+1) ≤ (1-α) * β^n)
    (he : TailLaw e) (eq : advance g e = e) :
    ∃ P : Policy g, P.good e := by
  have hgβ (n : ℕ) : g (n+1) ≤ β^n :=
    (hgt n).trans (mul_le_of_le_one_left (pow_nonneg hb _) (by linarith))
  let d := (1-β)/2
  have dp : 0 < d := by unfold d; linarith
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < d/2 by positivity) hb'
  let c := min (min α (hit e)) (1/2)
  have cp : 0 < c := lt_min (lt_min ha (hit_pos he eq)) (by norm_num)
  let b := fun n : ℕ => c * (α/2)^(K-n)
  let δ := min d (b 0)
  have hp : 0 < δ := lt_min dp (by unfold b; positivity)
  have r0 : 0 ≤ α/2 := by linarith
  have r1 : α/2 ≤ 1 := by linarith
  have small (n : ℕ) : δ ≤ b n := by
    apply (min_le_right d (b 0)).trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one r0 r1 (by omega)) cp.le
  have bc (n : ℕ) : b n ≤ c :=
    mul_le_of_le_one_right cp.le (pow_le_one₀ r0 r1)
  have alt (n : ℕ) : β^n ≤ d/2 ∨ b n + δ ≤ α * b (n+1) := by
    by_cases h : K ≤ n
    · exact Or.inl ((pow_le_pow_of_le_one hb hb'.le h).trans hK.le)
    · right
      have h2 : 2 * b n = α * b (n+1) := by
        unfold b
        rw [show K-n = K-(n+1)+1 by omega, pow_succ]
        ring
      linarith [small n]
  let B : Barrier α β :=
    { d := d, b := b, δ := δ, dp := dp, pos := hp, small := small,
      slack := by
        have h : δ ≤ d := min_le_left _ _
        unfold d at *
        linarith
      bound := fun n => (bc n).trans (min_le_right _ _)
      alt := alt }
  have ggood : B.Good g := by
    refine ⟨hg.1, hg.2.1, hg.2.2.1, fun n => ?_, fun n => ?_⟩
    · exact (mul_le_of_le_one_left (hg.2.2.1 _) (show B.d ≤ 1 by
        change (1-β)/2 ≤ 1
        linarith)).trans (hgβ n)
    · have h : B.b n ≤ α := (bc n).trans ((min_le_left _ _).trans (min_le_left _ _))
      linarith [hg.2.1 (show 1 ≤ n+1 by omega)]
  have egood : B.Good e := by
    refine ⟨he.1, he.2.1, he.2.2.1, fun n => ?_, fun n => ?_⟩
    · exact (mul_le_mul_of_nonneg_right (show B.d ≤ 1-β by
        change (1-β)/2 ≤ 1-β
        linarith) (he.2.2.1 _)).trans (eq_tail hb hb' he eq hgβ n)
    · have h : B.b n ≤ hit e := (bc n).trans ((min_le_left _ _).trans (min_le_right _ _))
      rw [hit, he.1] at h
      linarith [he.2.1 (show 1 ≤ n+1 by omega)]
  exact ⟨⟨δ, hp, B.lt, B.Good, ggood, fun h => h.1,
    B.enough, B.stable ha' ggood hg1 hgβ⟩, egood⟩

/-- 用三个符号依次编码 (0,0)、(0,1)、(1,1)。 -/
abbrev OrderedPath := ℤ → Fin 3
def lower (a : Fin 3) : Bool := decide (a = 2)
def upper (a : Fin 3) : Bool := decide (a ≠ 0)

abbrev Pay := OrderedPath → ℝ
def put (i : ℤ) (a : Fin 3) (F : Pay) : Pay := fun z => F (Function.update z i a)

namespace Policy
variable (P : Policy g)

def rate (f : Tail) := P.δ / hit f

lemma rate_nonneg {f : Tail} (hf : P.good f) : 0 ≤ P.rate f :=
  div_nonneg P.pos.le (P.pos.le.trans (P.enough hf))

lemma rate_le {f : Tail} (hf : P.good f) : P.rate f ≤ 1 :=
  (div_le_one (P.pos.trans_le (P.enough hf))).mpr (P.enough hf)

lemma rate_hit {f : Tail} (hf : P.good f) : P.rate f * hit f = P.δ :=
  div_mul_cancel₀ _ (P.pos.trans_le (P.enough hf)).ne'

/-- 计算填好区间 [i,i+n) 后的期望。f 只以上方过程的历史为条件，
未归一化的 v 还记录下方过程的历史。下方为零时，选取概率只依赖 f。
下方为一时，只能输出编码 2。 -/
def draw : ℕ → ℤ → Tail → Tail → Pay → ℝ
  | 0, _, _, v, F => v 0 * F (fun _ => 0)
  | n+1, i, f, v, F =>
    P.rate f * hit v * draw n (i+1) g g (put i 0 F) +
    ((1 - P.rate f) * hit v) * draw n (i+1) (miss g P.δ f) g (put i 1 F) +
    draw n (i+1) (miss g P.δ f) (shift v) (put i 2 F)

lemma draw_mix (n : ℕ) (i : ℤ) (f u v : Tail) (F : Pay) (a b : ℝ) :
    P.draw n i f (a • u + b • v) F =
      a * P.draw n i f u F + b * P.draw n i f v F := by
  induction n generalizing i f u v F with
  | zero => simp only [draw, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  | succ n ih =>
    have h : shift (a • u + b • v) = a • shift u + b • shift v := rfl
    rw [draw, h, ih, draw, draw]
    simp only [hit, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

lemma draw_add (n : ℕ) (i : ℤ) (f v : Tail) (F G : Pay) :
    P.draw n i f v (F + G) = P.draw n i f v F + P.draw n i f v G := by
  induction n generalizing i f v F G with
  | zero => simp [draw, mul_add]
  | succ n ih =>
    have h (a) : put i a (F + G) = put i a F + put i a G := rfl
    simp only [draw, h, ih]
    ring

lemma draw_smul (n : ℕ) (i : ℤ) (f v : Tail) (F : Pay) (a : ℝ) :
    P.draw n i f v (a • F) = a * P.draw n i f v F := by
  induction n generalizing i f v F with
  | zero => simp [draw]; ring
  | succ n ih =>
    have h (c) : put i c (a • F) = a • put i c F := rfl
    simp only [draw, h, ih]
    ring

lemma draw_zero (n : ℕ) (i : ℤ) (f v : Tail) : P.draw n i f v 0 = 0 := by
  simpa using P.draw_smul n i f v 0 0

lemma draw_one (n : ℕ) (i : ℤ) (f v : Tail) : P.draw n i f v 1 = v 0 := by
  induction n generalizing i f v with
  | zero => simp [draw]
  | succ n ih =>
    have h (c) : put i c 1 = 1 := rfl
    simp only [draw, h, ih, P.norm P.reset, hit, shift]
    ring

lemma draw_mono (hg : TailLaw g) (n : ℕ) (i : ℤ) (f v : Tail)
    (hf : P.good f) (hv : Antitone v) (hnv : ∀ k, 0 ≤ v k) (F G : Pay) (h : F ≤ G) :
    P.draw n i f v F ≤ P.draw n i f v G := by
  induction n generalizing i f v F G with
  | zero =>
    simp only [draw]
    exact mul_le_mul_of_nonneg_left (h _) (hnv 0)
  | succ n ih =>
    have hn : 0 ≤ hit v := sub_nonneg.mpr (hv (Nat.zero_le _))
    have hput (c) : put i c F ≤ put i c G := fun z => h _
    rw [draw, draw]
    exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (ih _ _ _ P.reset hg.2.1 hg.2.2.1 _ _ (hput 0))
        (mul_nonneg (P.rate_nonneg hf) hn))
      (mul_le_mul_of_nonneg_left (ih _ _ _ (P.closed hf) hg.2.1 hg.2.2.1 _ _ (hput 1))
        (mul_nonneg (sub_nonneg.mpr (P.rate_le hf)) hn)))
      (ih _ _ _ (P.closed hf) (fun _ _ h => hv (Nat.add_le_add_right h 1)) (fun k => hnv (k+1)) _ _ (hput 2))

/-- 用 Riesz 表示定理在完整路径空间上实现有限区间实验，区间外用零填充。 -/
lemma realize (hg : TailLaw g) (he : TailLaw e) (h : P.good e) (n : ℕ) (i : ℤ) :
    ∃ μ : ProbabilityMeasure OrderedPath, ∀ F : Pay, Continuous F →
      (∫ z, F z ∂(μ : Measure OrderedPath)) = P.draw n i e e F := by
  let L : CompactlySupportedContinuousMap OrderedPath ℝ →ₚ[ℝ] ℝ :=
    { toFun := fun F => P.draw n i e e F
      map_add' := fun F G => P.draw_add n i e e F G
      map_smul' := fun a F => P.draw_smul n i e e F a
      monotone' := fun F G hfg => P.draw_mono hg n i e e h he.2.1 he.2.2.1 F G hfg }
  let μ := RealRMK.rieszMeasure L
  have val (F : Pay) (hf : Continuous F) :
      (∫ z, F z ∂μ) = P.draw n i e e F := by
    let H : CompactlySupportedContinuousMap OrderedPath ℝ :=
      { toFun := F, continuous_toFun := hf
        hasCompactSupport' := HasCompactSupport.of_compactSpace _ }
    exact RealRMK.integral_rieszMeasure L H
  have prob : IsProbabilityMeasure μ := by
    apply isProbabilityMeasure_iff_real.mpr
    have h1 := val 1 continuous_const
    rw [P.draw_one, he.1] at h1
    simpa only [Pi.one_apply, integral_const, smul_eq_mul, mul_one] using h1
  exact ⟨⟨μ, prob⟩, val⟩
end Policy

lemma continuous_block {A : Type} [TopologicalSpace A] [DiscreteTopology A]
    (π : A → Bool) (t : ℤ) (w : List Bool) :
    Continuous (block π t w) := by
  induction w generalizing t with
  | nil => exact continuous_const
  | cons b w ih =>
    have hc : Continuous (fun a : A => if π a = b then (1 : ℝ) else 0) :=
      continuous_of_discreteTopology
    exact (hc.comp (continuous_apply t)).mul (ih (t+1))

lemma put_later (π : Fin 3 → Bool) {i t : ℤ} (h : i < t) (a : Fin 3) (w : List Bool) :
    put i a (block π t w) = block π t w := by
  funext z
  induction w generalizing t with
  | nil => rfl
  | cons b w ih =>
    change block π t (b :: w) (Function.update z i a) = _
    rw [block, Function.update_of_ne h.ne', block]
    exact congrArg (_ * ·) (ih (t := t+1) (by omega))

lemma put_now (π : Fin 3 → Bool) (i : ℤ) (a : Fin 3) (b : Bool) (w : List Bool) :
    put i a (block π i (b :: w)) =
      if π a = b then block π (i+1) w else 0 := by
  funext z
  have m := congrFun (put_later π (show i < i+1 by omega) a w) z
  unfold put at *
  rw [block, Function.update_self, m]
  split <;> simp

namespace Policy
variable (P : Policy g)

/-- 无论选取概率如何，下方边缘律都遵守给定的更新转移。 -/
lemma lower_start (n : ℕ) (i : ℤ) (f v : Tail) (w : List Bool) (hw : w.length ≤ n) :
    P.draw n i f v (block lower i w) = renewal g v w := by
  induction w generalizing n i f v with
  | nil => exact P.draw_one n i f v
  | cons b w ih =>
    cases n with
    | zero => simp at hw
    | succ n =>
      have hw' : w.length ≤ n := Nat.le_of_succ_le_succ hw
      cases b
      · rw [draw, put_now, put_now, put_now,
          if_pos (show lower 0 = false by rfl), if_pos (show lower 1 = false by rfl),
          if_neg (show lower 2 ≠ false by decide), draw_zero,
          ih _ _ _ _ hw', ih _ _ _ _ hw', renewal]
        unfold hit
        ring
      · rw [draw, put_now, put_now, put_now,
          if_neg (show lower 0 ≠ true by decide), if_neg (show lower 1 ≠ true by decide),
          if_pos (show lower 2 = true by rfl), draw_zero, draw_zero,
          ih _ _ _ _ hw', renewal]
        simp only [mul_zero, add_zero, zero_add]
        rfl

lemma lower_window (k n : ℕ) (i t : ℤ) (f v : Tail) (w : List Bool)
    (ht : i + k = t) (hw : k + w.length ≤ n) :
    P.draw n i f v (block lower t w) = renewal g ((advance g)^[k] v) w := by
  induction k generalizing i n f v with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at ht
    subst t
    exact P.lower_start n i f v w (by omega)
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hi : i < t := by omega
      have ht' : i+1 + k = t := by omega
      have hw' : k + w.length ≤ n := by omega
      rw [draw, put_later _ hi, put_later _ hi, put_later _ hi]
      have same := (ih n (i+1) g g ht' hw').trans
        (ih n (i+1) (miss g P.δ f) g ht' hw').symm
      rw [same, Function.iterate_succ_apply,
        ← ih n (i+1) (miss g P.δ f) (advance g v) ht' hw']
      have mix := P.draw_mix n (i+1) (miss g P.δ f) g (shift v)
        (block lower t w) (hit v) 1
      rw [one_smul, one_mul] at mix
      rw [advance, mix]
      ring

/-- 上方输出一的两种途径合并后，剩余质量为 1-δ，条件尾分布恰为 miss。 -/
lemma merge (n : ℕ) (i : ℤ) (r f : Tail) (hf : P.good f) (F : Pay) :
    (1 - P.rate f) * hit f * P.draw n i r g F + P.draw n i r (shift f) F =
      (1-P.δ) * P.draw n i r (miss g P.δ f) F := by
  have nz : 1-P.δ ≠ 0 := (sub_pos.mpr P.lt).ne'
  rw [miss, smul_add, smul_smul, draw_mix, sub_mul, one_mul, P.rate_hit hf]
  rw [mul_add (1-P.δ), ← mul_assoc (1-P.δ), ← mul_assoc (1-P.δ),
    mul_inv_cancel₀ nz, one_mul, ← mul_assoc (1-P.δ), mul_inv_cancel₀ nz, one_mul]

lemma upper_start (n : ℕ) (i : ℤ) (f : Tail) (hf : P.good f)
    (w : List Bool) (hw : w.length ≤ n) :
    P.draw n i f f (block upper i w) = coin (1-P.δ) w := by
  induction w generalizing n i f with
  | nil => exact (P.draw_one n i f f).trans (P.norm hf)
  | cons b w ih =>
    cases n with
    | zero => simp at hw
    | succ n =>
      have hw' : w.length ≤ n := Nat.le_of_succ_le_succ hw
      cases b
      · rw [draw, put_now, put_now, put_now,
          if_pos (show upper 0 = false by rfl), if_neg (show upper 1 ≠ false by decide),
          if_neg (show upper 2 ≠ false by decide), draw_zero, draw_zero,
          ih _ _ _ P.reset hw', P.rate_hit hf, coin]
        ring
      · rw [draw, put_now, put_now, put_now,
          if_neg (show upper 0 ≠ true by decide), if_pos (show upper 1 = true by rfl),
          if_pos (show upper 2 = true by rfl), draw_zero, mul_zero, zero_add,
          P.merge _ _ _ _ hf, ih _ _ _ (P.closed hf) hw', coin]

lemma upper_window (k n : ℕ) (i t : ℤ) (f : Tail) (hf : P.good f) (w : List Bool)
    (ht : i + k = t) (hw : k + w.length ≤ n) :
    P.draw n i f f (block upper t w) = coin (1-P.δ) w := by
  induction k generalizing i n f with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at ht
    subst t
    exact P.upper_start n i f hf w (by omega)
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hi : i < t := by omega
      have ht' : i+1 + k = t := by omega
      have hw' : k + w.length ≤ n := by omega
      rw [draw, put_later _ hi, put_later _ hi, put_later _ hi, add_assoc,
        P.merge _ _ _ _ hf, P.rate_hit hf,
        ih _ _ _ P.reset ht' hw', ih _ _ _ (P.closed hf) ht' hw']
      ring

end Policy

/-- 柱集概率在弱拓扑下连续，因此对所有充分大区间成立的等式在同一聚点仍成立。 -/
lemma transfer {m : ℕ → ProbabilityMeasure OrderedPath} {ν : ProbabilityMeasure OrderedPath}
    (hν : ClusterPt ν (Filter.map m atTop)) (π : Fin 3 → Bool) (t : ℤ) (w : List Bool)
    {c : ℝ} (h : ∀ᶠ n in atTop, (∫ z, block π t w z ∂(m n : Measure OrderedPath)) = c) :
    (∫ z, block π t w z ∂(ν : Measure OrderedPath)) = c := by
  let I := fun μ : ProbabilityMeasure OrderedPath =>
    ∫ z, block π t w z ∂(μ : Measure OrderedPath)
  have cont : Continuous I :=
    ProbabilityMeasure.continuous_integral_continuousMap
      (⟨block π t w, continuous_block π t w⟩ : C(OrderedPath, ℝ))
  let l := 𝓝 ν ⊓ Filter.map m atTop
  have : NeBot l := hν
  have hI : Tendsto I l (𝓝 (I ν)) := cont.continuousAt.mono_left inf_le_left
  have he : ∀ᶠ μ in Filter.map m atTop, I μ = c := eventually_map.mpr h
  have he' : I =ᶠ[l] fun _ => c := he.filter_mono inf_le_right
  exact tendsto_nhds_unique (hI.congr' he') tendsto_const_nhds

lemma couple (P : Policy g) (hg : TailLaw g) (he : TailLaw e) (h : P.good e)
    (eq : advance g e = e) :
    ∃ ν : ProbabilityMeasure OrderedPath, ∀ t w,
      (∫ z, block lower t w z ∂(ν : Measure OrderedPath)) = renewal g e w ∧
      (∫ z, block upper t w z ∂(ν : Measure OrderedPath)) = coin (1-P.δ) w := by
  choose m hm using fun n : ℕ => P.realize hg he h (2*n+1) (-(n : ℤ))
  obtain ⟨ν, hν⟩ := exists_clusterPt_of_compactSpace (Filter.map m atTop)
  refine ⟨ν, fun t w => ?_⟩
  have fit : ∀ᶠ n : ℕ in atTop,
      ∃ k : ℕ, -(n : ℤ) + k = t ∧ k + w.length ≤ 2*n+1 := by
    filter_upwards [eventually_ge_atTop (t.natAbs + w.length)] with n hn
    exact ⟨(t+n).toNat, by omega, by omega⟩
  constructor
  · apply transfer hν
    filter_upwards [fit] with n hn
    obtain ⟨k, ht, hw⟩ := hn
    rw [hm n _ (continuous_block _ _ _), P.lower_window k _ _ _ _ _ _ ht hw,
      Function.iterate_fixed eq]
  · apply transfer hν
    filter_upwards [fit] with n hn
    obtain ⟨k, ht, hw⟩ := hn
    rw [hm n _ (continuous_block _ _ _), P.upper_window k _ _ _ _ h _ ht hw]

def decode (z : OrderedPath) : PairPath := fun i => (lower (z i), upper (z i))

lemma decode_meas : Measurable decode := by
  apply measurable_pi_lambda
  intro i
  exact (measurable_of_countable (fun a => (lower a, upper a))).comp (measurable_pi_apply i)

def joint (ν : ProbabilityMeasure OrderedPath) : ProbabilityMeasure PairPath :=
  ν.map decode_meas.aemeasurable

lemma joint_order (ν : ProbabilityMeasure OrderedPath) :
    ∀ᵐ z ∂(joint ν : Measure PairPath), ∀ i : ℤ, (z i).1 ≤ (z i).2 := by
  apply ae_all_iff.mpr
  intro i
  have hs : MeasurableSet {z : PairPath | (z i).1 ≤ (z i).2} :=
    (show Measurable (fun z : PairPath => z i) from measurable_pi_apply i)
      (Set.to_countable {a : Bool × Bool | a.1 ≤ a.2}).measurableSet
  apply (ae_map_iff decode_meas.aemeasurable hs).mpr
  apply Eventually.of_forall
  intro z
  change lower (z i) ≤ upper (z i)
  exact (show ∀ a : Fin 3, lower a ≤ upper a by decide) _

lemma joint_word (ν : ProbabilityMeasure OrderedPath) (π : Bool × Bool → Bool)
    (t : ℤ) (w : List Bool) :
    (∫ z, block π t w z ∂(joint ν : Measure PairPath)) =
      ∫ z, block (fun a => π (lower a, upper a)) t w z ∂(ν : Measure OrderedPath) := by
  rw [joint, ProbabilityMeasure.toMeasure_map,
    integral_map decode_meas.aemeasurable (continuous_block π t w).aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change block π t w (decode z) = block (fun a => π (lower a, upper a)) t w z
  induction w generalizing t with
  | nil => rfl
  | cons b w ih =>
    rw [block, block, ih]
    rfl

lemma adjacent (ν : ProbabilityMeasure PairPath)
    (ho : ∀ᵐ z ∂(ν : Measure PairPath), ∀ i : ℤ, (z i).1 ≤ (z i).2) :
    (∫ z, block Prod.snd 0 [false,false] z ∂(ν : Measure PairPath)) ≤
    (∫ z, block Prod.fst 0 [false,false] z ∂(ν : Measure PairPath)) := by
  refine integral_mono_ae
    ((continuous_block _ _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((continuous_block _ _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ?_
  filter_upwards [ho] with z hz
  have one (i : ℤ) : (if (z i).2 = false then (1 : ℝ) else 0) ≤
      (if (z i).1 = false then 1 else 0) := by
    have h := hz i
    generalize (z i).1 = a, (z i).2 = b at *
    cases a <;> cases b <;> norm_num
    exact False.elim ((by decide : ¬ true ≤ false) h)
  simp only [block, zero_add, mul_one]
  exact mul_le_mul (one 0) (one 1) (by split <;> norm_num) (by split <;> norm_num)

end
end Thinning

open Thinning

theorem OMA.solution : type_of% @OMA.S_mo_65931_c2.main := by
  intro α β ha ha' hb hb' μ hμ
  obtain ⟨g, e, hg, hg1, hgt, he, eq, words⟩ := hμ
  constructor
  · rintro ⟨p, _, hp, ν, ho, law⟩
    have h := adjacent ν ho
    obtain ⟨hx, hy⟩ := law 0 [false,false]
    rw [hy, hx, words, coin, coin, coin, renewal, renewal, renewal, hg.1, hg1] at h
    by_contra! h0
    have ha0 := le_antisymm h0 ha
    rw [ha0] at h
    nlinarith [sq_pos_of_pos (sub_pos.mpr hp)]
  · intro hp
    have fixed : advance g e = e := funext eq
    obtain ⟨P, hP⟩ := make_policy hp ha' hb hb' hg hg1 hgt he fixed
    obtain ⟨ν, hν⟩ := couple P hg he hP fixed
    refine ⟨1-P.δ, sub_nonneg.mpr P.lt.le, sub_lt_self _ P.pos, joint ν, joint_order ν, fun t w => ?_⟩
    rw [words, joint_word, joint_word]
    exact hν t w
