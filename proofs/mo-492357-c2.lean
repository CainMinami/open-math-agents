import OMAStatements.S_mo_492357_c2

/-!
借鉴 Gurel-Gurevich、Peres 和 Zeitouni 的受控随机游走思路。
这里直接构造一个无限时域的次鞅，用两个二次函数给出每轮的下界。
所有检验时刻使用同一个阈值。
-/

open MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace Walk492357

abbrev Ω := ℕ → Bool
abbrev coin := (PMF.uniformOfFintype Bool).toMeasure
abbrev μ : Measure Ω := Measure.infinitePi (fun _ : ℕ => coin)

def sign (b : Bool) : ℝ := if b then 1 else -1
def ξ (n : ℕ) (ω : Ω) := sign (ω n)

lemma sign_meas : Measurable sign := measurable_of_countable sign

lemma ξ_meas (n : ℕ) : StronglyMeasurable (ξ n) :=
  (sign_meas.comp (measurable_pi_apply n)).stronglyMeasurable

def F := Filtration.natural ξ ξ_meas

lemma ξ_cases (n : ℕ) (ω : Ω) : ξ n ω = 1 ∨ ξ n ω = -1 := by
  simp only [ξ, sign]
  split <;> simp

lemma ξ_bound (n : ℕ) : ∀ᵐ ω ∂μ, ‖ξ n ω‖ ≤ (1 : ℝ) := by
  apply ae_of_all
  intro ω
  rcases ξ_cases n ω with h | h <;> simp [h]

lemma ξ_zero (n : ℕ) : μ[ξ (n+1) | F n] =ᵐ[μ] fun _ => (0 : ℝ) := by
  have hind : iIndepFun ξ μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ => coin) (X := fun _ => sign) (fun _ => sign_meas)
  have hz : (∫ ω, ξ (n+1) ω ∂μ) = 0 := by
    change (∫ ω, sign (ω (n+1)) ∂μ) = 0
    rw [← integral_map (measurable_pi_apply (n+1)).aemeasurable
      sign_meas.aestronglyMeasurable, Measure.infinitePi_map_eval, PMF.integral_eq_sum]
    simp [sign, PMF.uniformOfFintype_apply]
  have he := hind.condExp_natural_ae_eq_of_lt ξ_meas (Nat.lt_succ_self n)
  rw [hz] at he
  exact he

lemma average (n : ℕ) (f g : Ω → ℝ)
    (mf : Measurable[F n] f) (mg : Measurable[F n] g)
    (hf : Integrable f μ) (hg : Integrable g μ) :
    μ[(fun ω => if ξ (n+1) ω = 1 then f ω else g ω) | F n] =ᵐ[μ]
      fun ω => (f ω + g ω) / 2 := by
  let a := fun ω => (f ω + g ω) / 2
  let b := fun ω => (f ω - g ω) / 2
  have ha : Integrable a μ := (hf.add hg).div_const 2
  have hb : Integrable b μ := (hf.sub hg).div_const 2
  have ma : StronglyMeasurable[F n] a := ((mf.add mg).div_const 2).stronglyMeasurable
  have mb : StronglyMeasurable[F n] b := ((mf.sub mg).div_const 2).stronglyMeasurable
  have hc : Integrable (b * ξ (n+1)) μ :=
    hb.mul_bdd (ξ_meas _).aestronglyMeasurable (ξ_bound _)
  have hi : Integrable (ξ (n+1)) μ :=
    (integrable_const (1 : ℝ)).mono' (ξ_meas _).aestronglyMeasurable (ξ_bound _)
  have he : (fun ω => if ξ (n+1) ω = 1 then f ω else g ω) = a + b * ξ (n+1) := by
    funext ω
    rcases ξ_cases (n+1) ω with h | h <;> norm_num [h, a, b] <;> ring
  rw [he]
  refine (condExp_add ha hc (F n)).trans ?_
  rw [condExp_of_stronglyMeasurable (F.le n) ma ha]
  filter_upwards [condExp_mul_of_stronglyMeasurable_left mb hc hi, ξ_zero n] with ω he hz
  rw [Pi.add_apply, he, Pi.mul_apply, hz, mul_zero, add_zero]

/- 每一步先把中心抬到至少等于步长，再等概率向两侧移动。 -/
abbrev Rule := ℝ → Bool
abbrev Plan := ℕ → Rule

def d (p : Rule) (x : ℝ) : ℝ := if p x then 1 else 250
def mid (p : Rule) (x : ℝ) := max x (d p x)
def up (p : Rule) (x : ℝ) := mid p x + d p x
def down (p : Rule) (x : ℝ) := mid p x - d p x

lemma d_bounds (p : Rule) (x : ℝ) : 1 ≤ d p x ∧ d p x ≤ 250 := by
  unfold d
  split <;> norm_num

def X (p : Plan) : ℕ → Ω → ℝ
  | 0, _ => 0
  | n+1, ω => if ξ (n+1) ω = 1 then up (p n) (X p n ω) else down (p n) (X p n ω)

variable (p : Plan)

lemma X_step (n : ℕ) (ω : Ω) :
    X p (n+1) ω = mid (p n) (X p n ω) + d (p n) (X p n ω) * ξ (n+1) ω := by
  rw [X]
  rcases ξ_cases (n+1) ω with h | h <;> norm_num [h, up, down, sub_eq_add_neg]

lemma X_nn (n : ℕ) (ω : Ω) : 0 ≤ X p n ω := by
  cases n with
  | zero => simp [X]
  | succ n =>
    have hd := (d_bounds (p n) (X p n ω)).1
    have hm : d (p n) (X p n ω) ≤ mid (p n) (X p n ω) := le_max_right _ _
    rw [X]
    unfold up down
    split <;> linarith

lemma X_jump (n : ℕ) (ω : Ω) : |X p (n+1) ω - X p n ω| ≤ 500 := by
  have hd := d_bounds (p n) (X p n ω)
  have hx := X_nn p n ω
  rw [X, abs_le]
  unfold up down mid
  split <;> rw [max_def] <;> split <;> constructor <;> linarith

lemma X_bound (n : ℕ) (ω : Ω) : X p n ω ≤ 500 * (n : ℝ) := by
  induction n with
  | zero => simp [X]
  | succ n ih =>
    push_cast
    linarith [(abs_le.mp (X_jump p n ω)).2]

/- 有限次抛币后，状态的任意实函数都可测且可积。 -/
lemma good (n : ℕ) (h : ℝ → ℝ) :
    Measurable[F n] (fun ω => h (X p n ω)) ∧ Integrable (fun ω => h (X p n ω)) μ := by
  induction n generalizing h with
  | zero =>
    simp only [X]
    exact ⟨measurable_const, integrable_const _⟩
  | succ n ih =>
    have hu := ih (fun x => h (up (p n) x))
    have hl := ih (fun x => h (down (p n) x))
    have hm : StronglyMeasurable[F (n+1)] (ξ (n+1)) :=
      Filtration.stronglyAdapted_natural ξ_meas (n+1)
    have hs : MeasurableSet[F (n+1)] {ω | ξ (n+1) ω = 1} :=
      measurableSet_eq_fun hm.measurable measurable_const
    simp only [X, apply_ite h]
    exact ⟨Measurable.ite hs (hu.1.mono (F.mono (Nat.le_succ n)) le_rfl)
      (hl.1.mono (F.mono (Nat.le_succ n)) le_rfl),
      Integrable.piecewise (s := {ω | ξ (n+1) ω = 1}) (F.le _ _ hs)
        hu.2.integrableOn hl.2.integrableOn⟩

lemma next_avg (n : ℕ) (h : ℝ → ℝ) :
    μ[(fun ω => h (X p (n+1) ω)) | F n] =ᵐ[μ] fun ω =>
      (h (up (p n) (X p n ω)) + h (down (p n) (X p n ω))) / 2 := by
  have hu := good p n (fun x => h (up (p n) x))
  have hl := good p n (fun x => h (down (p n) x))
  simp only [X, apply_ite h]
  exact average n _ _ hu.1 hl.1 hu.2 hl.2

lemma drift (n : ℕ) :
    μ[X p (n+1) | F n] =ᵐ[μ] fun ω => mid (p n) (X p n ω) := by
  refine (next_avg p n id).trans (ae_of_all μ fun ω => ?_)
  simp only [id, up, down]
  ring

lemma subm : Submartingale (X p) F μ := by
  refine submartingale_nat (fun i => (good p i id).1.stronglyMeasurable)
    (fun i => (good p i id).2) (fun i => ?_)
  filter_upwards [drift p i] with ω he
  rw [he]
  exact le_max_left _ _

lemma variance_bound (n : ℕ) :
    ∀ᵐ ω ∂μ, 1 ≤ condVar (F n) (X p (n+1) - X p n) μ ω := by
  let v := fun ω => d (p n) (X p n ω) ^ 2
  have hv := good p n (fun x => d (p n) x ^ 2)
  have he : ((X p (n+1) - X p n) - μ[X p (n+1) - X p n | F n]) ^ 2 =ᵐ[μ] v := by
    have hs := condExp_sub (good p (n+1) id).2 (good p n id).2 (F n)
    change μ[X p (n+1) - X p n | F n] =ᵐ[μ] μ[X p (n+1) | F n] - μ[X p n | F n] at hs
    have hx : μ[X p n | F n] = X p n :=
      condExp_of_stronglyMeasurable (F.le n) (subm p |>.stronglyAdapted n) (good p n id).2
    rw [hx] at hs
    filter_upwards [hs, drift p n] with ω h₁ h₂
    simp only [Pi.pow_apply, Pi.sub_apply, h₁, h₂, X_step, v]
    rcases ξ_cases (n+1) ω with h | h <;> rw [h] <;> ring
  have hc : μ[v | F n] = v :=
    condExp_of_stronglyMeasurable (F.le n) hv.1.stronglyMeasurable hv.2
  unfold condVar
  filter_upwards [condExp_congr_ae (m := F n) he] with ω hω
  rw [hω, hc]
  exact one_le_pow₀ (d_bounds _ _).1

/- 一轮持续 r² 步。慢步保持内侧的凹二次函数，快步利用外侧二次
函数的正曲率抵消时间项。在外侧函数为负的区间内将其截断。 -/
def inner (r t x : ℝ) := 92 * r^2 - 4 * x^2 + 8 * t
def outer (r t x : ℝ) := 90 * r^2 - r*x + x^2/500 - 100 * t
def cut (r t x : ℝ) := if x ≤ 200*r then outer r t x else 0
def V (r t x : ℝ) := max (max 0 (inner r t x)) (cut r t x)
def rule (r t : ℝ) : Rule := fun x => decide (cut r t x ≤ max 0 (inner r t x))

lemma V_nn (r t x : ℝ) : 0 ≤ V r t x :=
  le_trans (le_max_left _ _) (le_max_left _ _)

lemma V_inner (r t x : ℝ) : inner r t x ≤ V r t x :=
  le_trans (le_max_right _ _) (le_max_left _ _)

lemma outer_le {r t x : ℝ} (hx : 0 ≤ x) (h : x ≤ 250*r) :
    outer r t x ≤ 90*r^2 - r*x/2 - 100*t := by
  unfold outer
  linarith [mul_nonneg hx (sub_nonneg.mpr h)]

lemma V_outer {r t x : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hx : 0 ≤ x) (h : x ≤ 250*r) :
    outer r t x ≤ V r t x := by
  by_cases h' : x ≤ 200*r
  · exact le_trans (le_of_eq (if_pos h' : cut r t x = outer r t x).symm) (le_max_right _ _)
  refine le_trans ?_ (V_nn _ _ _)
  linarith [outer_le (t := t) hx h, mul_nonneg hr (sub_nonneg.mpr (not_le.mp h').le), sq_nonneg r]

lemma V_init {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) (h : x < 10*r) :
    80*r^2 ≤ V r 0 x := by
  refine le_trans ?_ (V_outer hr le_rfl hx (by linarith))
  unfold outer
  linarith [mul_le_mul_of_nonneg_left h.le hr, sq_nonneg x]

lemma V_end {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) :
    V r (r^2) x ≤ if x < 5*r then 100*r^2 else 0 := by
  have hc : cut r (r^2) x ≤ 0 := by
    unfold cut
    split
    · linarith [outer_le (r := r) (t := r^2) hx (by linarith), mul_nonneg hr hx, sq_nonneg r]
    · exact le_rfl
  unfold V
  split
  · have hn : 0 ≤ 100*r^2 := by positivity
    refine max_le (max_le hn ?_) (hc.trans hn)
    unfold inner
    linarith [sq_nonneg x, sq_nonneg r]
  · rename_i h
    refine max_le (max_le le_rfl ?_) hc
    unfold inner
    linarith [pow_le_pow_left₀ (show 0 ≤ 5*r by positivity) (not_lt.mp h) 2, sq_nonneg r]

lemma V_step {r t x : ℝ} (hr : 500 ≤ r) (ht : 0 ≤ t) (hx : 0 ≤ x) :
    V r t x ≤ (V r (t+1) (up (rule r t) x) + V r (t+1) (down (rule r t) x)) / 2 := by
  have hr0 : 0 ≤ r := by linarith
  by_cases hp : cut r t x ≤ max 0 (inner r t x)
  · have hd : d (rule r t) x = 1 := by simp [d, rule, hp]
    change max (max 0 (inner r t x)) (cut r t x) ≤ _
    rw [max_eq_left hp]
    refine max_le (by exact div_nonneg (add_nonneg (V_nn ..) (V_nn ..)) (by norm_num)) ?_
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (add_le_add (V_inner _ _ _) (V_inner _ _ _)) (by norm_num))
    unfold up down mid inner
    rw [hd, max_def]
    split
    · linarith [sq_nonneg x]
    · linarith
  · have hc := not_le.mp hp
    have hx' : x ≤ 200*r := by
      by_contra h
      exact hp (by rw [cut, if_neg h]; exact le_max_left _ _)
    have hl : 250 ≤ x := by
      by_contra! h
      rw [cut, if_pos hx'] at hc
      have hh := lt_of_le_of_lt (le_max_right _ _) hc
      unfold inner outer at hh
      linarith [pow_le_pow_left₀ hx (show x ≤ r/2 by linarith) 2, mul_nonneg hr0 hx, sq_nonneg r]
    have hd : d (rule r t) x = 250 := by simp [d, rule, hp]
    change max (max 0 (inner r t x)) (cut r t x) ≤ _
    rw [max_eq_right hc.le, cut, if_pos hx']
    unfold up down mid
    rw [hd, max_eq_left hl]
    have hu := V_outer (x := x+250) (t := t+1) hr0 (by linarith) (by linarith) (by linarith)
    have hl' := V_outer (x := x-250) (t := t+1) hr0 (by linarith) (by linarith) (by linarith)
    refine le_trans ?_ (div_le_div_of_nonneg_right (add_le_add hu hl') (by norm_num))
    unfold outer
    linarith

def mass (n : ℕ) (a : ℝ) := μ.real {ω | X p n ω < a}

lemma event_meas (n : ℕ) (a : ℝ) : MeasurableSet {ω | X p n ω < a} :=
  measurableSet_lt ((subm p).stronglyAdapted n |>.measurable.mono (F.le n) le_rfl)
    measurable_const

def value (n : ℕ) (r t : ℝ) := ∫ ω, V r t (X p n ω) ∂μ

lemma value_init (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    mass p n (10*r) * (80*r^2) ≤ value p n r 0 := by
  have hs := event_meas p n (10*r)
  unfold mass value
  rw [← smul_eq_mul, ← integral_indicator_const _ hs]
  refine integral_mono ((integrable_const _).indicator hs) (good p n (V r 0)).2 ?_
  intro ω
  rw [Set.indicator_apply]
  simp only [Set.mem_ofPred_eq]
  split
  · exact V_init hr (X_nn p n ω) ‹_›
  · exact V_nn ..

lemma value_end (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    value p n r (r^2) ≤ mass p n (5*r) * (100*r^2) := by
  have hs := event_meas p n (5*r)
  unfold mass value
  rw [← smul_eq_mul, ← integral_indicator_const _ hs]
  refine integral_mono (good p n (V r (r^2))).2 ((integrable_const _).indicator hs) ?_
  intro ω
  rw [Set.indicator_apply]
  simp only [Set.mem_ofPred_eq]
  exact V_end hr (X_nn p n ω)

lemma value_step (n : ℕ) {r t : ℝ} (hr : 500 ≤ r) (ht : 0 ≤ t)
    (hp : p n = rule r t) : value p n r t ≤ value p (n+1) r (t+1) := by
  unfold value
  rw [← integral_condExp (F.le n) (f := fun ω => V r (t+1) (X p (n+1) ω))]
  refine integral_mono_ae (good p n (V r t)).2 integrable_condExp ?_
  filter_upwards [next_avg p n (V r (t+1))] with ω he
  rw [he, hp]
  exact V_step hr ht (X_nn p n ω)

lemma block (b R : ℕ) (hR : 500 ≤ R)
    (hp : ∀ i : ℕ, i < R^2 → p (b+i) = rule R i) :
    (4/5 : ℝ) * mass p b (10*R) ≤ mass p (b+R^2) (5*R) := by
  have hr : (500 : ℝ) ≤ R := by exact_mod_cast hR
  have hr0 : 0 < (R : ℝ) := by linarith
  have inc (i : ℕ) (hi : i ≤ R^2) : value p b R 0 ≤ value p (b+i) R i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← Nat.add_assoc, Nat.cast_succ]
      exact (ih (by omega)).trans (value_step p (b+i) hr (Nat.cast_nonneg i) (hp i hi))
  have hi := inc _ le_rfl
  rw [Nat.cast_pow] at hi
  have h := (value_init p b hr0.le).trans (hi.trans (value_end p _ hr0.le))
  apply le_of_mul_le_mul_right _ (show 0 < 100 * (R : ℝ)^2 by positivity)
  linarith only [h]

/- 一次试验依次使用从大到小的二进制尺度。 -/
def radius (k : ℕ) := 500 * 2^k

lemma radius_ge (k : ℕ) : 500 ≤ radius k := by
  have := Nat.lt_two_pow_self (n := k)
  unfold radius
  omega

def duration : ℕ → ℕ
  | 0 => 0
  | k+1 => (radius k)^2 + duration k

def trial : ℕ → Plan
  | 0 => fun _ => rule 0 0
  | k+1 => fun i =>
      if i < (radius k)^2 then rule (radius k) i
      else trial k (i - (radius k)^2)

lemma trial_bound (k b : ℕ) (hp : ∀ i, i < duration k → p (b+i) = trial k i) :
    (4/5 : ℝ)^k * mass p b (2500*2^k) ≤ mass p (b + duration k) 2500 := by
  induction k generalizing b with
  | zero => simp [duration]
  | succ k ih =>
    have h₁ := block p b (radius k) (radius_ge k) (by
      intro i hi
      rw [hp i (by rw [duration]; omega)]
      simp only [trial, if_pos hi])
    have h₂ := ih (b + (radius k)^2) (by
      intro i hi
      rw [Nat.add_assoc, hp _ (by rw [duration]; omega)]
      simp only [trial, if_neg (Nat.not_lt.mpr (Nat.le_add_right ((radius k)^2) i)),
        Nat.add_sub_cancel_left])
    have he : (2500 : ℝ)*2^(k+1) = 10 * radius k := by
      unfold radius
      push_cast
      ring
    have he' : (2500 : ℝ)*2^k = 5 * radius k := by
      unfold radius
      push_cast
      ring
    rw [duration, ← Nat.add_assoc, he, pow_succ, mul_assoc]
    rw [he'] at h₂
    exact (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans h₂

/- 串接所有试验。开始时间越晚，第一次使用的半径就越大，
从而覆盖由有界跳跃给出的全部可能起点。 -/
def start : ℕ → ℕ
  | 0 => 0
  | m+1 => start m + duration (m + start m + 1)

def level (m : ℕ) := m + start m

lemma start_succ (m : ℕ) : start (m+1) = start m + duration (level m + 1) := by
  rw [start, level]

lemma increasing : StrictMono start := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  rw [start_succ, duration]
  have hr : 0 < radius (level m) := lt_of_lt_of_le (by decide) (radius_ge _)
  exact Nat.lt_add_of_pos_right (by positivity)

lemma later (n : ℕ) : ∃ m, n < start (m+1) :=
  ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (increasing.id_le _)⟩

def stage (n : ℕ) := Nat.find (later n)

def schedule : Plan := fun n => trial (level (stage n) + 1) (n - start (stage n))

lemma schedule_eq (m i : ℕ) (hi : i < duration (level m + 1)) :
    schedule (start m + i) = trial (level m + 1) i := by
  have he : stage (start m + i) = m := by
    unfold stage
    apply le_antisymm
    · apply Nat.find_min'
      rw [start_succ]
      omega
    · by_contra! h
      have ha := Nat.find_spec (later (start m + i))
      have hb := increasing.monotone (Nat.succ_le_of_lt h)
      exact (not_lt.mpr (Nat.le_add_right (start m) i)) (ha.trans_le hb)
  rw [schedule, he, Nat.add_sub_cancel_left]

lemma start_mass (m : ℕ) :
    mass schedule (start m) (2500*2^(level m + 1)) = 1 := by
  have h₁ : start m < 2 ^ (level m + 1) :=
    lt_trans (by unfold level; omega) (Nat.lt_two_pow_self (n := level m + 1))
  have h₂ : (start m : ℝ) < 2 ^ (level m + 1) := by exact_mod_cast h₁
  have hs : {ω | X schedule (start m) ω < 2500*2^(level m + 1)} = Set.univ := by
    refine Set.eq_univ_of_forall fun ω => ?_
    change X schedule (start m) ω < _
    linarith [X_bound schedule (start m) ω, Nat.cast_nonneg (α := ℝ) (start m)]
  rw [mass, hs, probReal_univ]

lemma end_mass (m : ℕ) :
    (4/5 : ℝ)^(level m + 1) ≤ mass schedule (start (m+1)) 2500 := by
  have h := trial_bound schedule (level m + 1) (start m) (schedule_eq m)
  rw [start_mass, mul_one, ← start_succ] at h
  exact h

lemma time_bound (m : ℕ) : (500 : ℝ) * 2^level m ≤ Real.sqrt (start (m+1)) := by
  have h : (radius (level m))^2 ≤ start (m+1) := by
    rw [start_succ, duration]
    omega
  apply Real.le_sqrt_of_sq_le
  unfold radius at h
  exact_mod_cast h

lemma large (m : ℕ) :
    400 * (8/5 : ℝ)^m ≤ mass schedule (start (m+1)) 2500 * Real.sqrt (start (m+1)) := by
  calc
    _ ≤ 400 * (8/5 : ℝ)^level m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))
        (by norm_num)
    _ = (4/5 : ℝ)^(level m+1) * (500 * 2^level m) := by
      rw [pow_succ, show (8/5 : ℝ) = 4/5 * 2 by norm_num, mul_pow]
      ring
    _ ≤ _ := mul_le_mul (end_mass m) (time_bound m) (by positivity) measureReal_nonneg

end Walk492357

open Walk492357

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492357_c2.main) := by
  intro claim
  obtain ⟨C, _, hC⟩ := claim μ F (X schedule) (subm schedule)
    (fun n => ae_of_all μ (X_nn schedule n))
    ⟨500, fun n => ae_of_all μ (X_jump schedule n)⟩
    ⟨1, by norm_num, variance_bound schedule⟩
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (C * 2500 / 400) (show (1 : ℝ) < 8/5 by norm_num)
  have hn : 0 < start (m+1) := lt_of_lt_of_le (Nat.succ_pos m) (increasing.id_le _)
  have h := (lt_div_iff₀ (by positivity : 0 < Real.sqrt (start (m+1)))).mp
    (hC _ hn 2500 (by norm_num))
  have hh := (large m).trans_lt h
  linarith

