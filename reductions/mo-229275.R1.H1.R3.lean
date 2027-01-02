import OMAReductions.R_mo_229275_R1

-- Reduction mo-229275.R1.H1.R3 of step mo-229275.R1.H1
-- Credit: @MonMothma1ABY

/-!
Prime-window moments from dyadic thinning

Credit to @jarrettbranch for the statement and @UlteriorAI for the parent
reduction. The indexed-spacing viewpoint also appears in the reduction by
@connoranderson on this step. Here the distributional inputs are a next-gap upper
bound and a comparison of bounded tests. Neither prescribes a spacing law.

For a count C, let F(t) average (1-t)^C. Along a common ultrafilter refining atTop,
the first moment gives F(t) ≥ 1-wt, while the gap estimate gives F(1) ≤ exp(-w).
The comparison F(t/2)^2 ≤ F(t) on the dyadic chain forces F(t) = exp(-wt)
there. Finite Taylor bounds then recover each coefficient. A block of
successive prime indices transfers crude moment bounds at width log p to
every fixed multiple, including the cost of shifting the starting index.

For the size of the fourth input see Bazzanella, Languasco and Zaccagnini,
Prime numbers in logarithmic intervals, Corollary 1 (https://arxiv.org/abs/0809.2967).
At X equal to the last prime anchor, replacing log p by log X only widens the
windows. That sieve bound is motivation for H4, which is an explicit hypothesis.
-/

namespace OMA.R_mo_229275_R1_H1_R3

open Filter Finset Real
open scoped Topology

/-- Only an upper estimate for the number of ordered pairs is needed. -/
def H1 : Prop :=
  let p := Nat.nth Nat.Prime
  let C (k : ℕ) (w : ℝ) := ((Icc (p k) (p k + ⌊w * log (p k)⌋₊)).filter
    (fun q => Nat.Prime q ∧ q ≠ p k)).card
  ∀ w : ℝ, 0 < w → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, (∑ k ∈ Icc 1 n, (C k w : ℝ)) / n ≤ w + ε

/-- A one-sided bound for a single gap, the event that the whole window is empty. -/
def H2 : Prop :=
  let p := Nat.nth Nat.Prime
  ∀ w : ℝ, 0 < w → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (((Icc 1 n).filter (fun k => p k + ⌊w * log (p k)⌋₊ < p (k+1))).card : ℝ) / n ≤
      exp (-w) + ε

/-- Give each successor one of two mutually exclusive colours with probability
t each and leave it uncoloured otherwise. The two colour-absence indicators
have asymptotically nonnegative covariance at dyadic probabilities. -/
def H3 : Prop :=
  let p := Nat.nth Nat.Prime
  let C (k : ℕ) (w : ℝ) := ((Icc (p k) (p k + ⌊w * log (p k)⌋₊)).filter
    (fun q => Nat.Prime q ∧ q ≠ p k)).card
  let F (w : ℝ) (r n : ℕ) := (∑ k ∈ Icc 1 n, (1-(1/2 : ℝ)^r)^(C k w)) / n
  ∀ w : ℝ, 0 < w → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, F w (r+1) n ^ 2 ≤ F w r n + ε

/-- Crude power bounds at just the unit scale. The constants may depend
arbitrarily on the order. -/
def H4 : Prop :=
  let p := Nat.nth Nat.Prime
  let D (k : ℕ) := ((Icc (p k) (p k + ⌊log (p k)⌋₊)).filter
    (fun q => Nat.Prime q ∧ q ≠ p k)).card
  ∀ r : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ,
    (∑ k ∈ Icc 1 n, ((D k : ℝ)+1)^r) ≤ A * n

lemma compact_mean {u : Ultrafilter ℕ} {f : ℕ → ℝ} {B : ℝ}
    (hb : ∀ᶠ n in (u : Filter ℕ), 0 ≤ f n ∧ f n ≤ B) :
    ∃ a : ℝ, Tendsto f (u : Filter ℕ) (𝓝 a) := by
  obtain ⟨a, -, ha⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := B)).ultrafilter_le_nhds (u.map f)
    (le_principal_iff.mpr hb)
  exact ⟨a, ha⟩

lemma tangent (c : ℕ) {t : ℝ} (ht : t ≤ 1) :
    1 - (c : ℝ) * t ≤ (1 - t) ^ c := by
  simpa [sub_eq_add_neg] using one_add_mul_le_pow (show (-2 : ℝ) ≤ -t by linarith) c

lemma single_error (c j : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |(1-t)^c - ∑ i ∈ range j, (-t)^i * (c.choose i : ℝ)| ≤
      t^j * (c.choose j : ℝ) := by
  induction c generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ j => simp [sum_range_succ', Nat.choose_zero_succ]
  | succ c ih =>
    cases j with
    | zero =>
      simp only [range_zero, sum_empty, sub_zero, pow_zero, Nat.choose_zero_right,
        Nat.cast_one, mul_one, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht') _)]
      exact pow_le_one₀ (sub_nonneg.mpr ht') (by linarith)
    | succ j =>
      let r (m : ℕ) := (1-t)^c - ∑ i ∈ range m, (-t)^i * (c.choose i : ℝ)
      have step : (1-t)^(c+1) - ∑ i ∈ range (j+1), (-t)^i * ((c+1).choose i : ℝ) =
          r (j+1) - t * r j := by
        dsimp only [r]
        simp only [sum_range_succ' _ (n := j), Nat.choose_succ_succ, Nat.cast_add,
          Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, pow_succ, mul_add,
          sum_add_distrib]
        simp_rw [show ∀ i, (-t)^i * -t * (c.choose i : ℝ) =
          -t * ((-t)^i * (c.choose i : ℝ)) from fun i => by ring, ← mul_sum]
        ring
      rw [step, Nat.choose_succ_succ, Nat.cast_add]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg ht]
      exact (add_le_add (ih (j+1)) (mul_le_mul_of_nonneg_left (ih j) ht)).trans
        (by rw [pow_succ, Nat.succ_eq_add_one]; apply le_of_eq; ring)

lemma mean_error (C : ℕ → ℕ) (n j : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |(∑ k ∈ Icc 1 n, (1-t)^(C k)) / n -
        ∑ i ∈ range j, (-t)^i * ((∑ k ∈ Icc 1 n, ((C k).choose i : ℝ)) / n)| ≤
      t^j * ((∑ k ∈ Icc 1 n, ((C k).choose j : ℝ)) / n) := by
  simp_rw [← mul_div_assoc, ← sum_div, ← sub_div, mul_sum]
  rw [abs_div, Nat.abs_cast, sum_comm (s := range j), ← sum_sub_distrib]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => single_error (C k) j ht ht')

/-- A tangent at the small end and a bound at the other end make every
dyadic comparison an equality. -/
lemma dyadic_rigidity (w : ℝ) (f : ℕ → ℝ)
    (line : ∀ k, 1 - w * (1/2)^k ≤ f k)
    (endpoint : f 0 ≤ exp (-w))
    (step : ∀ k, f (k+1)^2 ≤ f k) :
    ∀ k, f k = exp (-w * (1/2)^k) := by
  have up (k : ℕ) : f k ≤ exp (-w * (1/2)^k) := by
    induction k with
    | zero => simpa using endpoint
    | succ k ih =>
      have h : f (k+1)^2 ≤ exp (-w * (1/2)^(k+1)) ^ 2 := by
        rw [sq (exp _), ← exp_add, pow_succ (1/2 : ℝ) k, show -w * ((1/2)^k * (1/2)) +
          -w * ((1/2)^k * (1/2)) = -w * (1/2)^k by ring]
        exact (step k).trans ih
      nlinarith [exp_pos (-w * (1/2)^(k+1))]
  have chain (k m : ℕ) : f (k+m) ^ (2^m) ≤ f k := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_mul]
      exact (pow_le_pow_left₀ (sq_nonneg _) (step (k+m)) _).trans ih
  intro k
  refine le_antisymm (up k) ?_
  have top : Tendsto (fun m : ℕ => (2 : ℕ)^m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have lim := (Real.tendsto_one_add_div_pow_exp (-w * (1/2)^k)).comp top
  have zero : Tendsto (fun m : ℕ => w * (1/2 : ℝ)^(k+m)) atTop (𝓝 0) := by
    simp only [pow_add, ← mul_assoc]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)).const_mul (w * (1/2)^k)
  apply le_of_tendsto lim
  filter_upwards [zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with m hm
  change (1 + -w * (1/2)^k / ((2^m : ℕ) : ℝ)) ^ (2^m) ≤ _
  have e : 1 + -w * (1/2)^k / ((2^m : ℕ) : ℝ) = 1 - w * (1/2)^(k+m) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat, pow_add, div_pow, one_pow]
    ring
  rw [e]
  exact (pow_le_pow_left₀ (sub_nonneg.mpr (le_of_lt hm)) (line (k+m)) _).trans (chain k m)

/-- Extract coefficients using only the values along the dyadic sequence. -/
lemma coefficients (w : ℝ) (a : ℕ → ℝ)
    (h : ∀ (k j : ℕ),
      |exp (-w * (1/2)^k) - ∑ i ∈ range j, (-((1/2)^k))^i * a i| ≤
        ((1/2)^k)^j * a j) (j : ℕ) : a j = w^j / j.factorial := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have small : Tendsto (fun k : ℕ => (1/2 : ℝ)^k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have scaled : Tendsto (fun k : ℕ => -w * (1/2 : ℝ)^k) atTop (𝓝 0) := by
      simpa using small.const_mul (-w)
    obtain ⟨B, _, hB⟩ := (Real.exp_sub_sum_range_isBigO_pow (j+1)).exists_pos
    have upper : |a j - w^j / j.factorial| ≤ 0 := by
      have lim : Tendsto (fun k : ℕ => (1/2 : ℝ)^k * (a (j+1) + B * |w|^(j+1))) atTop
          (𝓝 0) := by simpa using small.mul_const (a (j+1) + B * |w|^(j+1))
      apply ge_of_tendsto lim
      filter_upwards [scaled.eventually hB.bound] with k hk
      let t : ℝ := (1/2)^k
      have ht : 0 < t := by unfold t; positivity
      have b : |exp (-w*t) - ∑ i ∈ range (j+1), (-w*t)^i / (i.factorial : ℝ)| ≤
          B * (|w| * t)^(j+1) := by
        simpa only [Real.norm_eq_abs, abs_pow, abs_mul, abs_neg, abs_of_pos ht, t] using hk
      let P := ∑ i ∈ range (j+1), (-t)^i * a i
      let Q := ∑ i ∈ range (j+1), (-w*t)^i / (i.factorial : ℝ)
      have diff : P - Q = (-t)^j * (a j - w^j / j.factorial) := by
        have same : (∑ i ∈ range j, (-t)^i * a i) =
            ∑ i ∈ range j, (-w*t)^i / (i.factorial : ℝ) := by
          refine sum_congr rfl fun i hi => ?_
          rw [ih i (mem_range.mp hi), show -w*t = -t*w by ring, mul_pow]
          ring
        unfold P Q
        rw [sum_range_succ, sum_range_succ, same, show (-w*t)^j = (-t)^j*w^j by
          rw [← mul_pow]; ring]
        ring
      have est : |P - Q| ≤ t^(j+1) * a (j+1) + B * (|w| * t)^(j+1) := by
        refine (abs_sub_le P (exp (-w*t)) Q).trans (add_le_add ?_ b)
        rw [abs_sub_comm]
        exact h k (j+1)
      rw [diff, abs_mul, abs_pow, abs_neg, abs_of_pos ht] at est
      apply le_of_mul_le_mul_left _ (pow_pos ht j)
      exact est.trans (by rw [mul_pow, pow_succ t]; apply le_of_eq; dsimp only [t]; ring)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp upper)

lemma limit_upper {l : Filter ℕ} [l.NeBot] {f g : ℕ → ℝ} {a b : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, f n ≤ g n + ε) : a ≤ b := by
  apply le_of_forall_pos_le_add
  intro ε hε
  exact le_of_tendsto_of_tendsto hf (hg.add_const ε) (h ε hε)

lemma bounds_F (C : ℕ → ℕ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ (∑ k ∈ Icc 1 n, (1-t)^(C k)) / n ∧
    (∑ k ∈ Icc 1 n, (1-t)^(C k)) / n ≤ 1 := by
  refine ⟨div_nonneg (sum_nonneg fun i _ => pow_nonneg (sub_nonneg.mpr ht') _)
    (Nat.cast_nonneg _), ?_⟩
  by_cases hn : n = 0
  · simp [hn]
  rw [div_le_iff₀ (by positivity : 0 < (n : ℝ))]
  calc
    _ ≤ ∑ _k ∈ Icc 1 n, (1 : ℝ) := sum_le_sum fun k _ =>
      pow_le_one₀ (sub_nonneg.mpr ht') (by linarith)
    _ = _ := by simp [Nat.card_Icc]

lemma mean_tangent (C : ℕ → ℕ) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht' : t ≤ 1) :
    1 - ((∑ k ∈ Icc 1 n, (C k : ℝ)) / n) * t ≤ (∑ k ∈ Icc 1 n, (1-t)^(C k)) / n := by
  have h : (∑ k ∈ Icc 1 n, (1 - (C k : ℝ) * t)) ≤ ∑ k ∈ Icc 1 n, (1-t)^(C k) :=
    sum_le_sum fun k _ => tangent (C k) ht'
  have r := div_le_div_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n)
  rw [sum_sub_distrib, ← sum_mul, sub_div, mul_div_right_comm] at r
  simpa [Nat.card_Icc, hn.ne'] using r

/-- The transfer works for an arbitrary sequence of finite counts. Take
all limits along the same ultrafilter so no exchange of limits is needed. -/
lemma moment_transfer (w : ℝ) (C : ℕ → ℕ) :
    let M (j n : ℕ) := (∑ k ∈ Icc 1 n, ((C k).choose j : ℝ)) / n
    let F (r n : ℕ) := (∑ k ∈ Icc 1 n, (1-(1/2 : ℝ)^r)^(C k)) / n
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (∑ k ∈ Icc 1 n, (C k : ℝ)) / n ≤ w + ε) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, F 0 n ≤ exp (-w) + ε) →
    (∀ r : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, F (r+1) n ^ 2 ≤ F r n + ε) →
    (∀ j : ℕ, ∃ B : ℝ, ∀ᶠ n in atTop, M j n ≤ B) →
    ∀ j : ℕ, Tendsto (M j) atTop (𝓝 (w^j / j.factorial)) := by
  intro M F hm hv hd hb j
  refine (Filter.tendsto_iff_ultrafilter _ _ _).mpr ?_
  intro u hu
  let l := (u : Filter ℕ)
  have hM (i : ℕ) : ∃ x : ℝ, Tendsto (M i) l (𝓝 x) := by
    obtain ⟨B, hB⟩ := hb i
    apply compact_mean (B := B)
    filter_upwards [hB.filter_mono hu] with n hn
    exact ⟨by unfold M; positivity, hn⟩
  choose a ha using hM
  have hF (r : ℕ) : ∃ x : ℝ, Tendsto (F r) l (𝓝 x) := by
    apply compact_mean (B := 1)
    exact Eventually.of_forall fun n =>
      bounds_F C n (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  choose f hf using hF
  have mean : Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 n, (C k : ℝ)) / n) l (𝓝 (a 1)) := by
    simpa [M] using ha 1
  have one : a 1 ≤ w :=
    limit_upper mean tendsto_const_nhds fun ε hε => (hm ε hε).filter_mono hu
  have line (r : ℕ) : 1 - w * (1/2)^r ≤ f r := by
    refine (sub_le_sub_left (mul_le_mul_of_nonneg_right one (by positivity : 0 ≤ (1/2 : ℝ)^r)) 1).trans ?_
    apply le_of_tendsto_of_tendsto (tendsto_const_nhds.sub (mean.mul_const _)) (hf r)
    filter_upwards [(eventually_gt_atTop (0 : ℕ)).filter_mono hu] with n hn
    exact mean_tangent C hn (pow_le_one₀ (by norm_num) (by norm_num))
  have ep : f 0 ≤ exp (-w) :=
    limit_upper (hf 0) tendsto_const_nhds fun ε hε => (hv ε hε).filter_mono hu
  have cmp (r : ℕ) : f (r+1)^2 ≤ f r :=
    limit_upper ((hf (r+1)).pow 2) (hf r) fun ε hε => (hd r ε hε).filter_mono hu
  have eq := dyadic_rigidity w f line ep cmp
  suffices a j = w^j / j.factorial by rw [← this]; exact ha j
  apply coefficients
  intro r m
  rw [← eq r]
  let t : ℝ := (1/2)^r
  have poly := tendsto_finsetSum (range m) (fun i _ => (ha i).const_mul ((-t)^i))
  apply le_of_tendsto_of_tendsto (((hf r).sub poly).abs) ((ha m).const_mul (t^m))
  exact Eventually.of_forall fun n => mean_error C n m (t := t) (by unfold t; positivity)
    (pow_le_one₀ (by norm_num) (by norm_num))

/-- Count the images of a consecutive block of indices. -/
lemma block_count (k h m : ℕ) :
    let p := Nat.nth Nat.Prime
    m ≤ ((Icc (p k) (p k + h)).filter (fun q => Nat.Prime q ∧ q ≠ p k)).card ↔
      p (k+m) ≤ p k + h := by
  intro p
  let T := (Icc (p k) (p k+h)).filter (fun q => Nat.Prime q ∧ q ≠ p k)
  have mono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  constructor
  · intro hm
    by_contra! hlt
    have sub : T ⊆ (Ioo k (k+m)).image p := by
      intro q hq
      obtain ⟨bounds, hp, hn⟩ := mem_filter.mp hq
      obtain ⟨i, rfl⟩ : ∃ i, p i = q := Nat.subset_range_nth (p := Nat.Prime) hp
      obtain ⟨l, u⟩ := mem_Icc.mp bounds
      exact mem_image.mpr ⟨i, mem_Ioo.mpr ⟨mono.lt_iff_lt.mp (lt_of_le_of_ne l hn.symm),
        mono.lt_iff_lt.mp (u.trans_lt hlt)⟩, rfl⟩
    have bad := hm.trans ((card_le_card sub).trans card_image_le)
    rw [Nat.card_Ioo] at bad
    have : m ≠ 0 := by rintro rfl; simp at hlt
    omega
  · intro hm
    have sub : (Ioc k (k+m)).image p ⊆ T := by
      intro q hq
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hq
      obtain ⟨l,u⟩ := mem_Ioc.mp hi
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mono l).le, (mono.monotone u).trans hm⟩,
        Nat.prime_nth_prime i, (mono l).ne'⟩
    have good := card_le_card sub
    rw [card_image_of_injective _ mono.injective, Nat.card_Ioc] at good
    simpa [T] using good

/-- Among B consecutive groups of m successors fitting in a B-log window,
one group fits in a unit-log window at its own starting prime. -/
lemma short_group (k B m : ℕ) (hB : 0 < B) (w : ℝ) (hw : w ≤ B) :
    let p := Nat.nth Nat.Prime
    let T (i h : ℕ) := ((Icc (p i) (p i + h)).filter (fun q => Nat.Prime q ∧ q ≠ p i)).card
    B*m ≤ T k ⌊w * log (p k)⌋₊ →
      ∃ i ∈ range B, m ≤ T (k+i*m) ⌊log (p (k+i*m))⌋₊ := by
  intro p T count
  have mono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have pk : 1 < (p k : ℝ) := by exact_mod_cast (Nat.prime_nth_prime k).one_lt
  have upper : (p (k+B*m) : ℝ) ≤ (p k : ℝ) + B * log (p k) := by
    have h : p (k+B*m) ≤ p k + ⌊(B : ℝ)*log (p k)⌋₊ :=
      ((block_count k _ _).mp count).trans
        (Nat.add_le_add_left (Nat.floor_mono (mul_le_mul_of_nonneg_right hw (log_pos pk).le)) _)
    refine (Nat.cast_le (α := ℝ) |>.mpr h).trans ?_
    rw [Nat.cast_add]
    exact add_le_add le_rfl (Nat.floor_le (mul_nonneg (by positivity) (log_pos pk).le))
  by_contra! fail
  have jump (i : ℕ) (hi : i < B) :
      (p (k+i*m) : ℝ) + log (p k) < p (k+(i+1)*m) := by
    have lt : p (k+i*m) + ⌊log (p (k+i*m))⌋₊ < p (k+i*m+m) :=
      lt_of_not_ge (fun e => (fail i (mem_range.mpr hi)).not_ge
        ((block_count (k+i*m) _ m).mpr e))
    have l : log (p k) ≤ log (p (k+i*m)) :=
      log_le_log (by linarith) (by exact_mod_cast mono.monotone (Nat.le_add_right k (i*m)))
    rw [add_mul, one_mul, ← add_assoc]
    calc
      _ < (p (k+i*m) : ℝ) + (⌊log (p (k+i*m))⌋₊ + 1 : ℝ) :=
        add_lt_add_right (l.trans_lt (Nat.lt_floor_add_one _)) _
      _ ≤ _ := by exact_mod_cast (show p (k+i*m) + (⌊log (p (k+i*m))⌋₊ + 1) ≤ p (k+i*m+m) by omega)
  have lower (i : ℕ) (hi : i ≤ B) :
      (p k : ℝ) + i * log (p k) ≤ (p (k+i*m) : ℝ) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have prev := ih (by omega)
      have h := jump i hi
      push_cast
      linarith
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hB.ne'
  have hj := jump b (by omega)
  have lo := lower b (by omega)
  push_cast at upper
  linarith

/-- Charge each long window to a short group. The extra three powers
cover the shift of the anchor and a summable square denominator. -/
lemma charge_groups (C D : ℕ → ℕ) (B : ℕ) (hB : 0 < B)
    (group : ∀ k m, B*m ≤ C k → ∃ i ∈ range B, m ≤ D (k+i*m))
    (j : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (bound : ∀ n : ℕ, (∑ k ∈ Icc 1 n, ((D k : ℝ)+1)^(j+3)) ≤ A * n) :
    ∃ R : ℝ, ∀ᶠ n : ℕ in atTop, (∑ k ∈ Icc 1 n, ((C k).choose j : ℝ)) / n ≤ R := by
  let Z (m : ℕ) := 1 / ((m : ℝ)+1)^2
  have sm : Summable Z := by
    have s := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ)))
    simpa [Z] using s
  let K := (B : ℝ)^j * B * A * B
  refine ⟨K * ∑' m, Z m, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  let S := (Icc 1 n).image fun k => C k / B
  let W (k : ℕ) := ((D k : ℝ) + 1)^(j+3)
  let cost (k m : ℕ) := (B : ℝ)^j / ((m : ℝ)+1)^3 * ∑ i ∈ range B, W (k+i*m)
  have small (k : ℕ) (hk : k ∈ Icc 1 n) :
      ((C k).choose j : ℝ) ≤ ∑ m ∈ S, cost k m := by
    let m := C k / B
    obtain ⟨i, hi, hit⟩ := group k m (Nat.mul_div_le (C k) B)
    have mem : m ∈ S := mem_image_of_mem _ hk
    refine le_trans ?_ (single_le_sum (f := cost k) (fun a _ => by unfold cost W; positivity) mem)
    have u : (C k : ℝ) ≤ B * ((m : ℝ)+1) := by
      exact_mod_cast (Nat.lt_mul_div_succ (C k) hB).le
    calc
      _ ≤ (C k : ℝ)^j := by exact_mod_cast Nat.choose_le_pow (C k) j
      _ ≤ ((B : ℝ) * (m+1 : ℝ))^j := pow_le_pow_left₀ (by positivity) u _
      _ = (B : ℝ)^j / ((m : ℝ)+1)^3 * ((m : ℝ)+1)^(j+3) := by
        rw [mul_pow, pow_add]
        field_simp
      _ ≤ cost k m := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine le_trans ?_ (single_le_sum (f := fun a => W (k+a*m))
          (fun a _ => by unfold W; positivity) hi)
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hit 1) _
  have shift (m i : ℕ) (hi : i ∈ range B) :
      (∑ k ∈ Icc 1 n, W (k+i*m)) ≤ A * (B * n * ((m : ℝ)+1)) := by
    let g := fun k : ℕ => k+i*m
    have sub : (Icc 1 n).image g ⊆ Icc 1 (B*n*(m+1)) := by
      intro a ha
      obtain ⟨k, hk, rfl⟩ := mem_image.mp ha
      obtain ⟨l, u⟩ := mem_Icc.mp hk
      have hb : n ≤ B*n := Nat.le_mul_of_pos_left n hB
      have hib : i ≤ B*n := (mem_range.mp hi).le.trans (Nat.le_mul_of_pos_right B hn)
      refine mem_Icc.mpr ⟨l.trans (Nat.le_add_right _ _), ?_⟩
      rw [Nat.mul_add, mul_one, add_comm (B*n*m)]
      exact Nat.add_le_add (u.trans hb) (Nat.mul_le_mul_right m hib)
    calc
      _ = ∑ k ∈ (Icc 1 n).image g, W k := by
        rw [sum_image (by intro a _ b _ e; exact Nat.add_right_cancel e : Set.InjOn g ↑(Icc 1 n))]
      _ ≤ ∑ k ∈ Icc 1 (B*n*(m+1)), W k :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by unfold W; positivity)
      _ ≤ _ := by simpa [W] using bound (B*n*(m+1))
  have cap (m : ℕ) : (∑ k ∈ Icc 1 n, cost k m) ≤ K * n * Z m := by
    simp only [cost, ← mul_sum]
    rw [sum_comm]
    calc
      _ ≤ (B : ℝ)^j / ((m : ℝ)+1)^3 *
          ∑ _i ∈ range B, A * (B * n * ((m : ℝ)+1)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum (shift m)) (by positivity)
      _ = _ := by
        rw [sum_const, card_range, nsmul_eq_mul]
        unfold K Z
        field_simp
  rw [div_le_iff₀ (by positivity : 0 < (n : ℝ))]
  refine (sum_le_sum small).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun m _ => cap m).trans ?_
  rw [← mul_sum, mul_right_comm K (∑' m, Z m) (n : ℝ)]
  exact mul_le_mul_of_nonneg_left (sm.sum_le_tsum S (fun _ _ => by unfold Z; positivity))
    (show 0 ≤ K * (n : ℝ) by unfold K; positivity)

lemma zero_power (k h : ℕ) :
    let p := Nat.nth Nat.Prime
    (0 : ℝ)^((Icc (p k) (p k + h)).filter (fun q => Nat.Prime q ∧ q ≠ p k)).card =
      if p k + h < p (k+1) then 1 else 0 := by
  intro p
  let T := ((Icc (p k) (p k + h)).filter (fun q => Nat.Prime q ∧ q ≠ p k)).card
  have hT : 1 ≤ T ↔ p (k+1) ≤ p k + h := block_count k h 1
  split
  next lt =>
    have z : T = 0 := by omega
    change (0 : ℝ)^T = 1
    rw [z, pow_zero]
  next ge => exact zero_pow (show T ≠ 0 by omega)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_229275_R1.H1 := by
  intro h₁ h₂ h₃ h₄
  unfold OMA.R_mo_229275_R1.H1
  intro p C w hw j
  simp only [C, zero_mul, Nat.floor_zero, Nat.sub_zero]
  rcases hw.eq_or_lt with rfl | hw
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    cases j <;> simp [Nat.card_Icc, hn.ne', filter_singleton, Nat.choose_zero_succ]
  let D (k : ℕ) (x : ℝ) := ((Icc (p k) (p k + ⌊x * log (p k)⌋₊)).filter
    (fun q => Nat.Prime q ∧ q ≠ p k)).card
  refine moment_transfer w (fun k => D k w) (h₁ w hw) ?_ (h₃ w hw) ?_ j
  · intro ε hε
    filter_upwards [h₂ w hw ε hε] with n hn
    simp only [D, pow_zero, sub_self, p, zero_power, sum_boole]
    exact hn
  · intro j
    obtain ⟨B,hB⟩ := exists_nat_gt w
    have pos : 0 < B := by exact_mod_cast hw.trans hB
    obtain ⟨A, hA, hb⟩ := h₄ (j+3)
    exact charge_groups (fun k => D k w) (fun k => D k 1) B pos
      (fun k m => by simpa only [D, p, one_mul] using short_group k B m pos w hB.le)
      j A hA (by simpa only [D, p, one_mul] using hb)

end OMA.R_mo_229275_R1_H1_R3
