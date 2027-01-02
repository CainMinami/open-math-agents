import OMAStatements.S_oeis_a072564_c2

-- Reduction oeis-a072564-c2.R1 of A072564: Numbers m such that the absolute values of the real and imaginary part of zeta(1/2 + m*i) are both < 1.
-- Credit: @Cameron-Lyons

/-!
## From small primes and local zero avoidance to A072564

This is a reduction. H1 is sign balance for a short prime sum. H2 and H3 concern
the typical size of zeta on shrinking disks and at a single shift to the right.
H4 asks that very small neighborhoods of the sampled points rarely contain a zero
on the positive side of the prime sum. In particular H4 still poses an arithmetic
spacing problem. None of H1 through H4 is asserted here.

The analytic implication uses the maximum modulus principle on an annulus,
harmonicity of log norm away from zeros, and Borel–Carathéodory. H1 and H2
alone imply infinitude. All four imply the specific limit 2.

The short prime sum and the split into two sides follow @Falcury's discussion
3411216 on https://lefttosolve.com/p/oeis-a072564-c2. The disk criterion is
a way to separate the obstruction discussed by @perturbedmuffin in 3418483.
-/

namespace OMA.R_oeis_a072564_c2_R1

open Filter Topology Metric Real OMA.S_oeis_a072564_c2

open Classical in
/-- Sign balance for a short sum over primes, outside a narrow transition interval. -/
def H1 : Prop :=
  let b : ℕ → ℕ := fun N => ⌈(log (log (log N))) ^ 2⌉₊ + 2
  let P : ℕ → ℕ → ℝ := fun N m =>
    ∑ q ∈ Nat.primesBelow (⌊(N : ℝ) ^ (1 / (log (log N)) ^ 6 : ℝ)⌋₊ + 1),
      cos (m * log q) / Real.sqrt q
  Tendsto (fun N => (Nat.count (fun m => 0 < m ∧ P N m < -(b N : ℝ)) N : ℝ) / N)
      atTop (𝓝 (1 / 2)) ∧
  Tendsto (fun N => (Nat.count (fun m => 12 * (b N : ℝ)^2 < P N m) N : ℝ) / N)
      atTop (𝓝 (1 / 2))

open Classical in
/-- An upper bound throughout a disk, outside a negligible exceptional set. -/
def H2 : Prop :=
  let b : ℕ → ℕ := fun N => ⌈(log (log (log N))) ^ 2⌉₊ + 2
  let P : ℕ → ℕ → ℝ := fun N m =>
    ∑ q ∈ Nat.primesBelow (⌊(N : ℝ) ^ (1 / (log (log N)) ^ 6 : ℝ)⌋₊ + 1),
      cos (m * log q) / Real.sqrt q
  let F : ℕ → ℕ → ℂ → ℂ := fun N m z =>
    riemannZeta ((1 / 2 : ℂ) + m * Complex.I +
      ((min (1 / 10) (Real.sqrt (b N) / |log N|) : ℝ) : ℂ) * z)
  Tendsto (fun N => (Nat.count (fun m => ¬ ∀ z : ℂ, ‖z‖ ≤ exp 1 →
      ‖F N m z‖ ≤ exp (P N m + b N)) N : ℝ) / N) atTop (𝓝 0)

open Classical in
/-- A lower bound at one point to the right of the critical line. -/
def H3 : Prop :=
  let b : ℕ → ℕ := fun N => ⌈(log (log (log N))) ^ 2⌉₊ + 2
  let P : ℕ → ℕ → ℝ := fun N m =>
    ∑ q ∈ Nat.primesBelow (⌊(N : ℝ) ^ (1 / (log (log N)) ^ 6 : ℝ)⌋₊ + 1),
      cos (m * log q) / Real.sqrt q
  let F : ℕ → ℕ → ℂ → ℂ := fun N m z =>
    riemannZeta ((1 / 2 : ℂ) + m * Complex.I +
      ((min (1 / 10) (Real.sqrt (b N) / |log N|) : ℝ) : ℂ) * z)
  Tendsto (fun N => (Nat.count (fun m => ‖F N m 1‖ < exp (P N m - b N)) N : ℝ) / N)
      atTop (𝓝 0)

open Classical in
/-- Only the positive side of the prime sum is tested for very close zeta zeros. -/
def H4 : Prop :=
  let b : ℕ → ℕ := fun N => ⌈(log (log (log N))) ^ 2⌉₊ + 2
  let P : ℕ → ℕ → ℝ := fun N m =>
    ∑ q ∈ Nat.primesBelow (⌊(N : ℝ) ^ (1 / (log (log N)) ^ 6 : ℝ)⌋₊ + 1),
      cos (m * log q) / Real.sqrt q
  let F : ℕ → ℕ → ℂ → ℂ := fun N m z =>
    riemannZeta ((1 / 2 : ℂ) + m * Complex.I +
      ((min (1 / 10) (Real.sqrt (b N) / |log N|) : ℝ) : ℂ) * z)
  Tendsto (fun N => (Nat.count (fun m => 12 * (b N : ℝ)^2 < P N m ∧
      ∃ z : ℂ, ‖z‖ < 5 * exp (-(b N : ℝ)) ∧ F N m z = 0) N : ℝ) / N)
      atTop (𝓝 0)

/-- A two-circle estimate by applying the maximum modulus principle to a quotient. -/
lemma lower_somewhere {f : ℂ → ℂ} {p : ℝ} {n : ℕ} (hn : 2 ≤ n)
    (ha : AnalyticOnNhd ℂ f (closedBall 0 (exp 1)))
    (hu : ∀ z : ℂ, ‖z‖ ≤ exp 1 → ‖f z‖ ≤ exp (p + n))
    (hl : exp (p - n) ≤ ‖f 1‖) :
    ∃ z : ℂ, ‖z‖ = exp (-(n : ℝ)) ∧ exp (p - 3 * (n : ℝ)^2 - 2 * n) < ‖f z‖ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let r := exp (-(n : ℝ))
  have hr : 0 < r := exp_pos _
  have hr' : r < 1 := exp_lt_one_iff.mpr (by linarith)
  let U := ball (0 : ℂ) (exp 1) \ closedBall 0 r
  have hsub : closure U ⊆ closedBall (0 : ℂ) (exp 1) \ ball 0 r := by
    apply closure_minimal _ (isClosed_closedBall.sdiff isOpen_ball)
    exact fun _ h => ⟨ball_subset_closedBall h.1, fun h' => h.2 (ball_subset_closedBall h')⟩
  have h1 : (1 : ℂ) ∈ U := by
    simp [U, mem_ball, mem_closedBall, hr', Real.one_lt_exp_iff]
  have hd : DiffContOnCl ℂ (fun z : ℂ => f z / z ^ (3 * n)) U := by
    apply DifferentiableOn.diffContOnCl
    apply (ha.differentiableOn.mono (fun z hz => (hsub hz).1)).div
      (differentiableOn_id.pow _)
    intro z hz
    apply pow_ne_zero
    intro h
    change z = 0 at h
    subst z
    exact (hsub hz).2 (mem_ball_self hr)
  by_contra! h
  have hb : ∀ z ∈ frontier U, ‖f z / z ^ (3 * n)‖ ≤ exp (p - 2 * n) := by
    intro z hz
    rw [norm_div, norm_pow]
    have hz' := hsub (frontier_subset_closure hz)
    have hro : r ≤ ‖z‖ := le_of_not_gt fun ht => hz'.2 (mem_ball_zero_iff.mpr ht)
    have hri : ‖z‖ ≤ exp 1 := mem_closedBall_zero_iff.mp hz'.1
    rw [div_le_iff₀ (pow_pos (lt_of_lt_of_le hr hro) _)]
    rcases hro.eq_or_lt with he | hi
    · rw [← he]
      convert h z he.symm using 1
      dsimp [r]
      rw [← exp_nat_mul, ← exp_add]
      push_cast
      ring_nf
    · have he : ‖z‖ = exp 1 := by
        by_contra hne
        have ho : IsOpen U := isOpen_ball.sdiff isClosed_closedBall
        exact hz.2 (ho.interior_eq.symm ▸ (show z ∈ U from
          ⟨mem_ball_zero_iff.mpr (lt_of_le_of_ne hri hne),
            fun ht => hi.not_ge (mem_closedBall_zero_iff.mp ht)⟩))
      rw [he, ← exp_nat_mul, ← exp_add]
      push_cast
      apply (hu z hri).trans
      exact exp_le_exp.mpr (by linarith)
  have hm := Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball.subset (show U ⊆ ball 0 (exp 1) from fun _ h => h.1))
    hd hb (subset_closure h1)
  simp only [one_pow, div_one] at hm
  exact (exp_lt_exp.mpr (by linarith : p - 2 * (n : ℝ) < p - n)).not_ge (hl.trans hm)

/-- A small value forces a nearby zero if one outer value is large and the disk is bounded.
The estimate has no constants depending on the analytic function. -/
lemma log_lower_of_no_zero {f : ℂ → ℂ} {p : ℝ} {n : ℕ} (hn : 2 ≤ n)
    (ha : AnalyticOnNhd ℂ f (closedBall 0 (exp 1)))
    (hu : ∀ z : ℂ, ‖z‖ ≤ exp 1 → ‖f z‖ ≤ exp (p + n))
    (hl : exp (p - n) ≤ ‖f 1‖)
    (hz : ∀ z : ℂ, ‖z‖ < 5 * exp (-(n : ℝ)) → f z ≠ 0) :
    p - 10 * (n : ℝ)^2 ≤ log ‖f 0‖ := by
  obtain ⟨w, hw, hw'⟩ := lower_somewhere hn ha hu hl
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let r := exp (-(n : ℝ))
  have hr : 0 < r := exp_pos _
  have hre : 5 * r < exp 1 := by
    dsimp [r]
    rw [exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _), ← exp_add]
    have h : (5 : ℝ) < exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
      nlinarith [Real.exp_one_gt_d9]
    exact h.trans_le (exp_le_exp.mpr (by linarith))
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (5 * r) := mem_ball_self (by positivity)
  have hW : w ∈ ball (0 : ℂ) (5 * r) :=
    mem_ball_zero_iff.mpr (by rw [hw]; change r < 5 * r; linarith)
  have hin (z : ℂ) (h : z ∈ ball (0 : ℂ) (5 * r)) : ‖z‖ ≤ exp 1 :=
    ((mem_ball_zero_iff.mp h).trans hre).le
  have hh : InnerProductSpace.HarmonicOnNhd (fun z => log ‖f z‖) (ball 0 (5 * r)) := by
    intro z h
    exact (ha z (mem_closedBall_zero_iff.mpr (hin z h))).harmonicAt_log_norm
      (hz z (mem_ball_zero_iff.mp h))
  obtain ⟨g, hg, he⟩ := hh.exists_analyticOnNhd_ball_re_eq
  have hlog (z : ℂ) (h : z ∈ ball (0 : ℂ) (5 * r)) : (g z).re ≤ p + n := by
    change (fun x => (g x).re) z ≤ _
    rw [he h]
    exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr (hz z (mem_ball_zero_iff.mp h)))).mpr
      (hu z (hin z h))
  have hM : 0 < p + n + 1 - (g 0).re := by linarith [hlog 0 h0]
  have hmap : Set.MapsTo (fun z => g z - g 0) (ball 0 (5 * r))
      {v | v.re ≤ p + n + 1 - (g 0).re} := by
    intro z h
    change (g z - g 0).re ≤ _
    rw [Complex.sub_re]
    linarith [hlog z h]
  have hbc := Complex.borelCaratheodory_zero hM
    (hg.differentiableOn.sub (differentiableOn_const (g 0))) hmap (by positivity) hW
    (sub_self _)
  rw [show ‖w‖ = r from hw] at hbc
  have hle := (Complex.re_le_norm (g w - g 0)).trans hbc
  rw [Complex.sub_re, show 5 * r - r = 4 * r by ring, mul_div_mul_right _ _ hr.ne'] at hle
  have hew : (g w).re = log ‖f w‖ := he hW
  have he0 : (g 0).re = log ‖f 0‖ := he h0
  have hw'' := (Real.lt_log_iff_exp_lt ((exp_pos _).trans hw')).mpr hw'
  nlinarith [sq_nonneg ((n : ℝ) - 2)]

/-- The cap on the scale keeps the disk away from the pole for every index. -/
lemma analytic_disk (m : ℕ) {h : ℝ} (h₀ : 0 ≤ h) (h₁ : h ≤ 1 / 10) :
    AnalyticOnNhd ℂ (fun z : ℂ => riemannZeta ((1 / 2 : ℂ) + m * Complex.I + h * z))
      (closedBall 0 (exp 1)) := by
  let g := fun z : ℂ => (1 / 2 : ℂ) + m * Complex.I + h * z
  intro z hz
  have hsmall : ‖(h : ℂ) * z‖ < 1 / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h₀]
    have hle : ‖z‖ ≤ exp 1 := mem_closedBall_zero_iff.mp hz
    calc
      _ ≤ 1 / 10 * exp 1 := by gcongr
      _ < 1 / 2 := by linarith [Real.exp_one_lt_d9]
  have hne : g z ≠ 1 := by
    intro he
    have hr := congrArg Complex.re he
    simp [g] at hr
    have hr' := Complex.re_le_norm ((h : ℂ) * z)
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hr'
    linarith
  have ha : AnalyticAt ℂ riemannZeta (g z) :=
    differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton (g z) hne
  exact ha.comp (show AnalyticAt ℂ g z by unfold g; fun_prop)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0622333e2883095c8779bd7a1535b5da4edeeaca/reductions/oeis-a049096.R1.lean#L64-L76 (via LTS Wiki)
lemma nth_inverse_density (p : ℕ → Prop) [DecidablePred p] (hi : (Set.ofPred p).Infinite)
    {d : ℝ} (hd : 0 < d)
    (hlim : Tendsto (fun n : ℕ => (Nat.count p n : ℝ) / n) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => (Nat.nth p (n - 1) : ℝ) / n) atTop (𝓝 d⁻¹) := by
  have ht : Tendsto (Nat.nth p) atTop atTop := (Nat.nth_strictMono hi).tendsto_atTop
  have hcount : Tendsto (fun n : ℕ => (n : ℝ) / Nat.nth p n) atTop (𝓝 d) := by
    simpa only [Function.comp_def, Nat.count_nth_of_infinite hi] using hlim.comp ht
  have hone : Tendsto (fun n : ℕ => 1 / (Nat.nth p n : ℝ)) atTop (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp ht
  have hnext : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / Nat.nth p n) atTop (𝓝 d) := by
    simpa only [add_zero, add_div, Pi.add_apply] using hcount.add hone
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, inv_div] using hnext.inv₀ hd.ne'

-- Infinitude argument adapted from nth_div_tendsto_of_density.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0622333e2883095c8779bd7a1535b5da4edeeaca/reductions/oeis-a002312.R1.lean#L89-L117 (via LTS Wiki)
lemma infinite_of_lower_density {P : ℕ → Prop} [DecidablePred P]
    {d : ℝ} (hd : 0 < d)
    (h : ∀ᶠ x : ℕ in atTop, d < (Nat.count P x : ℝ) / x) :
    (Set.ofPred P).Infinite := by
    intro hf
    have hc : Tendsto (fun x : ℕ => (hf.toFinset.card : ℝ) / (x : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hzero : Tendsto (fun x : ℕ => (Nat.count P x : ℝ) / (x : ℝ))
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
        (Eventually.of_forall (fun x => by positivity))
        (Eventually.of_forall (fun x => div_le_div_of_nonneg_right
          (by exact_mod_cast Nat.count_le_card hf x) (by positivity)))
    obtain ⟨x, hx, hx'⟩ := (h.and (hzero.eventually (gt_mem_nhds hd))).exists
    exact hx.not_ge hx'.le

lemma count_lower (P I E : ℕ → Prop) [DecidablePred P] [DecidablePred I] [DecidablePred E]
    (hi : ∀ m, I m → ¬ E m → P m) (k : ℕ) :
    Nat.count I k ≤ Nat.count P k + Nat.count E k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Nat.count_succ]
    specialize hi k
    grind

lemma count_upper (P J E B C : ℕ → Prop) [DecidablePred P] [DecidablePred J]
    [DecidablePred E] [DecidablePred B] [DecidablePred C]
    (hj : ∀ m, J m → ¬ E m → ¬ B m → ¬ C m → ¬ P m) (k : ℕ) :
    Nat.count P k + Nat.count J k ≤ k + Nat.count E k + Nat.count B k + Nat.count C k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Nat.count_succ]
    specialize hj k
    grind

lemma density_lower (P : ℕ → Prop) [DecidablePred P] (I E : ℕ → ℕ → Prop)
    [∀ N, DecidablePred (I N)] [∀ N, DecidablePred (E N)]
    (hi : ∀ N m, I N m → ¬ E N m → P m)
    (hI : Tendsto (fun N => (Nat.count (I N) N : ℝ) / N) atTop (𝓝 (1 / 2)))
    (hE : Tendsto (fun N => (Nat.count (E N) N : ℝ) / N) atTop (𝓝 0)) :
    ∀ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, c < (Nat.count P N : ℝ) / N := by
  intro c hc
  have h := hI.sub hE
  rw [sub_zero] at h
  filter_upwards [h.eventually (lt_mem_nhds hc)] with N hN
  refine lt_of_lt_of_le hN ?_
  have ht : (Nat.count (I N) N : ℝ) ≤ Nat.count P N + (Nat.count (E N) N : ℝ) := by
    exact_mod_cast count_lower P (I N) (E N) (hi N) N
  rw [sub_le_iff_le_add, ← add_div]
  exact div_le_div_of_nonneg_right ht (by positivity)

lemma density_upper (P : ℕ → Prop) [DecidablePred P] (J E B C : ℕ → ℕ → Prop)
    [∀ N, DecidablePred (J N)] [∀ N, DecidablePred (E N)]
    [∀ N, DecidablePred (B N)] [∀ N, DecidablePred (C N)]
    (hj : ∀ N m, J N m → ¬ E N m → ¬ B N m → ¬ C N m → ¬ P m)
    (hJ : Tendsto (fun N => (Nat.count (J N) N : ℝ) / N) atTop (𝓝 (1 / 2)))
    (hE : Tendsto (fun N => (Nat.count (E N) N : ℝ) / N) atTop (𝓝 0))
    (hB : Tendsto (fun N => (Nat.count (B N) N : ℝ) / N) atTop (𝓝 0))
    (hC : Tendsto (fun N => (Nat.count (C N) N : ℝ) / N) atTop (𝓝 0)) :
    ∀ c : ℝ, 1 / 2 < c → ∀ᶠ N : ℕ in atTop, (Nat.count P N : ℝ) / N < c := by
  intro c hc
  have h := ((((tendsto_const_nhds (x := (1 : ℝ))).sub hJ).add hE).add hB).add hC
  norm_num only [add_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  filter_upwards [eventually_gt_atTop (0 : ℕ), h.eventually (gt_mem_nhds hc)] with N hN h'
  refine lt_of_le_of_lt ?_ h'
  have haux : (Nat.count P N : ℝ) + Nat.count (J N) N ≤
      (N : ℝ) + Nat.count (E N) N + Nat.count (B N) N + Nat.count (C N) N := by
    exact_mod_cast count_upper P (J N) (E N) (B N) (C N) (hj N) N
  have t := div_le_div_of_nonneg_right haux (Nat.cast_nonneg N)
  rw [add_div, add_div, add_div, add_div, div_self (by positivity : (N : ℝ) ≠ 0)] at t
  linarith

open Classical in
/-- The first two hypotheses already force lower density at least one half. -/
lemma lower_hits (h1 : H1) (h2 : H2) :
    ∀ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, c < (Nat.count IsTerm N : ℝ) / N := by
  let b : ℕ → ℕ := fun N => ⌈(log (log (log N))) ^ 2⌉₊ + 2
  let P : ℕ → ℕ → ℝ := fun N m =>
    ∑ q ∈ Nat.primesBelow (⌊(N : ℝ) ^ (1 / (log (log N)) ^ 6 : ℝ)⌋₊ + 1),
      cos (m * log q) / Real.sqrt q
  let F : ℕ → ℕ → ℂ → ℂ := fun N m z =>
    riemannZeta ((1 / 2 : ℂ) + m * Complex.I +
      ((min (1 / 10) (Real.sqrt (b N) / |log N|) : ℝ) : ℂ) * z)
  let I := fun N m => 0 < m ∧ P N m < -(b N : ℝ)
  let E := fun N m => ¬ ∀ z : ℂ, ‖z‖ ≤ exp 1 → ‖F N m z‖ ≤ exp (P N m + b N)
  have hc (N m : ℕ) : F N m 0 =
      riemannZeta ((1 / 2 : ℂ) + m * Complex.I) := by simp [F]
  refine density_lower IsTerm I E ?_ h1.1 h2
  intro N m h he
  have hu := not_not.mp he
  obtain ⟨hm, hp⟩ := h
  have hs : ‖F N m 0‖ < 1 :=
    (hu 0 (by rw [norm_zero]; exact (exp_pos _).le)).trans_lt
      (exp_lt_one_iff.mpr (by linarith))
  rw [hc N m] at hs
  exact ⟨hm, (Complex.abs_re_le_norm _).trans_lt hs, (Complex.abs_im_le_norm _).trans_lt hs⟩

lemma infinite_hits (h1 : H1) (h2 : H2) : {m : ℕ | IsTerm m}.Infinite := by
  classical
  exact infinite_of_lower_density (by norm_num : (0 : ℝ) < 1 / 4)
    (lower_hits h1 h2 _ (by norm_num))

open Classical in
/-- On the other side, a hit away from the two exceptional sets forces a nearby zero. -/
lemma upper_hits (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :
    ∀ c : ℝ, 1 / 2 < c → ∀ᶠ N : ℕ in atTop, (Nat.count IsTerm N : ℝ) / N < c := by
  let b : ℕ → ℕ := fun N => ⌈(log (log (log N))) ^ 2⌉₊ + 2
  let P : ℕ → ℕ → ℝ := fun N m =>
    ∑ q ∈ Nat.primesBelow (⌊(N : ℝ) ^ (1 / (log (log N)) ^ 6 : ℝ)⌋₊ + 1),
      cos (m * log q) / Real.sqrt q
  let F : ℕ → ℕ → ℂ → ℂ := fun N m z =>
    riemannZeta ((1 / 2 : ℂ) + m * Complex.I +
      ((min (1 / 10) (Real.sqrt (b N) / |log N|) : ℝ) : ℂ) * z)
  let J := fun N m => 12 * (b N : ℝ)^2 < P N m
  let E := fun N m => ¬ ∀ z : ℂ, ‖z‖ ≤ exp 1 → ‖F N m z‖ ≤ exp (P N m + b N)
  let B := fun N m => ‖F N m 1‖ < exp (P N m - b N)
  let C := fun N m => J N m ∧
      ∃ z : ℂ, ‖z‖ < 5 * exp (-(b N : ℝ)) ∧ F N m z = 0
  have hc (N m : ℕ) : F N m 0 =
      riemannZeta ((1 / 2 : ℂ) + m * Complex.I) := by simp [F]
  refine density_upper IsTerm J E B C ?_ h1.2 h2 h3 h4
  intro N m h he hb hz
  have ha : AnalyticOnNhd ℂ (F N m) (closedBall 0 (exp 1)) :=
    analytic_disk m (le_min (by norm_num) (by positivity)) (min_le_left _ _)
  have hu := not_not.mp he
  have hl : exp (P N m - b N) ≤ ‖F N m 1‖ := le_of_not_gt hb
  have hzero (z : ℂ) (hz' : ‖z‖ < 5 * exp (-(b N : ℝ))) : F N m z ≠ 0 :=
    fun heq => hz ⟨h, z, hz', heq⟩
  have hn : 2 ≤ b N := Nat.le_add_left _ _
  have hlog := log_lower_of_no_zero hn ha hu hl hzero
  have hn' : (2 : ℝ) ≤ b N := by exact_mod_cast hn
  change 12 * (b N : ℝ)^2 < P N m at h
  have hgt : 2 < ‖F N m 0‖ := by
    apply lt_of_lt_of_le _ (log_le_self (norm_nonneg _))
    nlinarith
  rw [hc N m] at hgt
  rintro ⟨_, hr, hi⟩
  exact (not_lt_of_ge ((Complex.norm_le_abs_re_add_abs_im _).trans
    (show _ ≤ (2 : ℝ) by linarith))) hgt

/-- The estimates would identify the limit as 2. -/
lemma limit_two (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :
    Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) atTop (𝓝 2) := by
  classical
  have hd : Tendsto (fun N => (Nat.count IsTerm N : ℝ) / N) atTop (𝓝 (1 / 2)) :=
    tendsto_order.mpr ⟨lower_hits h1 h2, upper_hits h1 h2 h3 h4⟩
  simpa only [a, one_div, inv_inv] using
    nth_inverse_density IsTerm (infinite_hits h1 h2) (by norm_num : (0 : ℝ) < 1 / 2) hd

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a072564_c2.main := by
  intro h1 h2 h3 h4
  exact ⟨infinite_hits h1 h2, 2, limit_two h1 h2 h3 h4⟩

end OMA.R_oeis_a072564_c2_R1
