import OMAStatements.S_mo_182129_c2
import Mathlib
open Filter Topology
open scoped ContDiff
namespace M182

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma bdd_iter (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hs.iteratedFDeriv (𝕜 := ℝ) k).exists_bound_of_continuous
    (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

lemma iter_smul_le (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (a : E) (k : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ k (fun t => f t • a) x‖ ≤ ‖iteratedFDeriv ℝ k f x‖ * ‖a‖ := by
  have h := (ContinuousLinearMap.toSpanSingleton ℝ a).norm_iteratedFDeriv_comp_left
    (f := f) (x := x) (n := k) (N := ∞) hf.contDiffAt (by exact_mod_cast le_top)
  rw [ContinuousLinearMap.norm_toSpanSingleton, mul_comm] at h
  exact h

/-- bump centers -/
noncomputable def tau (j : ℕ) : ℝ := (1 / 2) ^ j

lemma tau_pos (j : ℕ) : 0 < tau j := by unfold tau; positivity

lemma tau_tendsto : Tendsto tau atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma tau_half {i j : ℕ} (h : i < j) : 2 * tau j ≤ tau i := by
  have : tau j ≤ tau (i + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have h2 : tau (i + 1) = tau i / 2 := by unfold tau; ring
  linarith

/-- bumps -/
noncomputable def bump (j : ℕ) : ContDiffBump (tau j) :=
  ⟨tau j / 8, tau j / 4, by have := tau_pos j; positivity, by have := tau_pos j; linarith⟩

lemma bump_zero {j : ℕ} {t : ℝ} (h : tau j / 4 ≤ |t - tau j|) : bump j t = 0 :=
  (bump j).zero_of_le_dist (by simpa [Real.dist_eq, bump] using h)

lemma bump_one {j : ℕ} : ∀ᶠ t in 𝓝 (tau j), bump j t = 1 := (bump j).eventuallyEq_one

/-- second family -/
noncomputable def lbump (j : ℕ) (t : ℝ) : ℝ := bump j t * (t - tau j)

lemma lbump_smooth (j : ℕ) : ContDiff ℝ ∞ (lbump j) :=
  (bump j).contDiff.mul (contDiff_id.sub contDiff_const)

lemma lbump_supp (j : ℕ) : HasCompactSupport (lbump j) := (bump j).hasCompactSupport.mul_right

lemma exists_eps : ∃ ε : ℕ → ℝ, (∀ j, 0 < ε j) ∧ ∀ j k, k ≤ j → ∀ x,
    ‖iteratedFDeriv ℝ k (bump j) x‖ * ε j ≤ (1 / 2) ^ j ∧
    ‖iteratedFDeriv ℝ k (lbump j) x‖ * ε j ≤ (1 / 2) ^ j := by
  choose B hB0 hB using fun j => bdd_iter (bump j) (bump j).contDiff (bump j).hasCompactSupport
  choose C hC0 hC using fun j => bdd_iter (lbump j) (lbump_smooth j) (lbump_supp j)
  have hpos : ∀ j, 0 < 1 + ∑ k ∈ Finset.range (j + 1), (B j k + C j k) := fun j => by
    have : 0 ≤ ∑ k ∈ Finset.range (j + 1), (B j k + C j k) :=
      Finset.sum_nonneg fun k _ => add_nonneg (hB0 _ _) (hC0 _ _)
    linarith
  refine ⟨fun j => (1 / 2) ^ j / (1 + ∑ k ∈ Finset.range (j + 1), (B j k + C j k)),
    fun j => div_pos (by positivity) (hpos j), fun j k hk x => ?_⟩
  have h1 : B j k + C j k ≤ ∑ k ∈ Finset.range (j + 1), (B j k + C j k) :=
    Finset.single_le_sum (f := fun k => B j k + C j k)
      (fun k _ => add_nonneg (hB0 _ _) (hC0 _ _)) (Finset.mem_range.2 (by omega))
  have key : ∀ y : ℝ, y ≤ B j k + C j k →
      y * ((1 / 2) ^ j / (1 + ∑ k ∈ Finset.range (j + 1), (B j k + C j k))) ≤ (1 / 2) ^ j := by
    intro y hy
    rw [← mul_div_assoc, div_le_iff₀ (hpos j), mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact ⟨key _ ((hB j k x).trans (by linarith [hC0 j k])),
    key _ ((hC j k x).trans (by linarith [hB0 j k]))⟩

/-- rapidly small data at the points `tau j` can be patched into one smooth curve, flat at 0 -/
lemma patch [CompleteSpace E] : ∃ ε : ℕ → ℝ, (∀ j, 0 < ε j) ∧ ∀ (v : E) (a : ℕ → E) (s : ℕ → ℝ),
    (∀ j, ‖a j‖ ≤ ε j) → (∀ j, |s j| ≤ ε j) →
    ∃ η : ℝ → E, ContDiff ℝ ∞ η ∧ η 0 = 0 ∧ deriv η 0 = 0 ∧
      ∀ j, ∀ᶠ t in 𝓝 (tau j), η t = a j + ((t - tau j) * s j) • v := by
  obtain ⟨ε, hε, hb⟩ := exists_eps
  refine ⟨ε, hε, fun v a s ha hs => ?_⟩
  set f : ℕ → ℝ → E := fun j t => bump j t • a j + lbump j t • (s j • v) with hf
  have hs1 : ∀ j, ContDiff ℝ ∞ (fun t => bump j t • a j) := fun j =>
    (bump j).contDiff.smul contDiff_const
  have hs2 : ∀ j, ContDiff ℝ ∞ (fun t => lbump j t • (s j • v)) := fun j =>
    (lbump_smooth j).smul contDiff_const
  have hz : ∀ j t, tau j / 4 ≤ |t - tau j| → f j t = 0 := fun j t h => by
    simp [hf, lbump, bump_zero h]
  have hsm : ContDiff ℝ ∞ (fun t => ∑' j, f j t) := by
    refine contDiff_tsum_of_eventually (v := fun _ j => (1 / 2) ^ j * (1 + ‖v‖))
      (fun j => (hs1 j).add (hs2 j)) (fun k _ => ?_) (fun k hk => ?_)
    · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
    · rw [Nat.cofinite_eq_atTop]
      filter_upwards [eventually_ge_atTop k] with j hj x
      have hadd : iteratedFDeriv ℝ k (f j) x = iteratedFDeriv ℝ k (fun t => bump j t • a j) x +
          iteratedFDeriv ℝ k (fun t => lbump j t • (s j • v)) x :=
        iteratedFDeriv_add_apply ((hs1 j).contDiffAt.of_le (by exact_mod_cast le_top))
          ((hs2 j).contDiffAt.of_le (by exact_mod_cast le_top))
      rw [hadd]
      refine (norm_add_le _ _).trans ?_
      have h1 := iter_smul_le (bump j) (bump j).contDiff (a j) k x
      have h2 := iter_smul_le (lbump j) (lbump_smooth j) (s j • v) k x
      rw [norm_smul, Real.norm_eq_abs] at h2
      obtain ⟨h3, h4⟩ := hb j k hj x
      have h5 := mul_le_mul_of_nonneg_left (ha j) (norm_nonneg (iteratedFDeriv ℝ k (bump j) x))
      have h6 := mul_le_mul_of_nonneg_left (hs j) (norm_nonneg (iteratedFDeriv ℝ k (lbump j) x))
      have h7 := mul_le_mul_of_nonneg_right (h6.trans h4) (norm_nonneg v)
      nlinarith
  have hneg : ∀ t ≤ 0, (∑' j, f j t) = 0 := fun t ht => by
    have : ∀ j, f j t = 0 := fun j => hz j t (by
      have := tau_pos j
      rw [abs_of_neg (by linarith)]; linarith)
    simp [this]
  refine ⟨_, hsm, hneg 0 le_rfl, ?_, fun j => ?_⟩
  · have hd := (hsm.differentiable (by simp) 0).hasDerivAt
    have h0 : HasDerivWithinAt (fun t => ∑' j, f j t) 0 (Set.Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) (0 : E)).congr (fun t ht => hneg t ht)
        (hneg 0 le_rfl)
    exact (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ hd.hasDerivWithinAt h0
  · have hp := tau_pos j
    filter_upwards [bump_one (j := j), Metric.ball_mem_nhds (tau j) (by positivity : 0 < tau j / 4)]
      with t ht hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hball
    rw [tsum_eq_single j]
    · simp [hf, lbump, ht, smul_smul]
    · intro i hij
      apply hz
      have hpi := tau_pos i
      rcases lt_or_gt_of_ne hij with h | h
      · have := tau_half h
        rw [abs_of_neg (by linarith)]; linarith
      · have := tau_half h
        rw [abs_of_pos (by linarith)]; linarith

section oneform
variable [CompleteSpace E]

/-- `m`-th derivative of the longitudinal component along the line through `x` in direction `v` -/
noncomputable def lng (F : E → E →L[ℝ] ℝ) (v : E) (m : ℕ) (x : E) : ℝ :=
  iteratedDeriv m (fun s : ℝ => F (x + s • v) v) 0

/-- pullbacks along all smooth curves are smooth -/
def CurveSmooth (F : E → E →L[ℝ] ℝ) : Prop :=
  ∀ c : ℝ → E, ContDiff ℝ ∞ c → ContDiff ℝ ∞ (fun t => F (c t) (deriv c t))

omit [CompleteSpace E] in
lemma lng_smooth {F : E → E →L[ℝ] ℝ} (hF : CurveSmooth F) (v x : E) :
    ContDiff ℝ ∞ (fun s : ℝ => F (x + s • v) v) := by
  have h := hF (fun s : ℝ => x + s • v) (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hd : ∀ s : ℝ, deriv (fun s : ℝ => x + s • v) s = v := fun s => by
    have := (((hasDerivAt_id s).smul_const v).const_add x).deriv
    simpa using this
  simpa only [hd] using h

omit [CompleteSpace E] in
lemma lng_line (F : E → E →L[ℝ] ℝ) (v x : E) (m : ℕ) (s : ℝ) :
    iteratedDeriv m (fun s : ℝ => F (x + s • v) v) s = lng F v m (x + s • v) := by
  have h := congrFun (iteratedDeriv_comp_const_add m (fun s : ℝ => F (x + s • v) v) s) 0
  rw [add_zero] at h
  rw [← h, lng]
  congr 1
  funext z
  rw [add_smul, add_assoc]

omit [CompleteSpace E] in
lemma lng_hasDeriv {F : E → E →L[ℝ] ℝ} (hF : CurveSmooth F) (v x : E) (m : ℕ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => lng F v m (x + s • v)) (lng F v (m + 1) (x + s • v)) s := by
  have h1 : (fun s : ℝ => lng F v m (x + s • v)) =
      iteratedDeriv m (fun s : ℝ => F (x + s • v) v) := by
    funext s; rw [lng_line]
  rw [h1, ← lng_line, iteratedDeriv_succ]
  exact ((lng_smooth hF v x).differentiable_iteratedDeriv m (by exact_mod_cast ENat.natCast_lt_top m)
    s).hasDerivAt

lemma lng_locBdd {F : E → E →L[ℝ] ℝ} (hF : CurveSmooth F) (v : E) (m : ℕ) (x₀ : E) :
    ∃ C : ℝ, ∀ᶠ x in 𝓝 x₀, |lng F v m x| ≤ C := by
  obtain ⟨ε, hε, hp⟩ := patch (E := E)
  by_contra! hcon
  have : ∀ j : ℕ, ∃ x : E, ‖x - x₀‖ ≤ ε j ∧ (j : ℝ) / ε j ^ (m + 1) < |lng F v m x| := by
    intro j
    obtain ⟨x, h1, h2⟩ := ((hcon ((j : ℝ) / ε j ^ (m + 1))).and_eventually
      (Metric.closedBall_mem_nhds x₀ (hε j))).exists
    exact ⟨x, by simpa [dist_eq_norm] using h2, h1⟩
  choose x hx1 hx2 using this
  obtain ⟨η, hη, -, -, hloc⟩ := hp v (fun j => x j - x₀) ε hx1 (fun j => (abs_of_pos (hε j)).le)
  have hc : ContDiff ℝ ∞ (fun t => x₀ + η t) := contDiff_const.add hη
  have hP := hF _ hc
  have hcont : Continuous (iteratedDeriv m (fun t => F (x₀ + η t) (deriv (fun t => x₀ + η t) t))) :=
    hP.continuous_iteratedDeriv m (by exact_mod_cast le_top)
  have hval : ∀ j, iteratedDeriv m (fun t => F (x₀ + η t) (deriv (fun t => x₀ + η t) t)) (tau j) =
      ε j ^ (m + 1) * lng F v m (x j) := by
    intro j
    have e1 : (fun t => x₀ + η t) =ᶠ[𝓝 (tau j)] fun t => x j + ((t - tau j) * ε j) • v := by
      filter_upwards [hloc j] with t ht
      rw [ht]; abel
    have e2 : (fun t => F (x₀ + η t) (deriv (fun t => x₀ + η t) t)) =ᶠ[𝓝 (tau j)]
        fun t => ε j * F (x j + (ε j * (t - tau j)) • v) v := by
      filter_upwards [e1, e1.deriv] with t h1 h2
      rw [h2]
      have h3 : HasDerivAt (fun t => x j + ((t - tau j) * ε j) • v) (ε j • v) t := by
        simpa using ((((hasDerivAt_id t).sub_const (tau j)).mul_const (ε j)).smul_const v).const_add
          (x j)
      rw [h3.deriv, h1, map_smul, smul_eq_mul, mul_comm (t - tau j)]
    rw [e2.iteratedDeriv_eq m]
    have hs := lng_smooth hF v (x j)
    rw [iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_sub_const m (fun t => F (x j + (ε j * t) • v) v) (tau j),
      iteratedDeriv_comp_const_mul (hs.of_le (by exact_mod_cast le_top)) (ε j)]
    simp only [sub_self, mul_zero, lng, pow_succ]
    ring
  have hlim := (hcont.tendsto 0).comp tau_tendsto
  have hb := hlim.abs.eventually_lt_const (lt_add_one _)
  obtain ⟨j, h1, h2⟩ := (hb.and (tendsto_natCast_atTop_atTop.eventually_gt_atTop
    (|iteratedDeriv m (fun t => F (x₀ + η t) (deriv (fun t => x₀ + η t) t)) 0| + 1))).exists
  simp only [Function.comp, hval, abs_mul, abs_pow, abs_of_pos (hε j)] at h1
  have h3 := hx2 j
  rw [div_lt_iff₀ (pow_pos (hε j) _), mul_comm] at h3
  linarith

lemma cont_dir {F : E → E →L[ℝ] ℝ} (hF : CurveSmooth F) (v : E) : Continuous (fun x => F x v) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨ε, hε, hp⟩ := patch (E := E)
  by_contra hcon
  rw [Metric.continuousAt_iff'] at hcon
  push Not at hcon
  obtain ⟨δ, hδ, hfr⟩ := hcon
  have : ∀ j : ℕ, ∃ x : E, ‖x - x₀‖ ≤ min (ε j) (tau j) ∧ δ ≤ |F x v - F x₀ v| := by
    intro j
    obtain ⟨x, h1, h2⟩ := (hfr.and_eventually
      (Metric.closedBall_mem_nhds x₀ (lt_min (hε j) (tau_pos j)))).exists
    exact ⟨x, by simpa only [Metric.mem_closedBall, dist_eq_norm] using h2,
      by simpa only [Real.dist_eq] using h1⟩
  choose x hx1 hx2 using this
  obtain ⟨η, hη, h0, h0', hloc⟩ := hp v (fun j => x j - x₀) (fun _ => 0)
    (fun j => (hx1 j).trans (min_le_left _ _)) (fun j => by simpa using (hε j).le)
  have hc : ContDiff ℝ ∞ (fun t : ℝ => x₀ + t • v + η t) :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).add hη
  have hdiff : ∀ t, HasDerivAt (fun t : ℝ => x₀ + t • v + η t) (v + deriv η t) t := fun t => by
    have := (((hasDerivAt_id t).smul_const v).const_add x₀).add
      ((hη.differentiable (by simp) t).hasDerivAt)
    rw [one_smul] at this
    exact this
  have hcont := (hF _ hc).continuous
  have hlim := (hcont.tendsto 0).comp tau_tendsto
  have hval : ∀ j, F (x₀ + tau j • v + η (tau j))
      (deriv (fun t : ℝ => x₀ + t • v + η t) (tau j)) = F (x j + tau j • v) v := by
    intro j
    have hd : deriv η (tau j) = 0 := by
      rw [Filter.EventuallyEq.deriv_eq (hloc j)]
      simp
    rw [(hdiff _).deriv, hd, add_zero, (hloc j).self_of_nhds]
    congr 2
    simp only [mul_zero, zero_smul, add_zero]
    abel
  have hl2 : Tendsto (fun j => F (x j + tau j • v) v) atTop (𝓝 (F x₀ v)) := by
    refine Tendsto.congr hval ?_
    have e : F x₀ v = F (x₀ + (0 : ℝ) • v + η 0) (deriv (fun t : ℝ => x₀ + t • v + η t) 0) := by
      rw [(hdiff 0).deriv, h0, h0']; simp
    rw [e]; exact hlim
  -- compare along the line
  obtain ⟨C, hC⟩ := lng_locBdd hF v 1 x₀
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hC
  have hx0 : Tendsto (fun j => ‖x j - x₀‖ + tau j * ‖v‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => ‖x j - x₀‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ => norm_nonneg _) (fun j => (hx1 j).trans (min_le_right _ _)) tau_tendsto
    simpa using h1.add (tau_tendsto.mul_const ‖v‖)
  have hcmp : ∀ᶠ j in atTop, |F (x j + tau j • v) v - F (x j) v| ≤ C * tau j := by
    filter_upwards [hx0.eventually_lt_const hr] with j hj
    have hp := tau_pos j
    have hm := (convex_Icc (0 : ℝ) (tau j)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s : ℝ => lng F v 0 (x j + s • v)) (f' := fun s => lng F v 1 (x j + s • v)) (C := C)
      (fun s _ => (lng_hasDeriv hF v (x j) 0 s).hasDerivWithinAt)
      (fun s hs => by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm]
        calc ‖x j + s • v - x₀‖ = ‖(x j - x₀) + s • v‖ := by congr 1; abel
          _ ≤ ‖x j - x₀‖ + ‖s • v‖ := norm_add_le _ _
          _ ≤ ‖x j - x₀‖ + tau j * ‖v‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
            gcongr; exact hs.2
          _ < r := hj)
      (Set.left_mem_Icc.2 hp.le) (Set.right_mem_Icc.2 hp.le)
    simpa [lng, abs_of_pos hp] using hm
  have hl3 : Tendsto (fun j => F (x j) v) atTop (𝓝 (F x₀ v)) := by
    have hz : Tendsto (fun j => F (x j + tau j • v) v - F (x j) v) atTop (𝓝 0) :=
      squeeze_zero_norm' hcmp (by simpa using tau_tendsto.const_mul C)
    simpa using hl2.sub hz
  have := (hl3.sub_const (F x₀ v)).abs.eventually_lt_const (by simpa using hδ)
  obtain ⟨j, hj⟩ := this.exists
  exact absurd (hx2 j) (not_le.2 hj)

end oneform

section fourier
open MeasureTheory FourierTransform
open scoped RealInnerProductSpace

variable {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}

lemma lng_zero (F : E → E →L[ℝ] ℝ) (v : E) (x : E) : lng F v 0 x = F x v := by
  simp [lng]

lemma lng_supp (F : E → E →L[ℝ] ℝ) (v : E) (m : ℕ) {x : E} (hx : x ∉ tsupport F) :
    lng F v m x = 0 := by
  have h1 : ∀ᶠ y in 𝓝 x, F y = 0 := notMem_tsupport_iff_eventuallyEq.1 hx
  have h2 : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := by
    have : Continuous (fun s : ℝ => x + s • v) := by fun_prop
    simpa using this.tendsto 0
  have h3 : (fun s : ℝ => F (x + s • v) v) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [h2.eventually h1] with s hs
    rw [hs]; rfl
  rw [lng, h3.iteratedDeriv_eq m]
  simp

lemma lng_bdd [CompleteSpace E] {F : E → E →L[ℝ] ℝ} (hF : CurveSmooth F)
    (hs : HasCompactSupport F) (v : E) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |lng F v m x| ≤ C := by
  have : ∃ C : ℝ, ∀ x ∈ tsupport F, |lng F v m x| ≤ C := by
    refine IsCompact.induction_on (p := fun s => ∃ C : ℝ, ∀ x ∈ s, |lng F v m x| ≤ C) hs
      ⟨0, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨C, hC⟩
      exact ⟨C, fun x hx => hC x (hst hx)⟩
    · rintro s t ⟨C, hC⟩ ⟨D, hD⟩
      refine ⟨max C D, fun x hx => ?_⟩
      rcases hx with hx | hx
      · exact (hC x hx).trans (le_max_left _ _)
      · exact (hD x hx).trans (le_max_right _ _)
    · intro x _
      obtain ⟨C, hC⟩ := lng_locBdd hF v m x
      exact ⟨_, mem_nhdsWithin_of_mem_nhds hC, C, fun y hy => hy⟩
  obtain ⟨C, hC⟩ := this
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport F
  · exact (hC x hx).trans (le_max_left _ _)
  · rw [lng_supp F v m hx, abs_zero]; exact le_max_right _ _

lemma lng_meas (hF : CurveSmooth F) (v : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    Measurable (lng F v m) := by
  induction m with
  | zero =>
    have : lng F v 0 = fun x => F x v := funext (lng_zero F v)
    rw [this]; exact (cont_dir hF v).measurable
  | succ m ih =>
    refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) x =>
      ((1 : ℝ) / (n + 1))⁻¹ * (lng F v m (x + ((1 : ℝ) / (n + 1)) • v) - lng F v m x))
      (fun n => ((ih.comp (measurable_id.add_const _)).sub ih).const_mul _) ?_
    rw [tendsto_pi_nhds]
    intro x
    have h := lng_hasDeriv hF v x m 0
    rw [zero_smul, add_zero, hasDerivAt_iff_tendsto_slope_zero] at h
    have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun n => (by positivity : (0 : ℝ) < 1 / (n + 1)).ne'⟩
    simpa [Function.comp_def] using h.comp h2

lemma lng_int (hF : CurveSmooth F) (hs : HasCompactSupport F) (v : EuclideanSpace ℝ (Fin d))
    (m : ℕ) : Integrable (lng F v m) := by
  obtain ⟨C, -, hC⟩ := lng_bdd hF hs v m
  rw [← integrableOn_iff_integrable_of_support_subset (s := tsupport F)
    (fun x hx => by_contra fun h => hx (lng_supp F v m h))]
  exact Measure.integrableOn_of_bounded hs.measure_lt_top.ne
    (lng_meas hF v m).aestronglyMeasurable (Eventually.of_forall hC)

/-- Fourier transform of the longitudinal derivatives -/
noncomputable def ft (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (m : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  𝓕 (fun x => ((lng F v m x : ℝ) : ℂ)) ξ

lemma ft_succ (hF : CurveSmooth F) (hs : HasCompactSupport F) (v ξ : EuclideanSpace ℝ (Fin d))
    (m : ℕ) : ft F v (m + 1) ξ = (2 * Real.pi * ⟪v, ξ⟫ : ℝ) * Complex.I * ft F v m ξ := by
  simp only [ft, Real.fourier_eq', smul_eq_mul]
  set e : EuclideanSpace ℝ (Fin d) → ℂ := fun x =>
    Complex.exp (((-2 * Real.pi * ⟪x, ξ⟫ : ℝ) : ℂ) * Complex.I) with he
  have hec : Continuous e := by fun_prop
  have hen : ∀ x, ‖e x‖ = 1 := fun x => Complex.norm_exp_ofReal_mul_I _
  have hi : ∀ m, Integrable (fun x => e x * ((lng F v m x : ℝ) : ℂ)) := fun m =>
    (lng_int hF hs v m).ofReal.bdd_mul (c := 1) hec.aestronglyMeasurable
      (Eventually.of_forall fun x => (hen x).le)
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (v := v)
    (B := ContinuousLinearMap.mul ℝ ℂ) (f := e)
    (f' := fun x => (-(2 * Real.pi * ⟪v, ξ⟫) : ℝ) * Complex.I * e x)
    (g := fun x => ((lng F v m x : ℝ) : ℂ)) (g' := fun x => ((lng F v (m + 1) x : ℝ) : ℂ))
    (by simpa [mul_assoc] using (hi m).const_mul ((-(2 * Real.pi * ⟪v, ξ⟫) : ℝ) * Complex.I))
    (by simpa using hi (m + 1)) (by simpa using hi m)
    (fun x _ => by
      have h1 : HasDerivAt (fun t : ℝ => -2 * Real.pi * ⟪x + t • v, ξ⟫)
          (-(2 * Real.pi * ⟪v, ξ⟫)) 0 := by
        have h2 : (fun t : ℝ => -2 * Real.pi * ⟪x + t • v, ξ⟫) =
            fun t : ℝ => -2 * Real.pi * ⟪x, ξ⟫ + t * (-(2 * Real.pi * ⟪v, ξ⟫)) := by
          funext t; rw [inner_add_left, real_inner_smul_left]; ring
        rw [h2]
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (-(2 * Real.pi * ⟪v, ξ⟫))).const_add
          (-2 * Real.pi * ⟪x, ξ⟫)
      have h3 := (h1.ofReal_comp.mul_const Complex.I).cexp
      simp only [zero_smul, add_zero] at h3
      rw [HasLineDerivAt, mul_comm]
      exact h3)
    (fun x _ => by
      have h1 := lng_hasDeriv hF v x m 0
      rw [zero_smul, add_zero] at h1
      exact h1.ofReal_comp)
  simp only [ContinuousLinearMap.mul_apply'] at h
  rw [h, ← integral_neg, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change -(((-(2 * Real.pi * ⟪v, ξ⟫) : ℝ) : ℂ) * Complex.I * e x * ((lng F v m x : ℝ) : ℂ)) =
    ((2 * Real.pi * ⟪v, ξ⟫ : ℝ) : ℂ) * Complex.I * (e x * ((lng F v m x : ℝ) : ℂ))
  push_cast
  ring

lemma ft_bound (hF : CurveSmooth F) (hs : HasCompactSupport F) (v : EuclideanSpace ℝ (Fin d))
    (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ, |⟪v, ξ⟫| ^ m * ‖ft F v 0 ξ‖ ≤ C := by
  refine ⟨∫ x, ‖((lng F v m x : ℝ) : ℂ)‖, integral_nonneg fun _ => norm_nonneg _, fun ξ => ?_⟩
  have h1 : ‖ft F v m ξ‖ = (2 * Real.pi * |⟪v, ξ⟫|) ^ m * ‖ft F v 0 ξ‖ := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ft_succ hF hs, norm_mul, norm_mul, ih, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]
      ring
  have h2 : ‖ft F v m ξ‖ ≤ ∫ x, ‖((lng F v m x : ℝ) : ℂ)‖ :=
    VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  refine le_trans ?_ (h1 ▸ h2)
  have : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  gcongr
  nlinarith [abs_nonneg ⟪v, ξ⟫]

lemma ft_add (hF : CurveSmooth F) (hs : HasCompactSupport F) (v w ξ : EuclideanSpace ℝ (Fin d))
    (σ : ℝ) : ft F (v + σ • w) 0 ξ = ft F v 0 ξ + σ * ft F w 0 ξ := by
  simp only [ft, Real.fourier_eq', smul_eq_mul]
  have hi : ∀ v, Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      Complex.exp (((-2 * Real.pi * ⟪x, ξ⟫ : ℝ) : ℂ) * Complex.I) * ((lng F v 0 x : ℝ) : ℂ)) :=
    fun v => (lng_int hF hs v 0).ofReal.bdd_mul (c := 1)
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) =>
        Complex.exp (((-2 * Real.pi * ⟪x, ξ⟫ : ℝ) : ℂ) * Complex.I)).aestronglyMeasurable
      (Eventually.of_forall fun x => (Complex.norm_exp_ofReal_mul_I _).le)
  rw [← integral_const_mul, ← integral_add (hi v) ((hi w).const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [lng_zero, map_add, map_smul, smul_eq_mul]
  push_cast
  ring

lemma norm_le_card_mul (ξ : EuclideanSpace ℝ (Fin d)) (i : Fin d) (hi : ∀ j, |ξ j| ≤ |ξ i|) :
    ‖ξ‖ ≤ d * |ξ i| := by
  have h1 : ‖ξ‖ ^ 2 ≤ d * |ξ i| ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ j, ξ j ^ 2 ≤ ∑ _j : Fin d, |ξ i| ^ 2 := Finset.sum_le_sum fun j _ => by
          rw [← sq_abs (ξ j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hi j) 2
      _ = d * |ξ i| ^ 2 := by simp
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (Fin.pos i)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow]
  nlinarith [sq_nonneg |ξ i|]

/-- coercivity, every coefficient has a rapidly decreasing Fourier transform -/
lemma ft_decay (hF : CurveSmooth F) (hs : HasCompactSupport F) (i : Fin d) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ, ‖ξ‖ ^ m * ‖ft F (EuclideanSpace.single i 1) 0 ξ‖ ≤ C := by
  choose D hD0 hD using fun v => ft_bound hF hs v m
  let b : Fin d → EuclideanSpace ℝ (Fin d) := fun i => EuclideanSpace.single i 1
  let T : Fin d → ℝ := fun j => D (b j) + D (b j + (1 : ℝ) • b i) + D (b j + (-1 : ℝ) • b i)
  have hT : ∀ j, 0 ≤ T j := fun j => add_nonneg (add_nonneg (hD0 _) (hD0 _)) (hD0 _)
  refine ⟨d ^ m * ∑ j, T j, mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hT j),
    fun ξ => ?_⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => |ξ j|) ⟨i, Finset.mem_univ i⟩
  have hin : ∀ l, ⟪b l, ξ⟫ = ξ l := fun l => by simp [b, EuclideanSpace.inner_single_left]
  have hσ : ∃ σ : ℝ, |σ| = 1 ∧ D (b j) + D (b j + σ • b i) ≤ T j ∧ |ξ j| ≤ |ξ j + σ * ξ i| := by
    rcases le_total 0 (ξ j * ξ i) with h | h
    · refine ⟨1, by simp, by simp only [T]; linarith [hD0 (b j + (-1 : ℝ) • b i)], ?_⟩
      apply sq_le_sq.1; nlinarith [sq_nonneg (ξ i)]
    · refine ⟨-1, by simp, by simp only [T]; linarith [hD0 (b j + (1 : ℝ) • b i)], ?_⟩
      apply sq_le_sq.1; nlinarith [sq_nonneg (ξ i)]
  obtain ⟨σ, h1, h2, h3⟩ := hσ
  have k1 := hD (b j) ξ
  have k2 := hD (b j + σ • b i) ξ
  rw [hin] at k1
  rw [inner_add_left, real_inner_smul_left, hin, hin, ft_add hF hs] at k2
  have k3 : ‖ft F (b i) 0 ξ‖ ≤ ‖ft F (b j) 0 ξ + σ * ft F (b i) 0 ξ‖ + ‖ft F (b j) 0 ξ‖ := by
    have : ‖(σ : ℂ) * ft F (b i) 0 ξ‖ = ‖ft F (b i) 0 ξ‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, h1, one_mul]
    rw [← this]
    calc _ = ‖(ft F (b j) 0 ξ + σ * ft F (b i) 0 ξ) - ft F (b j) 0 ξ‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  have k4 : |ξ j| ^ m * ‖ft F (b j) 0 ξ + σ * ft F (b i) 0 ξ‖ ≤ D (b j + σ • b i) :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h3 m) (norm_nonneg _)).trans k2
  have k5 : |ξ j| ^ m * ‖ft F (b i) 0 ξ‖ ≤ T j := by
    have := mul_le_mul_of_nonneg_left k3 (pow_nonneg (abs_nonneg (ξ j)) m)
    linarith
  have k6 : T j ≤ ∑ j, T j := Finset.single_le_sum (fun j _ => hT j) (Finset.mem_univ j)
  have k7 : ‖ξ‖ ^ m ≤ (d * |ξ j|) ^ m :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_card_mul ξ j fun l => hj l (Finset.mem_univ l)) m
  calc ‖ξ‖ ^ m * ‖ft F (b i) 0 ξ‖ ≤ (d * |ξ j|) ^ m * ‖ft F (b i) 0 ξ‖ := by gcongr
    _ = d ^ m * (|ξ j| ^ m * ‖ft F (b i) 0 ξ‖) := by ring
    _ ≤ _ := by gcongr; exact k5.trans k6

lemma coeff_smooth (hF : CurveSmooth F) (hs : HasCompactSupport F) (i : Fin d) :
    ContDiff ℝ ∞ (fun x => F x (EuclideanSpace.single i 1)) := by
  set v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1 with hv
  set g : EuclideanSpace ℝ (Fin d) → ℂ := fun x => ((lng F v 0 x : ℝ) : ℂ) with hg
  have hgc : Continuous g := by
    simp only [hg, lng_zero]
    exact Complex.continuous_ofReal.comp (cont_dir hF v)
  have hgi : Integrable g := (lng_int hF hs v 0).ofReal
  have hft : ∀ ξ, 𝓕 g ξ = ft F v 0 ξ := fun ξ => rfl
  have hfc : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) hgi
  have hint : ∀ n : ℕ, Integrable (fun ξ => ‖ξ‖ ^ n * ‖𝓕 g ξ‖) := by
    intro n
    obtain ⟨C, hC0, hC⟩ := ft_decay hF hs i n
    obtain ⟨C', hC0', hC'⟩ := ft_decay hF hs i (n + (d + 1))
    have hj : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => (1 + ‖ξ‖) ^ (-((d : ℝ) + 1))) :=
      integrable_one_add_norm (by simp)
    refine (hj.const_mul (2 ^ (d + 1) * (C + C'))).mono'
      ((continuous_norm.pow n).mul hfc.norm).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    have hp : (0 : ℝ) < 1 + ‖ξ‖ := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg hp.le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hp _)]
    have e : (1 + ‖ξ‖) ^ ((d : ℝ) + 1) = (1 + ‖ξ‖) ^ (d + 1) := by
      rw [← Real.rpow_natCast]; push_cast; rfl
    rw [e, hft]
    have hle : (1 + ‖ξ‖) ^ (d + 1) ≤ 2 ^ (d + 1) * (1 + ‖ξ‖ ^ (d + 1)) := by
      rcases le_total ‖ξ‖ 1 with h | h
      · calc (1 + ‖ξ‖) ^ (d + 1) ≤ 2 ^ (d + 1) := by gcongr; linarith
          _ ≤ _ := le_mul_of_one_le_right (by positivity) (by simp)
      · calc (1 + ‖ξ‖) ^ (d + 1) ≤ (2 * ‖ξ‖) ^ (d + 1) := by gcongr; linarith
          _ = 2 ^ (d + 1) * ‖ξ‖ ^ (d + 1) := mul_pow _ _ _
          _ ≤ _ := by gcongr; linarith
    calc ‖ξ‖ ^ n * ‖ft F v 0 ξ‖ * (1 + ‖ξ‖) ^ (d + 1)
        ≤ ‖ξ‖ ^ n * ‖ft F v 0 ξ‖ * (2 ^ (d + 1) * (1 + ‖ξ‖ ^ (d + 1))) := by gcongr
      _ = 2 ^ (d + 1) * (‖ξ‖ ^ n * ‖ft F v 0 ξ‖ + ‖ξ‖ ^ (n + (d + 1)) * ‖ft F v 0 ξ‖) := by
        rw [pow_add ‖ξ‖ n]; ring
      _ ≤ _ := by gcongr; exacts [hC ξ, hC' ξ]
  have hfi : Integrable (𝓕 g) := by
    rw [← integrable_norm_iff hfc.aestronglyMeasurable]
    simpa using hint 0
  have hinv := hgc.fourierInv_fourier_eq hgi hfi
  have hsm : ContDiff ℝ ∞ g := by
    have h1 : ContDiff ℝ ∞ (𝓕 (𝓕 g)) := Real.contDiff_fourier (N := ⊤) fun n _ => hint n
    have h2 : g = fun x => 𝓕 (𝓕 g) (-x) := by
      conv_lhs => rw [← hinv]
      funext x; exact Real.fourierInv_eq_fourier_neg _ _
    rw [h2]; exact h1.comp contDiff_neg
  have h3 : (fun x => F x v) = fun x => Complex.reCLM (g x) := by
    funext x; simp [hg, lng_zero]
  rw [h3]
  exact Complex.reCLM.contDiff.comp hsm

/-- the curve criterion for compactly supported pointwise one-forms on `ℝ^d` -/
lemma oneform_smooth (hF : CurveSmooth F) (hs : HasCompactSupport F) : ContDiff ℝ ∞ F := by
  rw [contDiff_clm_apply_iff]
  intro y
  have h : (fun x => F x y) = fun x => ∑ i, y i * F x (EuclideanSpace.single i 1) := by
    funext x
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr y]
    simp
  rw [h]
  exact ContDiff.sum fun i _ => contDiff_const.mul (coeff_smooth hF hs i)

end fourier

section kform
variable {d q : ℕ}

/-- the coordinate space -/
abbrev Rn (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- smoothness of a map into alternating forms can be tested on constant vectors -/
lemma contDiffAt_of_eval {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A : P → (Rn d) [⋀^Fin q]→L[ℝ] ℝ} {x : P}
    (h : ∀ u : Fin q → Rn d, ContDiffAt ℝ ∞ (fun p => A p u) x) : ContDiffAt ℝ ∞ A x := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let T : ((Rn d) [⋀^Fin q]→L[ℝ] ℝ) →ₗ[ℝ] ((Fin q → Fin d) → ℝ) :=
    { toFun := fun f r => f fun i => b (r i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hT : Function.Injective T := by
    intro f g hfg
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    exact b.ext_alternating fun v _ => congrFun hfg v
  have : FiniteDimensional ℝ ((Rn d) [⋀^Fin q]→L[ℝ] ℝ) := FiniteDimensional.of_injective T hT
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hT)
  have e : A = fun p => LinearMap.toContinuousLinearMap S (T (A p)) := by
    funext p; exact (LinearMap.congr_fun hS (A p)).symm
  rw [e]
  refine (LinearMap.toContinuousLinearMap S).contDiff.contDiffAt.comp x ?_
  rw [contDiffAt_pi]
  exact fun r => h fun i => b (r i)

lemma contDiffAt_eval {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A : P → (Rn d) [⋀^Fin q]→L[ℝ] ℝ} {x : P} (h : ContDiffAt ℝ ∞ A x)
    (u : Fin q → Rn d) : ContDiffAt ℝ ∞ (fun p => A p u) x :=
  (ContinuousAlternatingMap.apply ℝ (Rn d) ℝ u).contDiff.contDiffAt.comp x h

/-- joint smoothness of evaluation at varying vectors -/
lemma contDiffAt_eval_var {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A : P → (Rn d) [⋀^Fin q]→L[ℝ] ℝ} {x : P} (h : ContDiffAt ℝ ∞ A x)
    {u : P → Fin q → Rn d} (hu : ∀ i, ContDiffAt ℝ ∞ (fun p => u p i) x) :
    ContDiffAt ℝ ∞ (fun p => A p (u p)) x := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have e : (fun p => A p (u p)) = fun p =>
      ∑ r : Fin q → Fin d, (∏ i, u p i (r i)) * A p (fun i => b (r i)) := by
    funext p
    have h1 : u p = fun i => ∑ j, u p i j • b j := by
      funext i
      simpa [b] using ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (u p i)).symm
    have h2 := (A p).toMultilinearMap.map_sum (fun i j => u p i j • b j)
    have h3 : A p (u p) = A p (fun i => ∑ j, u p i j • b j) := congrArg (A p) h1
    rw [h3]
    refine h2.trans (Finset.sum_congr rfl fun r _ => ?_)
    exact (A p).toMultilinearMap.map_smul_univ (fun i => u p i (r i)) (fun i => b (r i))
  rw [e]
  refine ContDiffAt.sum fun r _ => (contDiffAt_prod fun i _ => ?_).mul (contDiffAt_eval h _)
  exact (EuclideanSpace.proj (𝕜 := ℝ) (r i)).contDiff.contDiffAt.comp x (hu i)

/-- pullback of a smooth form by a smooth map -/
lemma contDiffAt_pull {m : ℕ} {A : (Rn d) → (Rn d) [⋀^Fin q]→L[ℝ] ℝ} {g : (Rn m) → Rn d} {x : Rn m}
    (hA : ContDiffAt ℝ ∞ A (g x)) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun p => (A (g p)).compContinuousLinearMap (fderiv ℝ g p)) x := by
  refine contDiffAt_of_eval fun u => ?_
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ g) x := hg.fderiv_right (by simp)
  exact contDiffAt_eval_var (A := fun p => A (g p)) (u := fun p i => fderiv ℝ g p (u i))
    (hA.comp x hg) fun i => h1.clm_apply contDiffAt_const

/-- a smooth self-map into a small ball which is the identity near the centre -/
lemma retract {m : ℕ} (p₀ : Rn m) {r : ℝ} (hr : 0 < r) :
    ∃ ρ : (Rn m) → Rn m, ContDiff ℝ ∞ ρ ∧ (∀ p, ρ p ∈ Metric.ball p₀ r) ∧
      ∀ᶠ p in 𝓝 p₀, ρ p = p := by
  let β : ContDiffBump p₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨fun p => p₀ + β p • (p - p₀),
    contDiff_const.add (β.contDiff.smul (contDiff_id.sub contDiff_const)), fun p => ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg β.nonneg]
    by_cases h : ‖p - p₀‖ < r / 2
    · calc β p * ‖p - p₀‖ ≤ 1 * ‖p - p₀‖ := by gcongr; exact β.le_one
        _ < r := by linarith
    · rw [β.zero_of_le_dist (by rw [dist_eq_norm]; exact not_lt.1 h), zero_mul]; exact hr
  · filter_upwards [β.eventuallyEq_one] with p hp
    rw [hp]; simp

/-- pullbacks of `A` along smooth maps from `ℝ^m` into `V` are smooth -/
def PullSmooth (m : ℕ) (V : Set (Rn d)) (A : (Rn d) → (Rn d) [⋀^Fin q]→L[ℝ] ℝ) : Prop :=
  ∀ g : (Rn m) → Rn d, ContDiff ℝ ∞ g → (∀ p, g p ∈ V) →
    ContDiff ℝ ∞ (fun p => (A (g p)).compContinuousLinearMap (fderiv ℝ g p))

/-- the one-form got by freezing all but the first argument passes the curve test -/
lemma curve_local {V : Set (Rn d)} (hV : IsOpen V) {A : (Rn d) → (Rn d) [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hA : PullSmooth (q + 1) V A) (w : Fin q → Rn d) {c : ℝ → Rn d} (hc : ContDiff ℝ ∞ c)
    {t₀ : ℝ} (ht : c t₀ ∈ V) :
    ContDiffAt ℝ ∞ (fun t => A (c t) (Fin.cons (deriv c t) w)) t₀ := by
  let e : Fin (q + 1) → Rn (q + 1) := fun i => EuclideanSpace.single i 1
  let j : ℝ → Rn (q + 1) := fun t => t • e 0
  let S : (Rn (q + 1)) →L[ℝ] Rn d :=
    ∑ i : Fin q, (EuclideanSpace.proj (𝕜 := ℝ) i.succ).smulRight (w i)
  let π : (Rn (q + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (q + 1))
  let g₀ : (Rn (q + 1)) → Rn d := fun p => c (π p) + S p
  have hg₀ : ContDiff ℝ ∞ g₀ := (hc.comp π.contDiff).add S.contDiff
  have hπj : ∀ t, π (j t) = t := fun t => by simp [π, j, e]
  have hSj : ∀ t, S (j t) = 0 := fun t => by
    simp [S, j, e]
  have hgj : ∀ t, g₀ (j t) = c t := fun t => by simp only [g₀, hπj, hSj, add_zero]
  have hj : ContDiff ℝ ∞ j := contDiff_id.smul contDiff_const
  have hder : ∀ t i, fderiv ℝ g₀ (j t) (e i) = (Fin.cons (deriv c t) w : Fin (q + 1) → Rn d) i := by
    intro t i
    have h1 : HasDerivAt c (deriv c t) (π (j t)) := by
      rw [hπj]; exact (hc.differentiable (by simp) t).hasDerivAt
    have h2 : HasFDerivAt g₀ (π.smulRight (deriv c t) + S) (j t) := by
      have h3 := (h1.hasFDerivAt.comp (j t) π.hasFDerivAt).add S.hasFDerivAt
      convert! h3 using 1
    rw [h2.fderiv]
    refine Fin.cases ?_ (fun l => ?_) i
    · simp [π, S, e]
    · simp [π, S, e]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hV.preimage hg₀.continuous) (j t₀)
    (by simpa only [Set.mem_preimage, hgj] using ht)
  obtain ⟨ρ, hρ, hρb, hρe⟩ := retract (j t₀) hr
  have hP := hA (fun p => g₀ (ρ p)) (hg₀.comp hρ) (fun p => hball (hρb p))
  have hQ := contDiffAt_eval (hP.comp hj).contDiffAt (x := t₀) e
  refine hQ.congr_of_eventuallyEq ?_
  filter_upwards [hj.continuous.continuousAt.eventually hρe.eventually_nhds] with t h
  have h1 : (fun p => g₀ (ρ p)) =ᶠ[𝓝 (j t)] g₀ := by
    filter_upwards [h] with p hp
    rw [hp]
  have h2 : g₀ (ρ (j t)) = c t := h1.self_of_nhds.trans (hgj t)
  simp only [Function.comp, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [h1.fderiv_eq, h2]
  congr 1
  funext i
  exact (hder t i).symm

/-- the criterion on open subsets of `ℝ^d` -/
lemma kform_smooth {V : Set (Rn d)} (hV : IsOpen V) {A : (Rn d) → (Rn d) [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hA : PullSmooth (q + 1) V A) : ContDiffOn ℝ ∞ A V := by
  intro x₀ hx₀
  refine (contDiffAt_of_eval fun u => ?_).contDiffWithinAt
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV x₀ hx₀
  let χ : ContDiffBump x₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let w : Fin q → Rn d := Fin.tail u
  let F₀ : (Rn d) → (Rn d) →L[ℝ] ℝ := fun x => (A x).toContinuousLinearMap (Fin.cons 0 w) 0
  have hF₀ : ∀ x y, F₀ x y = A x (Fin.cons y w) := fun x y => by
    simp [F₀]
  let F : (Rn d) → (Rn d) →L[ℝ] ℝ := fun x => χ x • F₀ x
  have hsupp : tsupport χ ⊆ V := by
    rw [χ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by simp only [χ]; linarith)).trans hball
  have hFs : HasCompactSupport F := χ.hasCompactSupport.smul_right
  have hFc : CurveSmooth F := by
    intro c hc
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : c t ∈ V
    · have h1 := curve_local hV hA w hc ht
      have h2 : ContDiffAt ℝ ∞ (fun t => χ (c t)) t := (χ.contDiff.comp hc).contDiffAt
      refine (h2.mul h1).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      simp only [F, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hF₀]
    · have h1 : ∀ᶠ y in 𝓝 (c t), χ y = 0 :=
        notMem_tsupport_iff_eventuallyEq.1 fun h => ht (hsupp h)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hc.continuous.continuousAt.eventually h1] with s hs
      simp [F, hs]
  have hsm := oneform_smooth hFc hFs
  have h1 : ContDiffAt ℝ ∞ (fun x => F x (u 0)) x₀ :=
    (hsm.clm_apply contDiff_const).contDiffAt
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [χ.eventuallyEq_one] with x hx
  simp only [F, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hF₀, hx, Pi.one_apply, one_mul]
  rw [Fin.cons_self_tail]

end kform

section manifold
open OMA.S_mo_182129_c2 Manifold

variable {n m k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Euc n) X]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc m) M]

/-- pullback depends only on the germ of the map -/
lemma pb_congr (α : PointwiseForm n k X) {f g : M → X} {p : M} (h : f =ᶠ[𝓝 p] g) :
    pullback (m := m) f α p = pullback (m := m) g α p := by
  have h1 : (mfderiv (𝓡 m) (𝓡 n) f p : Euc m →L[ℝ] Euc n) = mfderiv (𝓡 m) (𝓡 n) g p :=
    h.mfderiv_eq
  have h2 : (α (f p) : Euc n [⋀^Fin k]→L[ℝ] ℝ) = α (g p) :=
    congrArg (β := Euc n [⋀^Fin k]→L[ℝ] ℝ) (fun x => (α x : Euc n [⋀^Fin k]→L[ℝ] ℝ))
      h.self_of_nhds
  exact congrArg₂ (fun (a : Euc n [⋀^Fin k]→L[ℝ] ℝ) (b : Euc m →L[ℝ] Euc n) =>
    a.compContinuousLinearMap b) h2 h1

/-- functoriality of the pullback -/
lemma pb_comp {l : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (Euc l) N]
    (α : PointwiseForm n k X) {f : M → X} {g : N → M} {p : N}
    (hf : MDifferentiableAt (𝓡 m) (𝓡 n) f (g p)) (hg : MDifferentiableAt (𝓡 l) (𝓡 m) g p) :
    pullback (m := l) (fun y => f (g y)) α p =
      pullback (m := l) g (pullback (m := m) f α) p := by
  have h : (mfderiv (𝓡 l) (𝓡 n) (f ∘ g) p : Euc l →L[ℝ] Euc n) =
      (mfderiv (𝓡 m) (𝓡 n) f (g p)).comp (mfderiv (𝓡 l) (𝓡 m) g p) := mfderiv_comp p hf hg
  change (α (f (g p))).compContinuousLinearMap (mfderiv (𝓡 l) (𝓡 n) (f ∘ g) p) = _
  rw [h]
  rfl

/-- pullback along a map between coordinate spaces -/
lemma pb_euc (β : Euc n → Euc n [⋀^Fin k]→L[ℝ] ℝ) (g : Euc m → Euc n) (p : Euc m) :
    pullback (m := m) (n := n) g β p =
      ((β (g p)).compContinuousLinearMap (fderiv ℝ g p) : Euc m [⋀^Fin k]→L[ℝ] ℝ) := by
  change (β (g p)).compContinuousLinearMap (mfderiv (𝓡 m) (𝓡 n) g p) = _
  rw [mfderiv_eq_fderiv]
  rfl

lemma inChart_self (β : PointwiseForm m k (Euc m)) (x₀ : Euc m) : inChart β x₀ = β := by
  funext y
  have h := pb_congr (m := m) β (f := (extChartAt (𝓡 m) x₀).symm) (g := fun z => z) (p := y)
    (Eventually.of_forall fun z => by rw [extChartAt_model_space_eq_id]; rfl)
  refine h.trans ?_
  refine (pb_euc β (fun z => z) y).trans ?_
  rw [fderiv_fun_id]
  rfl

lemma symm_mdiff [IsManifold (𝓡 n) ∞ X] (x₀ : X) {y : Euc n}
    (hy : y ∈ (extChartAt (𝓡 n) x₀).target) :
    ContMDiffAt (𝓡 n) (𝓡 n) ∞ (extChartAt (𝓡 n) x₀).symm y :=
  (contMDiffOn_extChartAt_symm x₀).contMDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hy)

/-- smooth forms have smooth pullbacks -/
lemma smooth_pullback [IsManifold (𝓡 n) ∞ X] [IsManifold (𝓡 m) ∞ M] {α : PointwiseForm n k X}
    (hα : IsSmoothForm α) {f : M → X} (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) :
    IsSmoothForm (n := m) (pullback (m := m) f α) := by
  intro p₀ y hy
  set ψ := extChartAt (𝓡 m) p₀ with hψ
  set φ := extChartAt (𝓡 n) (f (ψ.symm y)) with hφ
  have hTo : IsOpen ψ.target := isOpen_extChartAt_target p₀
  have hfψ : ∀ z ∈ ψ.target, ContMDiffAt (𝓡 m) (𝓡 n) ∞ (fun z => f (ψ.symm z)) z := fun z hz =>
    hf.contMDiffAt.comp z (symm_mdiff p₀ hz)
  have hsrc : f (ψ.symm y) ∈ φ.source := mem_extChartAt_source _
  have hnear : ∀ᶠ z in 𝓝 y, z ∈ ψ.target ∧ f (ψ.symm z) ∈ φ.source :=
    (show ∀ᶠ z in 𝓝 y, z ∈ ψ.target from hTo.mem_nhds hy).and ((hfψ y hy).continuousAt.eventually
      ((isOpen_extChartAt_source (I := 𝓡 n) (f (ψ.symm y))).mem_nhds hsrc))
  let g : Euc m → Euc n := fun z => φ (f (ψ.symm z))
  have hg : ∀ z, z ∈ ψ.target → f (ψ.symm z) ∈ φ.source → ContDiffAt ℝ ∞ g z := by
    intro z hz hz'
    apply ContMDiffAt.contDiffAt
    exact (contMDiffAt_extChartAt' (by rwa [hφ, extChartAt_source] at hz')).comp z (hfψ z hz)
  have hgy : g y ∈ φ.target := φ.map_source hsrc
  have hA : ContDiffAt ℝ ∞ (inChart α (f (ψ.symm y))) (g y) :=
    (hα (f (ψ.symm y))).contDiffAt ((isOpen_extChartAt_target _).mem_nhds hgy)
  refine ((contDiffAt_pull hA (hg y hy hsrc)).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hnear.eventually_nhds] with z hz
  obtain ⟨hz1, hz2⟩ := hz.self_of_nhds
  have e1 : inChart (pullback (m := m) f α) p₀ z =
      pullback (m := m) (fun z => f (ψ.symm z)) α z :=
    (pb_comp α (hf.mdifferentiableAt (by simp))
      ((symm_mdiff p₀ hz1).mdifferentiableAt (by simp))).symm
  have e2 : pullback (m := m) (fun z => f (ψ.symm z)) α z =
      pullback (m := m) (fun z => φ.symm (g z)) α z :=
    pb_congr α (hz.mono fun w hw => (φ.left_inv hw.2).symm)
  have e3 : pullback (m := m) (fun z => φ.symm (g z)) α z =
      pullback (m := m) (n := n) g (pullback (m := n) φ.symm α) z :=
    pb_comp α ((symm_mdiff _ (φ.map_source hz2)).mdifferentiableAt (by simp))
      ((hg z hz1 hz2).contMDiffAt.mdifferentiableAt (by simp))
  exact (e1.trans (e2.trans e3)).trans (pb_euc (inChart α (f (ψ.symm y))) g z)

/-- tests by smooth maps from `ℝ^k` alone already force smoothness -/
lemma smooth_of_pullbacks [IsManifold (𝓡 n) ∞ X] {q : ℕ} {α : PointwiseForm n (q + 1) X}
    (h : ∀ f : Euc (q + 1) → X, ContMDiff (𝓡 (q + 1)) (𝓡 n) ∞ f →
      IsSmoothForm (n := q + 1) (pullback (m := q + 1) f α)) : IsSmoothForm α := by
  intro x₀
  refine kform_smooth (isOpen_extChartAt_target x₀) fun g hg hgV => ?_
  have hf : ContMDiff (𝓡 (q + 1)) (𝓡 n) ∞ (fun p => (extChartAt (𝓡 n) x₀).symm (g p)) :=
    fun p => (symm_mdiff x₀ (hgV p)).comp p hg.contMDiff.contMDiffAt
  have h1 := h _ hf 0
  rw [inChart_self, extChartAt_model_space_eq_id, PartialEquiv.refl_target] at h1
  have e : (fun p => (inChart α x₀ (g p)).compContinuousLinearMap (fderiv ℝ g p)) =
      pullback (m := q + 1) (fun p => (extChartAt (𝓡 n) x₀).symm (g p)) α := by
    funext p
    refine Eq.symm (Eq.trans ?_ (pb_euc (inChart α x₀) g p))
    exact pb_comp α ((symm_mdiff x₀ (hgV p)).mdifferentiableAt (by simp))
      (hg.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
  rw [e]
  exact contDiffOn_univ.1 h1

end manifold

end M182

theorem OMA.solution : type_of% @OMA.S_mo_182129_c2.main := by
  intro k hk n X _ _ _ α
  refine ⟨fun hα m _ M _ _ _ _ _ f hf => M182.smooth_pullback hα hf, fun h => ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
  exact M182.smooth_of_pullbacks fun f hf => h (q + 1) le_rfl (OMA.S_mo_182129_c2.Euc (q + 1)) f hf

