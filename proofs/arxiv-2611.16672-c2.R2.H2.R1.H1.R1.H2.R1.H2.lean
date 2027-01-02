import OMAReductions.R_arxiv_2611_16672_c2_R2_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @Qwert-ly

/-!
# Smooth pullback of a flat function

Estimate the derivative of a flat function by taking a difference over a
short step and bounding the error by the local Lipschitz constant of the
derivative. Repeated mean value estimates then give bounds relative to
the distance to the compact set.

Keep these bounds together with differentiability at each successive
order. The product rule preserves them when the second factor and all
its derivatives have at most polynomial growth off the set. Applying
this fact to composition of continuous linear maps gives the chain rule
induction for the pullback.
-/

open Set Filter Metric
open scoped Topology ContDiff
open OMA.S_arxiv_2611_16672_c2

section

variable {n : ℕ} {D : Set (Space n)}
variable {E F V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]

private def FlatAtSet (D : Set (Space n)) (f : Space n → E) : Prop :=
  ∀ x ∈ D, ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ C * dist y x ^ (m + 1)

private def Rapid (D : Set (Space n)) (f : Space n → E) : Prop :=
  ∀ x ∈ D, ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ C * infDist y D ^ (m + 1)

private def Moderate (D : Set (Space n)) (g : Space n → F) : Prop :=
  ∀ x ∈ D, ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ y in 𝓝 x, y ∉ D → ‖g y‖ * infDist y D ^ (m + 1) ≤ C

private def Controlled (D : Set (Space n)) (g : Space n → F) : Prop :=
  (∀ x ∉ D, ContDiffAt ℝ ∞ g x) ∧ ∀ j : ℕ, Moderate D (iteratedFDeriv ℝ j g)

variable {f : Space n → E} {g : Space n → F}

omit [NormedSpace ℝ E] in
private lemma FlatAtSet.zero (h : FlatAtSet D f) {x : Space n} (hx : x ∈ D) :
    f x = 0 := by
  obtain ⟨C, _, hc⟩ := h x hx 0
  simpa using hc.self_of_nhds

omit [NormedSpace ℝ E] in
private lemma Rapid.flat (h : Rapid D f) : FlatAtSet D f := by
  intro x hx m
  obtain ⟨C, hC, hc⟩ := h x hx m
  refine ⟨C, hC, ?_⟩
  filter_upwards [hc] with y hy
  exact hy.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ infDist_nonneg (infDist_le_dist_of_mem hx) _) hC)

private lemma FlatAtSet.deriv_zero (h : FlatAtSet D f) {x : Space n} (hx : x ∈ D) :
    HasFDerivAt f (0 : Space n →L[ℝ] E) x := by
  obtain ⟨C, _, hc⟩ := h x hx 1
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hs : ∀ᶠ y in 𝓝 x, C * dist y x < ε :=
    (tendsto_order.1 ((show Continuous (fun y => C * dist y x) by fun_prop).tendsto x)).2
      ε (by simpa using hε)
  filter_upwards [hc, hs] with y hy he
  simp only [h.zero hx, sub_zero, zero_apply, ← dist_eq_norm]
  calc
    ‖f y‖ ≤ C * dist y x ^ (1 + 1) := hy
    _ = C * dist y x * dist y x := by ring
    _ ≤ ε * dist y x := mul_le_mul_of_nonneg_right he.le dist_nonneg

private lemma mean_bound {a b : Space n} {C : ℝ} {s : Set (Space n)}
    (hs : Convex ℝ s) (ha : a ∈ s) (hb : b ∈ s) (df : Differentiable ℝ f)
    (h : ∀ w ∈ s, ‖fderiv ℝ f w‖ ≤ C) :
    ‖f b - f a‖ ≤ C * dist b a := by
  rw [dist_eq_norm]
  apply hs.norm_image_sub_le_of_norm_fderiv_le (fun w _ => df w) h <;> assumption

private lemma local_bound {X : Type} [NormedAddCommGroup X] {u : Space n → X}
    (hu : Continuous u) (x : Space n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ r : ℝ, 0 < r ∧ ∀ y ∈ ball x r, ‖u y‖ ≤ C := by
  have h : ∀ᶠ y in 𝓝 x, ‖u y‖ < ‖u x‖ + 1 :=
    (tendsto_order.1 (hu.norm.tendsto x)).2 (‖u x‖ + 1) (by simp)
  obtain ⟨r, hr, he⟩ := Metric.eventually_nhds_iff.mp h
  exact ⟨‖u x‖ + 1, by positivity, r, hr, fun y hy => (@he y hy).le⟩

private lemma local_error (hf : ContDiff ℝ ∞ f) (x : Space n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ r : ℝ, 0 < r ∧ ∀ y ∈ ball x r, ∀ z ∈ ball x r,
      ‖f z - f y - fderiv ℝ f y (z - y)‖ ≤ B * dist z y * dist z y := by
  have h₁ : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have h₂ : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ f)) := h₁.fderiv_right (by simp)
  obtain ⟨B, hB, r, hr, hb⟩ := local_bound h₂.continuous x
  refine ⟨B, hB, r, hr, ?_⟩
  intro y hy z hz
  let L := fderiv ℝ f y
  let u := fun w => f w - L w
  have du (w) : HasFDerivAt u (fderiv ℝ f w - L) w :=
    ((hf.differentiable (by simp) w).hasFDerivAt.sub L.hasFDerivAt)
  have h : ‖u z - u y‖ ≤ B * dist z y * dist z y := by
    apply mean_bound ((convex_ball x r).inter (convex_closedBall y (dist z y)))
      ⟨hy, mem_closedBall_self dist_nonneg⟩ ⟨hz, mem_closedBall.mpr le_rfl⟩
      (fun w => (du w).differentiableAt)
    intro w hw
    rw [(du w).fderiv]
    exact (mean_bound (convex_ball x r) hy hw.1 (h₁.differentiable (by simp)) hb).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp hw.2) hB)
  rw [map_sub, show f z - f y - (fderiv ℝ f y z - fderiv ℝ f y y) = u z - u y by
    dsimp [u, L]
    abel]
  exact h

private lemma unit_bound (L : Space n →L[ℝ] E) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v, ‖v‖ = 1 → ‖L v‖ ≤ C) : ‖L‖ ≤ C := by
  apply L.opNorm_le_bound hC
  intro v
  by_cases hv : v = 0
  · simp [hv]
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have ht := h (‖v‖⁻¹ • v) (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne'])
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
    inv_mul_le_iff₀ hp, mul_comm] at ht
  exact ht

private lemma FlatAtSet.deriv (h : FlatAtSet D f) (hf : ContDiff ℝ ∞ f) :
    FlatAtSet D (fderiv ℝ f) := by
  intro x hx m
  obtain ⟨B, hB, r, hr, hb⟩ := local_error hf x
  obtain ⟨A, hA, ha⟩ := h x hx (m + 1 + m)
  obtain ⟨s, hs, ha'⟩ := Metric.eventually_nhds_iff.mp ha
  let p := m + 1
  have hpow : m + 1 + m + 1 = p + p := Nat.add_assoc (m + 1) m 1
  refine ⟨A * 2 ^ (p + p) + A + B, by positivity, ?_⟩
  filter_upwards [ball_mem_nhds x (show (0 : ℝ) < 1 by norm_num),
    ball_mem_nhds x (half_pos hr), ball_mem_nhds x (half_pos hs), ha] with y h1 hyr hys hy
  by_cases e : y = x
  · subst y
    rw [(h.deriv_zero hx).fderiv, norm_zero]
    positivity
  let t := dist y x ^ p
  have hd := dist_pos.mpr e
  have ht : 0 < t := pow_pos hd _
  have ht' : t ≤ dist y x := by
    change dist y x ^ (m + 1) ≤ _
    rw [pow_succ]
    exact mul_le_of_le_one_left hd.le (pow_le_one₀ hd.le (mem_ball.mp h1).le)
  replace hyr := mem_ball.mp hyr
  replace hys := mem_ball.mp hys
  refine unit_bound _ (by positivity) ?_
  intro v hv
  let z := y + t • v
  have dz : z - y = t • v := add_sub_cancel_left _ _
  have dy : dist z y = t := by
    rw [dist_eq_norm, dz, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos ht]
  have dx : dist z x ≤ 2 * dist y x := by linarith [dist_triangle z y x]
  have hz := @ha' z (by linarith)
  rw [hpow, pow_add] at hy
  rw [hpow] at hz
  have hz' : ‖f z‖ ≤ A * 2 ^ (p + p) * (t * t) := by
    refine hz.trans ?_
    dsimp only [t]
    rw [mul_assoc, ← pow_add, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg dx _) hA
  have err := hb y (mem_ball.mpr (by linarith)) z (mem_ball.mpr (by linarith))
  rw [dy] at err
  have H := norm_sub_le (f z - f y) (f z - f y - fderiv ℝ f y (z - y))
  rw [sub_sub_cancel, dz, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at H
  apply le_of_mul_le_mul_left _ ht
  change t * ‖fderiv ℝ f y v‖ ≤ t * ((A * 2 ^ (p + p) + A + B) * t)
  calc
    _ ≤ ‖f z - f y‖ + ‖f z - f y - fderiv ℝ f y (z - y)‖ := by
      rw [dz, map_smul]
      exact H
    _ ≤ (A * 2 ^ (p + p) * (t * t) + A * (t * t)) + B * t * t :=
      add_le_add ((norm_sub_le _ _).trans (add_le_add hz' hy)) err
    _ = _ := by ring

private lemma near_bounds (m : ℕ) (hf : ContDiff ℝ ∞ f) (h : FlatAtSet D f)
    (x : Space n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ r : ℝ, 0 < r ∧ ∀ a ∈ D, a ∈ ball x r →
      ∀ z ∈ ball x r, ‖f z‖ ≤ C * dist z a ^ m := by
  induction m generalizing E with
  | zero =>
    obtain ⟨C, hC, r, hr, hc⟩ := local_bound hf.continuous x
    refine ⟨C, hC, r, hr, fun _ _ _ z hz => ?_⟩
    simpa using hc z hz
  | succ m ih =>
    obtain ⟨C, hC, r, hr, hc⟩ :=
      ih (hf.fderiv_right (by simp) : ContDiff ℝ ∞ (fderiv ℝ f)) (h.deriv hf)
    refine ⟨C, hC, r, hr, ?_⟩
    intro a ha hax z hz
    rw [pow_succ, ← mul_assoc, ← sub_zero (f z), ← h.zero ha]
    apply mean_bound ((convex_ball x r).inter (convex_closedBall a (dist z a)))
      ⟨hax, mem_closedBall_self dist_nonneg⟩ ⟨hz, mem_closedBall.mpr le_rfl⟩
      (hf.differentiable (by simp))
    intro w hw
    exact (hc a ha hax w hw.1).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp hw.2) m) hC)

private lemma Rapid.pullback {G : Space n → Space n} (hd : IsCompact D)
    {L : ℝ} (hl : 0 ≤ L) (lip : ∀ x y, dist (G x) (G y) ≤ L * dist x y)
    (hfix : EqOn G id D) (hf : ContDiff ℝ ∞ f) (h : FlatAtSet D f) :
    Rapid D (f ∘ G) := by
  intro x hx m
  obtain ⟨C, hC, r, hr, hc⟩ := near_bounds (m + 1) hf h x
  refine ⟨C * L ^ (m + 1), by positivity, ?_⟩
  have he : ∀ᶠ y in 𝓝 x, L * dist y x < r :=
    (tendsto_order.1 ((show Continuous (fun y => L * dist y x) by fun_prop).tendsto x)).2
      r (by simpa using hr)
  filter_upwards [he, ball_mem_nhds x (half_pos hr)] with y hy hy'
  obtain ⟨a, ha, ea⟩ := hd.exists_infDist_eq_dist (show D.Nonempty from ⟨x, hx⟩) y
  have hya : dist y a ≤ dist y x := by
    rw [← ea]
    exact infDist_le_dist_of_mem hx
  have hax : a ∈ ball x r := by
    rw [mem_ball]
    linarith [dist_triangle a y x, dist_comm y a, mem_ball.mp hy']
  have bound (w) (hw : w ∈ D) : dist (G y) w ≤ L * dist y w := by
    simpa only [show G w = w from hfix hw] using lip y w
  refine (hc a ha hax (G y) (mem_ball.mpr ((bound x hx).trans_lt hy))).trans ?_
  rw [mul_assoc, ← mul_pow, ea]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (bound a ha) _) hC

private lemma Controlled.base (hg : Controlled D g) : Moderate D g := by
  intro x hx
  obtain ⟨m, C, hC, hc⟩ := hg.2 0 x hx
  refine ⟨m, C, hC, ?_⟩
  filter_upwards [hc] with y hy
  intro he
  simpa using hy he

private lemma Controlled.deriv (hg : Controlled D g) :
    Controlled D (fderiv ℝ g) := by
  refine ⟨fun x hx => (hg.1 x hx).fderiv_right (by simp), ?_⟩
  intro j x hx
  obtain ⟨m, C, hC, hc⟩ := hg.2 (j + 1) x hx
  refine ⟨m, C, hC, ?_⟩
  filter_upwards [hc] with y hy
  intro he
  rw [norm_iteratedFDeriv_fderiv]
  exact hy he

omit [NormedSpace ℝ E] in
private lemma Rapid.add {u : Space n → E} (h : Rapid D f) (hu : Rapid D u) :
    Rapid D (fun y => f y + u y) := by
  intro x hx m
  obtain ⟨A, hA, ha⟩ := h x hx m
  obtain ⟨B, hB, hb⟩ := hu x hx m
  refine ⟨A + B, add_nonneg hA hB, ?_⟩
  filter_upwards [ha, hb] with y hy hz
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add hy hz)

private lemma Rapid.bilin (B : E →L[ℝ] F →L[ℝ] V)
    (h : Rapid D f) (hg : Moderate D g) : Rapid D (fun y => B (f y) (g y)) := by
  intro x hx m
  obtain ⟨j, A, hA, ha⟩ := hg x hx
  obtain ⟨C, hC, hc⟩ := h x hx (m + 1 + j)
  refine ⟨‖B‖ * C * A, by positivity, ?_⟩
  filter_upwards [ha, hc] with y hy hz
  have hp : 0 ≤ infDist y D := infDist_nonneg
  by_cases he : y ∈ D
  · rw [h.flat.zero he, map_zero, zero_apply, norm_zero]
    positivity
  calc
    ‖B (f y) (g y)‖ ≤ ‖B‖ * ‖f y‖ * ‖g y‖ :=
      ((B (f y)).le_opNorm (g y)).trans
        (mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _))
    _ ≤ ‖B‖ * (C * infDist y D ^ (m + 1 + j + 1)) * ‖g y‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (norm_nonneg B)) (norm_nonneg _)
    _ = ‖B‖ * C * (‖g y‖ * infDist y D ^ (j + 1)) * infDist y D ^ (m + 1) := by
      rw [Nat.add_assoc (m + 1) j 1, pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hy he) (by positivity)) (pow_nonneg hp _)

-- At depth zero only the estimate is needed. One more level gives continuity.
private def Decay (D : Set (Space n)) :
    ℕ → ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W], (Space n → W) → Prop
  | 0, _, _, _, u => Rapid D u
  | k + 1, _, _, _, u =>
    Rapid D u ∧ Differentiable ℝ u ∧ Decay D k (fderiv ℝ u)

private lemma Decay.smooth (k : ℕ) (h : Decay D (k + 1) f) : ContDiff ℝ k f := by
  induction k generalizing E with
  | zero =>
    rw [Decay] at h
    exact contDiff_zero.mpr h.2.1.continuous
  | succ k ih =>
    rw [Decay] at h
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    exact ⟨h.2.1, by simp, ih h.2.2⟩

private lemma Decay.add (k : ℕ) {u : Space n → E} (h : Decay D k f) (hu : Decay D k u) :
    Decay D k (fun y => f y + u y) := by
  induction k generalizing E with
  | zero =>
    rw [Decay] at h hu ⊢
    exact h.add hu
  | succ k ih =>
    rw [Decay] at h hu ⊢
    refine ⟨h.1.add hu.1, h.2.1.add hu.2.1, ?_⟩
    have eq : fderiv ℝ (fun y => f y + u y) =
        fun y => fderiv ℝ f y + fderiv ℝ u y :=
      funext fun y => ((h.2.1 y).hasFDerivAt.add (hu.2.1 y).hasFDerivAt).fderiv
    rw [eq]
    exact ih h.2.2 hu.2.2

private lemma Decay.lower (k : ℕ) (h : Decay D (k + 1) f) : Decay D k f := by
  induction k generalizing E with
  | zero =>
    dsimp only [Decay] at h ⊢
    exact h.1
  | succ k ih =>
    dsimp only [Decay] at h ⊢
    exact ⟨h.1, h.2.1, ih h.2.2⟩

private lemma Decay.bilin (k : ℕ) (B : E →L[ℝ] F →L[ℝ] V)
    (h : Decay D k f) (hg : Controlled D g) :
    Decay D k (fun y => B (f y) (g y)) := by
  induction k generalizing E F V with
  | zero =>
    rw [Decay] at h ⊢
    exact h.bilin B hg.base
  | succ k ih =>
    have lo := h.lower k
    rw [Decay] at h ⊢
    have fast := h.1.bilin B hg.base
    let S : E →L[ℝ] (Space n →L[ℝ] F) →L[ℝ] Space n →L[ℝ] V :=
      (ContinuousLinearMap.compL ℝ (Space n) F V).comp B
    let T : (Space n →L[ℝ] E) →L[ℝ] F →L[ℝ] Space n →L[ℝ] V :=
      ((ContinuousLinearMap.compL ℝ (Space n) E V).comp B.flip).flip
    have d (x : Space n) : HasFDerivAt (fun y => B (f y) (g y))
        (S (f x) (fderiv ℝ g x) + T (fderiv ℝ f x) (g x)) x := by
      by_cases hx : x ∈ D
      · rw [h.1.flat.zero hx, (h.1.flat.deriv_zero hx).fderiv, map_zero, map_zero,
          zero_apply, zero_apply, add_zero]
        exact fast.flat.deriv_zero hx
      have dg := ((hg.1 x hx).differentiableAt (by simp)).hasFDerivAt
      have df := B.hasFDerivAt.comp x (h.2.1 x).hasFDerivAt
      exact df.clm_apply dg
    refine ⟨fast, fun x => (d x).differentiableAt, ?_⟩
    have eq := funext fun x => (d x).fderiv
    rw [eq]
    exact Decay.add k (ih S lo hg.deriv) (ih T h.2.2 hg)

private lemma pullback_decay {G : Space n → Space n} (hd : IsCompact D)
    {L : ℝ} (hl : 0 ≤ L) (lip : ∀ x y, dist (G x) (G y) ≤ L * dist x y)
    (hfix : EqOn G id D) (hg : Controlled D G) (k : ℕ) (hf : ContDiff ℝ ∞ f)
    (h : FlatAtSet D f) : Decay D k (f ∘ G) := by
  induction k generalizing E with
  | zero =>
    rw [Decay]
    exact Rapid.pullback hd hl lip hfix hf h
  | succ k ih =>
    rw [Decay]
    have fast := Rapid.pullback hd hl lip hfix hf h
    have d (x : Space n) : HasFDerivAt (f ∘ G)
        ((fderiv ℝ f (G x)).comp (fderiv ℝ G x)) x := by
      by_cases hx : x ∈ D
      · rw [show G x = x from hfix hx, (h.deriv_zero hx).fderiv,
          ContinuousLinearMap.zero_comp]
        exact fast.flat.deriv_zero hx
      exact (hf.differentiable (by simp) (G x)).hasFDerivAt.comp x
        ((hg.1 x hx).differentiableAt (by simp)).hasFDerivAt
    refine ⟨fast, fun x => (d x).differentiableAt, ?_⟩
    have eq := funext fun x => (d x).fderiv
    rw [eq]
    exact Decay.bilin k (ContinuousLinearMap.compL ℝ (Space n) (Space n) E)
      (ih (hf.fderiv_right (by simp)) (h.deriv hf)) hg.deriv

end

theorem OMA.solution : OMA.R_arxiv_2611_16672_c2_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro n D hd G hfix lip smooth growth f hf flat
  obtain ⟨L, hl, hL⟩ := lip
  have hg : Controlled D G := by
    refine ⟨smooth, ?_⟩
    intro j x hx
    obtain ⟨m, C, hc⟩ := growth j
    refine ⟨m, max C 0, le_max_right _ _, ?_⟩
    filter_upwards [ball_mem_nhds x (show (0 : ℝ) < 1 by norm_num)] with y hy
    intro he
    exact (hc y he ((infDist_le_dist_of_mem hx).trans_lt (mem_ball.mp hy))).trans
      (le_max_left _ _)
  apply contDiff_infty.mpr
  intro k
  exact Decay.smooth k (pullback_decay hd hl hL hfix hg (k + 1) hf flat)
