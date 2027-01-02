import OMAStatements.S_mo_420024_c2
import Mathlib

/-!
Proof of mo-420024-c2. Source of the argument: own proof, by the strict maximum principle with the
barriers `|x|^m`. The question is https://mathoverflow.net/questions/420024; the radial solutions that
show optimality come from the asker's spherical harmonics computation there.

Write `σ* = (N-1)/(γ+1) - 1`; then `L |x|^m = (γ+1) m (m + σ*) |x|^(m-2)`.
If `σ* < 0`, the gradient bound gives `φ = O(|x|^s)` with `0 < s < -σ*`, and for `s < m < -σ*` the
function `φ - ε |x|^m` is a strict subsolution that is `≤ 0` on the boundary and near infinity.
If `σ* ≥ 0`, then `σ > 0` and `φ` has a limit `c` at infinity with `|φ - c| ≤ K |x|^(-σ)`; for
`σ* < m < σ` the function `|x|^(-m)` is a strict subsolution, and comparison of `c - φ` with
`δ |x|^(-m)` excludes `c > 0`; then `φ + ε |x|^(-m)` gives `φ ≤ 0`. Apply both to `-φ` too.
-/

open Filter Topology OMA.S_mo_420024_c2

namespace C2aux

variable {N : ℕ}

lemma second_deriv_nonpos {g : ℝ → ℝ} {a : ℝ} (h : IsLocalMax g a) (hc : ContinuousAt g a) :
    deriv (deriv g) a ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hmin := isLocalMin_of_deriv_deriv_pos hpos h.deriv_eq_zero hc
  have he : g =ᶠ[𝓝 a] fun _ => g a := by
    filter_upwards [h, hmin] with y h1 h2
    exact le_antisymm h1 h2
  have h2 : deriv g =ᶠ[𝓝 a] deriv (fun _ => g a) := he.deriv
  have h3 := h2.deriv_eq
  simp at h3
  linarith

/-- The Hessian. -/
noncomputable def H (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ u) x

lemma ev_diff {u : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hu : ContDiffAt ℝ 2 u x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y := by
  filter_upwards [hu.eventually (by simp)] with y hy
  exact hy.differentiableAt (by simp)

lemma hasH {u : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hu : ContDiffAt ℝ 2 u x) : HasFDerivAt (fderiv ℝ u) (H u x) x := by
  have : ContDiffAt ℝ 1 (fderiv ℝ u) x := hu.fderiv_right (by norm_num)
  exact (this.differentiableAt (by simp)).hasFDerivAt

lemma line_second {u : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hu : ContDiffAt ℝ 2 u x) (w : EuclideanSpace ℝ (Fin N)) :
    deriv (deriv (fun t : ℝ => u (x + t • w))) 0 = H u x w w := by
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • w) w t := by
    intro t
    simpa using ((hasDerivAt_id t).smul_const w).const_add x
  have hc : Tendsto (fun t : ℝ => x + t • w) (𝓝 0) (𝓝 x) := by
    have := (hl 0).continuousAt
    simpa [ContinuousAt] using this
  have h1 : deriv (fun t : ℝ => u (x + t • w)) =ᶠ[𝓝 0] fun t => fderiv ℝ u (x + t • w) w := by
    filter_upwards [hc.eventually (ev_diff hu)] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hl t)).deriv
  rw [h1.deriv_eq]
  have h2 : HasFDerivAt (fderiv ℝ u) (H u x) (x + (0 : ℝ) • w) := by simpa using hasH hu
  have h3 := h2.comp_hasDerivAt (0 : ℝ) (hl 0)
  have h4 := h3.clm_apply (hasDerivAt_const (0 : ℝ) w)
  simpa using h4.deriv

lemma H_nonpos {u : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hu : ContDiffAt ℝ 2 u x) (hm : IsLocalMax u x) (w : EuclideanSpace ℝ (Fin N)) :
    H u x w w ≤ 0 := by
  rw [← line_second hu w]
  have hc : ContinuousAt (fun t : ℝ => x + t • w) 0 := by fun_prop
  have hx : x + (0 : ℝ) • w = x := by simp
  apply second_deriv_nonpos
  · have h1 : Tendsto (fun t : ℝ => x + t • w) (𝓝 0) (𝓝 x) := by
      simpa [ContinuousAt] using hc
    have := h1.eventually hm
    filter_upwards [this] with t ht
    simpa using ht
  · have h1 : ContinuousAt u (x + (0 : ℝ) • w) := by rw [hx]; exact hu.continuousAt
    exact ContinuousAt.comp (f := fun t : ℝ => x + t • w) h1 hc

lemma pd_pd {u : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hu : ContDiffAt ℝ 2 u x) (i j : Fin N) :
    pd i (pd j u) x = H u x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have h4 := (hasH hu).clm_apply
    (hasFDerivAt_const (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin N)) x)
  have h5 : fderiv ℝ (pd j u) x = _ := h4.fderiv
  unfold pd at h5 ⊢
  rw [h5]
  simp

lemma sum_single (x : EuclideanSpace ℝ (Fin N)) :
    ∑ i, x i • (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin N)) = x := by
  have := (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr x
  simpa using this

lemma B_left (B : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)
    (x v : EuclideanSpace ℝ (Fin N)) :
    ∑ i, x i * B (EuclideanSpace.single i 1) v = B x v := by
  conv_rhs => rw [← sum_single x]
  simp

lemma B_right (B : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)
    (x v : EuclideanSpace ℝ (Fin N)) :
    ∑ i, x i * B v (EuclideanSpace.single i 1) = B v x := by
  conv_rhs => rw [← sum_single x]
  simp

lemma L_eq {u : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hu : ContDiffAt ℝ 2 u x) (γ : ℝ) :
    L γ u x = ∑ i, H u x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
      + γ / ‖x‖ ^ 2 * H u x x x := by
  unfold L
  simp only [pd_pd hu]
  congr 1
  have h1 : ∀ i, ∑ j, x i * x j / ‖x‖ ^ 2 *
      H u x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      = (‖x‖ ^ 2)⁻¹ * (x i * H u x (EuclideanSpace.single i 1) x) := by
    intro i
    rw [← B_right (H u x) x (EuclideanSpace.single i 1), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [h1]
  rw [← Finset.mul_sum, B_left]
  ring

lemma L_nonpos {u : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hu : ContDiffAt ℝ 2 u x) (hx : x ≠ 0) (hm : IsLocalMax u x) {γ : ℝ} (hγ : -1 < γ) :
    L γ u x ≤ 0 := by
  rw [L_eq hu]
  set s : ℝ := √(1 + γ) - 1 with hs
  have hs2 : 2 * s + s ^ 2 = γ := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + γ by linarith)
    rw [hs]; nlinarith
  have hn : ‖x‖ ^ 2 ≠ 0 := by positivity
  have hns : ∑ i, x i * x i = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]; ring
  have key : ∑ i, H u x (EuclideanSpace.single i 1 + (s * x i / ‖x‖ ^ 2) • x)
      (EuclideanSpace.single i 1 + (s * x i / ‖x‖ ^ 2) • x)
      = ∑ i, H u x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
      + γ / ‖x‖ ^ 2 * H u x x x := by
    have h1 : ∀ i, H u x (EuclideanSpace.single i 1 + (s * x i / ‖x‖ ^ 2) • x)
      (EuclideanSpace.single i 1 + (s * x i / ‖x‖ ^ 2) • x)
      = H u x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
        + s / ‖x‖ ^ 2 * (x i * H u x (EuclideanSpace.single i 1) x)
        + s / ‖x‖ ^ 2 * (x i * H u x x (EuclideanSpace.single i 1))
        + s ^ 2 / (‖x‖ ^ 2) ^ 2 * H u x x x * (x i * x i) := by
      intro i
      simp only [map_add, map_smul, add_apply, smul_apply,
        smul_eq_mul]
      ring
    simp only [h1, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, B_left, B_right, hns, ← hs2]
    field_simp
    ring
  rw [← key]
  exact Finset.sum_nonpos fun i _ => H_nonpos hu hm _

/-- Strict maximum principle, up to infinity. -/
lemma max_principle {Ω : Set (EuclideanSpace ℝ (Fin N))} (ho : IsOpen Ω)
    (h0 : (0 : EuclideanSpace ℝ (Fin N)) ∉ closure Ω)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiffOn ℝ 2 u Ω) (hc : ContinuousOn u (closure Ω))
    {γ : ℝ} (hγ : -1 < γ) (hL : ∀ x ∈ Ω, 0 < L γ u x) {M R : ℝ}
    (hb : ∀ x ∈ frontier Ω, u x ≤ M) (hinf : ∀ x ∈ Ω, R ≤ ‖x‖ → u x ≤ M) :
    ∀ x ∈ Ω, u x ≤ M := by
  intro x1 hx1
  by_contra hcon
  push Not at hcon
  have hK : IsCompact (closure Ω ∩ Metric.closedBall 0 (max R ‖x1‖)) :=
    (isCompact_closedBall _ _).inter_left isClosed_closure
  have hx1K : x1 ∈ closure Ω ∩ Metric.closedBall 0 (max R ‖x1‖) :=
    ⟨subset_closure hx1, by simp⟩
  obtain ⟨z, hzK, hz⟩ := hK.exists_isMaxOn ⟨x1, hx1K⟩ (hc.mono Set.inter_subset_left)
  have hz1 : M < u z := lt_of_lt_of_le hcon (hz hx1K)
  have hzΩ : z ∈ Ω := by
    by_contra hn
    have : z ∈ frontier Ω := by
      rw [ho.frontier_eq]; exact ⟨hzK.1, hn⟩
    linarith [hb z this]
  have hzR : ‖z‖ < R := by
    by_contra hn
    push Not at hn
    linarith [hinf z hzΩ hn]
  have hn : Ω ∩ Metric.ball 0 R ∈ 𝓝 z :=
    (ho.inter Metric.isOpen_ball).mem_nhds ⟨hzΩ, by simpa using hzR⟩
  have hm : IsLocalMax u z := by
    filter_upwards [hn] with y hy
    refine hz ⟨subset_closure hy.1, ?_⟩
    have := hy.2
    simp only [Metric.mem_ball, dist_zero_right] at this
    simp [this.le]
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact h0 hzK.1
  have := L_nonpos (hu.contDiffAt (ho.mem_nhds hzΩ)) hz0 hm hγ
  linarith [hL z hzΩ]

lemma L_comb {φ h : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hφ : ContDiffAt ℝ 2 φ x) (hh : ContDiffAt ℝ 2 h x) (γ a b c : ℝ) :
    L γ (fun y => a * φ y + b * h y + c) x = a * L γ φ x + b * L γ h x := by
  have hs : ContDiffAt ℝ 2 (fun y => a * φ y + b * h y + c) x :=
    ((contDiffAt_const.mul hφ).add (contDiffAt_const.mul hh)).add contDiffAt_const
  have hH : H (fun y => a * φ y + b * h y + c) x = a • H φ x + b • H h x := by
    have h1 : fderiv ℝ (fun y => a * φ y + b * h y + c) =ᶠ[𝓝 x]
        fun y => a • fderiv ℝ φ y + b • fderiv ℝ h y := by
      filter_upwards [ev_diff hφ, ev_diff hh] with y h1 h2
      exact (((h1.hasFDerivAt.const_mul a).add (h2.hasFDerivAt.const_mul b)).add_const c).fderiv
    unfold H
    rw [h1.fderiv_eq]
    exact (((hasH hφ).const_smul a).add ((hasH hh).const_smul b)).fderiv
  rw [L_eq hs, L_eq hφ, L_eq hh, hH]
  simp only [add_apply, smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

lemma hasFDerivAt_rpow_norm {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) (p : ℝ) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) => ‖y‖ ^ p)
      ((p * ‖x‖ ^ (p - 2)) • innerSL ℝ x) x := by
  have h1 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 := h1.rpow_const (p := p / 2) (Or.inl (by positivity))
  have e1 : ∀ (y : EuclideanSpace ℝ (Fin N)) (q : ℝ), (‖y‖ ^ 2) ^ (q / 2) = ‖y‖ ^ q := by
    intro y q
    rw [← Real.rpow_natCast_mul (norm_nonneg y)]
    congr 1
    push_cast; ring
  have e2 : (‖x‖ ^ 2) ^ (p / 2 - 1) = ‖x‖ ^ (p - 2) := by
    rw [← e1 x (p - 2)]; congr 1; ring
  simp only [e1, e2] at h2
  refine h2.congr_fderiv ?_
  ext v
  simp
  ring

lemma hasFDerivAt_log_norm {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) => Real.log ‖y‖)
      ((1 * ‖x‖ ^ ((0 : ℝ) - 2)) • innerSL ℝ x) x := by
  have h1 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 := (h1.log (by positivity)).const_mul (1 / 2 : ℝ)
  have e1 : (fun y : EuclideanSpace ℝ (Fin N) => Real.log ‖y‖)
      = fun y => (1 / 2 : ℝ) * Real.log (‖y‖ ^ 2) := by
    funext y; rw [Real.log_pow]; push_cast; ring
  have e2 : ‖x‖ ^ ((0 : ℝ) - 2) = (‖x‖ ^ 2)⁻¹ := by
    rw [zero_sub, Real.rpow_neg (norm_nonneg x)]
    congr 1
    exact_mod_cast Real.rpow_natCast ‖x‖ 2
  rw [e1, e2]
  refine h2.congr_fderiv ?_
  ext v
  simp
  ring

lemma L_radial {h : EuclideanSpace ℝ (Fin N) → ℝ} {a p : ℝ}
    (hd : ∀ y : EuclideanSpace ℝ (Fin N), y ≠ 0 →
      HasFDerivAt h ((a * ‖y‖ ^ p) • innerSL ℝ y) y)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) (hh : ContDiffAt ℝ 2 h x) (γ : ℝ) :
    L γ h x = a * ‖x‖ ^ p * ((p + N) + γ * (p + 1)) := by
  have hpos : 0 < ‖x‖ := by positivity
  have h1 : fderiv ℝ h =ᶠ[𝓝 x] fun y => (a * ‖y‖ ^ p) • innerSL ℝ y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (hd y hy).fderiv
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) => innerSL ℝ y)
      (innerSL ℝ : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) x :=
    (innerSL ℝ : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).hasFDerivAt
  have h3 := ((hasFDerivAt_rpow_norm hx p).const_mul a).smul h2
  have hH : ∀ u v, H h x u v = a * (p * ‖x‖ ^ (p - 2)) * inner ℝ x u * inner ℝ x v
      + a * ‖x‖ ^ p * inner ℝ u v := by
    intro u v
    unfold H
    rw [h1.fderiv_eq]
    have := h3.fderiv
    erw [this]
    change (a * ‖x‖ ^ p) * inner ℝ u v
      + (a * ((p * ‖x‖ ^ (p - 2)) * inner ℝ x u)) * inner ℝ x v = _
    ring
  have hns : ∑ i, x i * x i = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]; ring
  have e2 : ‖x‖ ^ (p - 2) * ‖x‖ ^ 2 = ‖x‖ ^ p := by
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_add hpos]; congr 1; push_cast; ring
  rw [L_eq hh, hH]
  simp only [hH, real_inner_self_eq_norm_sq]
  have h5 : ∀ i : Fin N, a * (p * ‖x‖ ^ (p - 2)) * inner ℝ x (EuclideanSpace.single i (1 : ℝ))
      * inner ℝ x (EuclideanSpace.single i (1 : ℝ))
      + a * ‖x‖ ^ p * ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin N))‖ ^ 2
      = a * (p * ‖x‖ ^ (p - 2)) * (x i * x i) + a * ‖x‖ ^ p := by
    intro i
    simp [EuclideanSpace.inner_single_right]
    ring
  simp only [h5, Finset.sum_add_distrib, ← Finset.mul_sum, hns]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← e2]
  field_simp

lemma contDiffAt_rpow_norm {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) (p : ℝ)
    (n : WithTop ℕ∞) : ContDiffAt ℝ n (fun y : EuclideanSpace ℝ (Fin N) => ‖y‖ ^ p) x :=
  (contDiffAt_norm ℝ hx).rpow_const_of_ne (by positivity)

lemma contDiffAt_log_norm {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0)
    (n : WithTop ℕ∞) : ContDiffAt ℝ n (fun y : EuclideanSpace ℝ (Fin N) => Real.log ‖y‖) x :=
  (contDiffAt_norm ℝ hx).log (by positivity)

lemma L_rpow {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) (m γ : ℝ) :
    L γ (fun y : EuclideanSpace ℝ (Fin N) => ‖y‖ ^ m) x
      = m * ‖x‖ ^ (m - 2) * ((γ + 1) * (m - 1) + (N - 1)) := by
  rw [L_radial (fun y hy => hasFDerivAt_rpow_norm hy m) hx (contDiffAt_rpow_norm hx m 2)]
  ring

lemma L_log {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) (γ : ℝ) :
    L γ (fun y : EuclideanSpace ℝ (Fin N) => Real.log ‖y‖) x
      = ‖x‖ ^ ((0 : ℝ) - 2) * ((N - 1) - (γ + 1)) := by
  rw [L_radial (fun y hy => hasFDerivAt_log_norm hy) hx (contDiffAt_log_norm hx 2)]
  ring

end C2aux

namespace C2aux

variable {N : ℕ}

lemma radial_growth {φ : EuclideanSpace ℝ (Fin N) → ℝ} {ρ C σ : ℝ} (hρ : 0 < ρ)
    (hd : ∀ y, ρ ≤ ‖y‖ → DifferentiableAt ℝ φ y)
    (hg : ∀ y, ρ ≤ ‖y‖ → ‖fderiv ℝ φ y‖ ≤ C * ‖y‖ ^ (-σ - 1)) (hσ : σ ≠ 0)
    {x : EuclideanSpace ℝ (Fin N)} (hx : ρ ≤ ‖x‖) {t : ℝ} (ht : 1 ≤ t) :
    |φ (t • x) - φ x| ≤ C * ‖x‖ ^ (-σ) * ((1 - t ^ (-σ)) / σ) := by
  have hxp : 0 < ‖x‖ := lt_of_lt_of_le hρ hx
  have hn : ∀ s : ℝ, 1 ≤ s → ρ ≤ ‖s • x‖ := by
    intro s hs
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
    nlinarith
  have hD : ∀ s : ℝ, 1 ≤ s →
      HasDerivAt (fun s : ℝ => φ (s • x) - φ x) (fderiv ℝ φ (s • x) x) s := by
    intro s hs
    have h1 : HasDerivAt (fun s : ℝ => s • x) x s := by
      simpa using (hasDerivAt_id s).smul_const x
    exact ((hd _ (hn s hs)).hasFDerivAt.comp_hasDerivAt s h1).sub_const _
  have hB : ∀ s : ℝ, 1 ≤ s →
      HasDerivAt (fun s : ℝ => C * ‖x‖ ^ (-σ) * ((1 - s ^ (-σ)) / σ))
        (C * ‖x‖ ^ (-σ) * s ^ (-σ - 1)) s := by
    intro s hs
    have h1 := (((Real.hasDerivAt_rpow_const (x := s) (p := -σ)
      (Or.inl (by linarith))).const_sub 1).div_const σ).const_mul (C * ‖x‖ ^ (-σ))
    refine h1.congr_deriv ?_
    field_simp
  have := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 1) (b := t)
    (f := fun s : ℝ => φ (s • x) - φ x) (f' := fun s => fderiv ℝ φ (s • x) x)
    (B := fun s : ℝ => C * ‖x‖ ^ (-σ) * ((1 - s ^ (-σ)) / σ))
    (B' := fun s => C * ‖x‖ ^ (-σ) * s ^ (-σ - 1))
    (fun s hs => (hD s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hD s hs.1).hasDerivWithinAt) (by simp)
    (fun s hs => (hB s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hB s hs.1).hasDerivWithinAt) ?_ (x := t) ⟨ht, le_refl t⟩
  · simpa using this
  · intro s hs
    have hs0 : 0 < s := by linarith [hs.1]
    calc ‖fderiv ℝ φ (s • x) x‖ ≤ ‖fderiv ℝ φ (s • x)‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ‖s • x‖ ^ (-σ - 1) * ‖x‖ := by gcongr; exact hg _ (hn s hs.1)
      _ = C * ‖x‖ ^ (-σ) * s ^ (-σ - 1) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0, Real.mul_rpow hs0.le hxp.le]
        have : ‖x‖ ^ (-σ) = ‖x‖ ^ (-σ - 1) * ‖x‖ := by
          rw [← Real.rpow_add_one hxp.ne']; congr 1; ring
        rw [this]; ring

lemma sphere_step {φ : EuclideanSpace ℝ (Fin N) → ℝ} {ρ C σ : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hd : ∀ y, ρ ≤ ‖y‖ → DifferentiableAt ℝ φ y)
    (hg : ∀ y, ρ ≤ ‖y‖ → ‖fderiv ℝ φ y‖ ≤ C * ‖y‖ ^ (-σ - 1)) (hσ : 0 < σ)
    {x y : EuclideanSpace ℝ (Fin N)} {r : ℝ} (hr : 2 * ρ ≤ r) (hx : ‖x‖ = r) (hy : ‖y‖ = r)
    (hxy : 0 ≤ inner ℝ x y) :
    |φ y - φ x| ≤ C * (1 / 2 : ℝ) ^ (-σ - 1) * 2 * r ^ (-σ) := by
  have hr0 : 0 < r := by linarith
  have hseg : ∀ z ∈ segment ℝ x y, r / 2 ≤ ‖z‖ := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    have h1 : ‖a • x + b • y‖ ^ 2 = a ^ 2 * r ^ 2 + 2 * (a * b * inner ℝ x y) + b ^ 2 * r ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, hx, hy,
        mul_pow, mul_pow]
      simp
      ring
    have h2 : 0 ≤ a * b * inner ℝ x y := by positivity
    have h3 : 1 / 4 ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    have h4 : (r / 2) ^ 2 ≤ ‖a • x + b • y‖ ^ 2 := by
      rw [h1]; nlinarith [sq_nonneg r, mul_le_mul_of_nonneg_right h3 (sq_nonneg r)]
    exact le_of_sq_le_sq h4 (norm_nonneg _)
  have h5 := (convex_segment (𝕜 := ℝ) x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := φ) (f' := fun z => fderiv ℝ φ z) (C := C * (r / 2) ^ (-σ - 1))
    (fun z hz => (hd z (by linarith [hseg z hz])).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz => by
      refine (hg z (by linarith [hseg z hz])).trans ?_
      gcongr ?_ * ?_
      exact Real.rpow_le_rpow_of_nonpos (by linarith) (hseg z hz) (by linarith))
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  rw [Real.norm_eq_abs] at h5
  have h6 : ‖y - x‖ ≤ 2 * r := by
    refine (norm_sub_le _ _).trans ?_
    linarith
  have h7 : (r / 2) ^ (-σ - 1) = (1 / 2 : ℝ) ^ (-σ - 1) * r ^ (-σ - 1) := by
    rw [← Real.mul_rpow (by norm_num) hr0.le]; congr 1; ring
  have h8 : r ^ (-σ) = r ^ (-σ - 1) * r := by
    rw [← Real.rpow_add_one hr0.ne']; congr 1; ring
  calc |φ y - φ x| ≤ C * (r / 2) ^ (-σ - 1) * ‖y - x‖ := h5
    _ ≤ C * (r / 2) ^ (-σ - 1) * (2 * r) := by gcongr
    _ = _ := by rw [h7, h8]; ring

lemma exists_orth (hN : 2 ≤ N) (x y : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 ≤ r) :
    ∃ z : EuclideanSpace ℝ (Fin N), ‖z‖ = r ∧ inner ℝ x z = (0 : ℝ) ∧ 0 ≤ inner ℝ z y := by
  have h1 : (Submodule.span ℝ {x})ᗮ ≠ ⊥ := by
    intro h
    have h2 := (Submodule.span ℝ {x}).finrank_add_finrank_orthogonal
    have h3 := (finrank_span_le_card (R := ℝ) ({x} : Set (EuclideanSpace ℝ (Fin N)))).trans
      (by simp : _ ≤ 1)
    rw [h, finrank_bot, finrank_euclideanSpace_fin] at h2
    omega
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
  have hz1 : inner ℝ x z = (0 : ℝ) := Submodule.mem_orthogonal_singleton_iff_inner_right.1 hz
  have hnz : 0 < ‖z‖ := by positivity
  rcases le_total 0 (inner ℝ z y : ℝ) with h | h
  · refine ⟨(r / ‖z‖) • z, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; field_simp
    · rw [inner_smul_right, hz1, mul_zero]
    · rw [real_inner_smul_left]; positivity
  · refine ⟨-((r / ‖z‖) • z), ?_, ?_, ?_⟩
    · rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; field_simp
    · rw [inner_neg_right, inner_smul_right, hz1, mul_zero, neg_zero]
    · rw [inner_neg_left, real_inner_smul_left, ← mul_neg]
      exact mul_nonneg (by positivity) (by linarith)

lemma osc {φ : EuclideanSpace ℝ (Fin N) → ℝ} {ρ C σ : ℝ} (hN : 2 ≤ N) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hd : ∀ y, ρ ≤ ‖y‖ → DifferentiableAt ℝ φ y)
    (hg : ∀ y, ρ ≤ ‖y‖ → ‖fderiv ℝ φ y‖ ≤ C * ‖y‖ ^ (-σ - 1)) (hσ : 0 < σ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : EuclideanSpace ℝ (Fin N), 2 * ρ ≤ ‖x‖ → ‖x‖ ≤ ‖y‖ →
      |φ y - φ x| ≤ K * ‖x‖ ^ (-σ) := by
  refine ⟨C / σ + 2 * (C * (1 / 2 : ℝ) ^ (-σ - 1) * 2), by positivity, ?_⟩
  intro x y hx hxy
  have hx0 : 0 < ‖x‖ := by linarith
  have hy0 : 0 < ‖y‖ := by linarith
  set w : EuclideanSpace ℝ (Fin N) := (‖x‖ / ‖y‖) • y with hw
  have hwn : ‖w‖ = ‖x‖ := by
    rw [hw, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; field_simp
  have hwy : (‖y‖ / ‖x‖) • w = y := by
    rw [hw, smul_smul]
    have : ‖y‖ / ‖x‖ * (‖x‖ / ‖y‖) = 1 := by field_simp
    rw [this, one_smul]
  have h1 := radial_growth hρ hd hg hσ.ne' (x := w) (by rw [hwn]; linarith)
    (t := ‖y‖ / ‖x‖) (by rw [le_div_iff₀ hx0]; linarith)
  rw [hwy, hwn] at h1
  have h2 : C * ‖x‖ ^ (-σ) * ((1 - (‖y‖ / ‖x‖) ^ (-σ)) / σ) ≤ C / σ * ‖x‖ ^ (-σ) := by
    have h3 : 0 ≤ (‖y‖ / ‖x‖) ^ (-σ) := by positivity
    have h4 : (1 - (‖y‖ / ‖x‖) ^ (-σ)) / σ ≤ 1 / σ := by gcongr; linarith
    calc _ ≤ C * ‖x‖ ^ (-σ) * (1 / σ) := by gcongr
      _ = _ := by ring
  obtain ⟨z, hz, hxz, hzw⟩ := exists_orth hN x w (norm_nonneg x)
  have h5 := sphere_step hρ hC hd hg hσ hx rfl hz hxz.ge
  have h6 := sphere_step hρ hC hd hg hσ hx hz hwn hzw
  have h7 : φ y - φ x = (φ y - φ w) + (φ w - φ z) + (φ z - φ x) := by ring
  rw [h7]
  refine (abs_add_three _ _ _).trans ?_
  nlinarith

lemma exists_norm (hN : 1 ≤ N) (r : ℝ) (hr : 0 ≤ r) :
    ‖r • (EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin N))‖ = r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]; simp

lemma limit {φ : EuclideanSpace ℝ (Fin N) → ℝ} {ρ C σ : ℝ} (hN : 2 ≤ N) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hd : ∀ y, ρ ≤ ‖y‖ → DifferentiableAt ℝ φ y)
    (hg : ∀ y, ρ ≤ ‖y‖ → ‖fderiv ℝ φ y‖ ≤ C * ‖y‖ ^ (-σ - 1)) (hσ : 0 < σ) :
    ∃ K c : ℝ, 0 ≤ K ∧ ∀ x : EuclideanSpace ℝ (Fin N), 2 * ρ ≤ ‖x‖ →
      |φ x - c| ≤ K * ‖x‖ ^ (-σ) := by
  obtain ⟨K, hK, hosc⟩ := osc hN hρ hC hd hg hσ
  set e : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) with he
  have hen : ∀ n : ℕ, ‖((n : ℝ) + 2 * ρ) • e‖ = n + 2 * ρ := fun n =>
    exists_norm (by omega) _ (by positivity)
  have hdec : Tendsto (fun n : ℕ => 2 * (K * ((n : ℝ) + 2 * ρ) ^ (-σ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 2 * ρ) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa using (((tendsto_rpow_neg_atTop hσ).comp h1).const_mul K).const_mul 2
  have hcs : CauchySeq (fun n : ℕ => φ (((n : ℝ) + 2 * ρ) • e)) := by
    refine cauchySeq_of_le_tendsto_0 _ ?_ hdec
    intro n m M hn hm
    have hn' : (M : ℝ) ≤ n := by exact_mod_cast hn
    have hm' : (M : ℝ) ≤ m := by exact_mod_cast hm
    have h1 := hosc (((M : ℝ) + 2 * ρ) • e) (((n : ℝ) + 2 * ρ) • e)
      (by rw [hen]; linarith [Nat.cast_nonneg (α := ℝ) M]) (by rw [hen, hen]; linarith)
    have h2 := hosc (((M : ℝ) + 2 * ρ) • e) (((m : ℝ) + 2 * ρ) • e)
      (by rw [hen]; linarith [Nat.cast_nonneg (α := ℝ) M]) (by rw [hen, hen]; linarith)
    rw [hen] at h1 h2
    rw [Real.dist_eq]
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨K, c, hK, fun x hx => ?_⟩
  have h1 : Tendsto (fun n : ℕ => |φ x - φ (((n : ℝ) + 2 * ρ) • e)|) atTop (𝓝 |φ x - c|) :=
    (tendsto_const_nhds.sub hc).abs
  refine le_of_tendsto h1 ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖x‖] with n hn
  rw [abs_sub_comm]
  exact hosc x _ hx (by rw [hen]; linarith)

/-- The case of a growing barrier. -/
lemma case_one {Ω : Set (EuclideanSpace ℝ (Fin N))} (ho : IsOpen Ω)
    (h0 : (0 : EuclideanSpace ℝ (Fin N)) ∉ closure Ω)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiffOn ℝ 2 φ Ω) (hc : ContinuousOn φ (closure Ω))
    {γ : ℝ} (hγ : -1 < γ) (hL : ∀ x ∈ Ω, L γ φ x = 0) (hb : ∀ x ∈ frontier Ω, φ x = 0)
    {ρ C s m : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C) (hρΩ : ∀ y : EuclideanSpace ℝ (Fin N), ρ ≤ ‖y‖ → y ∈ Ω)
    (hg : ∀ y, ρ ≤ ‖y‖ → ‖fderiv ℝ φ y‖ ≤ C * ‖y‖ ^ (-(-s) - 1)) (hs : 0 < s) (hsm : s < m)
    (hm : (γ + 1) * (m - 1) + ((N : ℝ) - 1) < 0) : ∀ x ∈ Ω, φ x ≤ 0 := by
  have hm0 : 0 < m := by linarith
  have hne : ∀ x ∈ closure Ω, x ≠ 0 := by
    rintro x hx rfl; exact h0 hx
  have hd : ∀ y : EuclideanSpace ℝ (Fin N), ρ ≤ ‖y‖ → DifferentiableAt ℝ φ y := fun y hy =>
    (hu.contDiffAt (ho.mem_nhds (hρΩ y hy))).differentiableAt (by simp)
  obtain ⟨A, hA⟩ : ∃ A, ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) ρ, φ y ≤ A := by
    have := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin N)) ρ).bddAbove_image
      (hc.mono (fun y hy => subset_closure (hρΩ y (by
        rw [mem_sphere_zero_iff_norm] at hy; exact hy.ge))))
    obtain ⟨A, hA⟩ := this
    exact ⟨A, fun y hy => hA ⟨y, hy, rfl⟩⟩
  have hgrow : ∀ y : EuclideanSpace ℝ (Fin N), ρ ≤ ‖y‖ → φ y ≤ A + C / s * ‖y‖ ^ s := by
    intro y hy
    have hy0 : 0 < ‖y‖ := by linarith
    set w : EuclideanSpace ℝ (Fin N) := (ρ / ‖y‖) • y with hw
    have hwn : ‖w‖ = ρ := by
      rw [hw, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; field_simp
    have hwy : (‖y‖ / ρ) • w = y := by
      rw [hw, smul_smul]
      have : ‖y‖ / ρ * (ρ / ‖y‖) = 1 := by field_simp
      rw [this, one_smul]
    have h1 := radial_growth hρ hd hg (by linarith) (x := w) hwn.ge
      (t := ‖y‖ / ρ) (by rw [le_div_iff₀ hρ]; linarith)
    rw [hwy, hwn, neg_neg, Real.div_rpow hy0.le hρ.le] at h1
    have h2 := hA w (by rw [mem_sphere_zero_iff_norm]; exact hwn)
    have h3 := (abs_le.1 h1).2
    have hρs : 0 < ρ ^ s := by positivity
    have h4 : C * ρ ^ s * ((1 - ‖y‖ ^ s / ρ ^ s) / -s) = C / s * ‖y‖ ^ s - C / s * ρ ^ s := by
      field_simp; ring
    have h5 : 0 ≤ C / s * ρ ^ s := by positivity
    linarith
  have hlim : Tendsto (fun r : ℝ => A * r ^ (-m) + C / s * r ^ (-(m - s))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hm0).const_mul A).add
      ((tendsto_rpow_neg_atTop (sub_pos.2 hsm)).const_mul (C / s))
  have main : ∀ ε : ℝ, 0 < ε → ∀ x ∈ Ω, φ x ≤ ε * ‖x‖ ^ m := by
    intro ε hε
    obtain ⟨R, hR⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
    have := max_principle ho h0 (γ := γ) (u := fun y => 1 * φ y + (-ε) * ‖y‖ ^ m + 0)
      (M := 0) (R := max R ρ)
      (((contDiffOn_const.mul hu).add (contDiffOn_const.mul
        (fun x hx => (contDiffAt_rpow_norm (hne x (subset_closure hx)) m 2).contDiffWithinAt))).add
        contDiffOn_const)
      (((continuousOn_const.mul hc).add (continuousOn_const.mul
        (fun x hx => (contDiffAt_rpow_norm (hne x hx) m 2).continuousAt.continuousWithinAt))).add
        continuousOn_const)
      hγ ?_ ?_ ?_
    · intro x hx
      linarith [this x hx]
    · intro x hx
      have hx0 := hne x (subset_closure hx)
      rw [L_comb (hu.contDiffAt (ho.mem_nhds hx)) (contDiffAt_rpow_norm hx0 m 2), hL x hx,
        L_rpow hx0]
      have h1 : 0 < m * ‖x‖ ^ (m - 2) := by positivity
      nlinarith [mul_pos hε (mul_pos h1 (neg_pos.2 hm))]
    · intro x hx
      rw [hb x hx]
      have : 0 ≤ ε * ‖x‖ ^ m := by positivity
      linarith
    · intro x _ hxR
      have hxρ : ρ ≤ ‖x‖ := (le_max_right _ _).trans hxR
      have hx0 : 0 < ‖x‖ := by linarith
      have h1 := hR ‖x‖ ((le_max_left _ _).trans hxR)
      have h2 := hgrow x hxρ
      have hp : 0 < ‖x‖ ^ m := by positivity
      have e1 : ‖x‖ ^ (-m) * ‖x‖ ^ m = 1 := by rw [← Real.rpow_add hx0]; simp
      have e2 : ‖x‖ ^ (-(m - s)) * ‖x‖ ^ m = ‖x‖ ^ s := by
        rw [← Real.rpow_add hx0]; congr 1; ring
      have h3 := mul_lt_mul_of_pos_right h1 hp
      have h4 : (A * ‖x‖ ^ (-m) + C / s * ‖x‖ ^ (-(m - s))) * ‖x‖ ^ m
          = A + C / s * ‖x‖ ^ s := by
        rw [add_mul, mul_assoc, mul_assoc, e1, e2, mul_one]
      linarith
  intro x hx
  have hxp : 0 < ‖x‖ ^ m := by
    have := hne x (subset_closure hx); positivity
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have := main (δ / ‖x‖ ^ m) (by positivity) x hx
  rw [div_mul_cancel₀ _ hxp.ne'] at this
  linarith

/-- The case of a decaying barrier. -/
lemma case_two {Ω : Set (EuclideanSpace ℝ (Fin N))} (hN : 2 ≤ N) (ho : IsOpen Ω)
    (h0 : (0 : EuclideanSpace ℝ (Fin N)) ∉ closure Ω)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiffOn ℝ 2 φ Ω) (hc : ContinuousOn φ (closure Ω))
    {γ : ℝ} (hγ : -1 < γ) (hL : ∀ x ∈ Ω, L γ φ x = 0) (hb : ∀ x ∈ frontier Ω, φ x = 0)
    {ρ C σ m : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C) (hρΩ : ∀ y : EuclideanSpace ℝ (Fin N), ρ ≤ ‖y‖ → y ∈ Ω)
    (hg : ∀ y, ρ ≤ ‖y‖ → ‖fderiv ℝ φ y‖ ≤ C * ‖y‖ ^ (-σ - 1)) (hm0 : 0 < m) (hsm : m < σ)
    (hm : (γ + 1) * (-m - 1) + ((N : ℝ) - 1) < 0) : ∀ x ∈ Ω, φ x ≤ 0 := by
  have hσ : 0 < σ := by linarith
  have hne : ∀ x ∈ closure Ω, x ≠ 0 := by
    rintro x hx rfl; exact h0 hx
  have hd : ∀ y : EuclideanSpace ℝ (Fin N), ρ ≤ ‖y‖ → DifferentiableAt ℝ φ y := fun y hy =>
    (hu.contDiffAt (ho.mem_nhds (hρΩ y hy))).differentiableAt (by simp)
  obtain ⟨r0, hr0, hr⟩ : ∃ r0 : ℝ, 0 < r0 ∧ ∀ x ∈ closure Ω, r0 ≤ ‖x‖ := by
    obtain ⟨r0, hr0, hr⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl 0 h0
    refine ⟨r0, hr0, fun x hx => ?_⟩
    by_contra hcon
    push Not at hcon
    exact hr (by simpa using hcon) hx
  obtain ⟨K, c, hK, hlimit⟩ := limit hN hρ hC hd hg hσ
  have main : ∀ ε M : ℝ, 0 < ε → ε * r0 ^ (-m) ≤ M → c < M → ∀ x ∈ Ω, φ x + ε * ‖x‖ ^ (-m) ≤ M := by
    intro ε M hε hM hcM
    have hlim : Tendsto (fun r : ℝ => K * r ^ (-σ) + ε * r ^ (-m)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hσ).const_mul K).add
        ((tendsto_rpow_neg_atTop hm0).const_mul ε)
    obtain ⟨R, hR⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (sub_pos.2 hcM)))
    have := max_principle ho h0 (γ := γ) (u := fun y => 1 * φ y + ε * ‖y‖ ^ (-m) + 0)
      (M := M) (R := max R (2 * ρ))
      (((contDiffOn_const.mul hu).add (contDiffOn_const.mul
        (fun x hx =>
          (contDiffAt_rpow_norm (hne x (subset_closure hx)) (-m) 2).contDiffWithinAt))).add
        contDiffOn_const)
      (((continuousOn_const.mul hc).add (continuousOn_const.mul
        (fun x hx => (contDiffAt_rpow_norm (hne x hx) (-m) 2).continuousAt.continuousWithinAt))).add
        continuousOn_const)
      hγ ?_ ?_ ?_
    · intro x hx
      linarith [this x hx]
    · intro x hx
      have hx0 := hne x (subset_closure hx)
      rw [L_comb (hu.contDiffAt (ho.mem_nhds hx)) (contDiffAt_rpow_norm hx0 (-m) 2), hL x hx,
        L_rpow hx0]
      have h1 : 0 < m * ‖x‖ ^ (-m - 2) := by positivity
      nlinarith [mul_pos hε (mul_pos h1 (neg_pos.2 hm))]
    · intro x hx
      rw [hb x hx]
      have h1 : ‖x‖ ^ (-m) ≤ r0 ^ (-m) :=
        Real.rpow_le_rpow_of_nonpos hr0 (hr x hx.1) (by linarith)
      have h2 : ε * ‖x‖ ^ (-m) ≤ ε * r0 ^ (-m) := by gcongr
      linarith
    · intro x _ hxR
      have h1 := hR ‖x‖ ((le_max_left _ _).trans hxR)
      have h2 := (abs_le.1 (hlimit x ((le_max_right _ _).trans hxR))).2
      linarith
  have hr0m : 0 < r0 ^ (-m) := by positivity
  have hc0 : c ≤ 0 := by
    by_contra hcon
    push Not at hcon
    set ε : ℝ := c / r0 ^ (-m) with hε
    have hεp : 0 < ε := by positivity
    have hεr : ε * r0 ^ (-m) = c := by rw [hε]; field_simp
    have h1 : ∀ x ∈ Ω, φ x + ε * ‖x‖ ^ (-m) ≤ c := fun x hx =>
      le_of_forall_pos_le_add fun η hη => main ε (c + η) hεp (by linarith) (by linarith) x hx
    have hlim : Tendsto (fun r : ℝ => K * r ^ (-(σ - m))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (sub_pos.2 hsm)).const_mul K
    obtain ⟨R, hR, hRρ⟩ := ((hlim.eventually (gt_mem_nhds hεp)).and
      (eventually_ge_atTop (2 * ρ))).exists
    have hRp : 0 < R := by linarith
    have hx := exists_norm (N := N) (by omega) R hRp.le
    set x : EuclideanSpace ℝ (Fin N) := R • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    have h2 := h1 x (hρΩ x (by rw [hx]; linarith))
    have h3 := (abs_le.1 (hlimit x (by rw [hx]; exact hRρ))).1
    rw [hx] at h2 h3
    have h4 : ε * R ^ (-m) ≤ K * R ^ (-σ) := by linarith
    have h5 : R ^ (-σ) = R ^ (-(σ - m)) * R ^ (-m) := by
      rw [← Real.rpow_add hRp]; congr 1; ring
    rw [h5, ← mul_assoc] at h4
    have h6 := le_of_mul_le_mul_right h4 (by positivity)
    linarith
  intro x hx
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have h1 := main (δ / r0 ^ (-m)) δ (by positivity) (by rw [div_mul_cancel₀ _ hr0m.ne'])
    (by linarith) x hx
  have h2 : 0 ≤ δ / r0 ^ (-m) * ‖x‖ ^ (-m) := by positivity
  linarith

lemma sharp_aux {h : EuclideanSpace ℝ (Fin N) → ℝ} {a p γ σ : ℝ} (hN : 1 ≤ N)
    (hd : ∀ y : EuclideanSpace ℝ (Fin N), y ≠ 0 →
      HasFDerivAt h ((a * ‖y‖ ^ p) • innerSL ℝ y) y)
    (hC : ∀ y : EuclideanSpace ℝ (Fin N), y ≠ 0 → ∀ n : WithTop ℕ∞, ContDiffAt ℝ n h y)
    (hp : (p + N) + γ * (p + 1) = 0) (h1 : ∀ x, ‖x‖ = 1 → h x = 0) (h2 : ∀ x, ‖x‖ = 2 → h x ≠ 0)
    (hσ : σ + 1 + p + 1 ≤ 0) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h {0}ᶜ ∧
        IsSolution γ σ {x | 1 < ‖x‖} h ∧ ∃ x, 1 < ‖x‖ ∧ h x ≠ 0 := by
  have hne : ∀ x : EuclideanSpace ℝ (Fin N), 1 ≤ ‖x‖ → x ≠ 0 := by
    rintro x hx rfl
    simp at hx
    linarith
  have hcl : ∀ x ∈ closure {x : EuclideanSpace ℝ (Fin N) | 1 < ‖x‖}, 1 ≤ ‖x‖ := by
    intro x hx
    exact closure_minimal (fun y (hy : 1 < ‖y‖) => hy.le)
      (isClosed_le continuous_const continuous_norm) hx
  refine ⟨fun x hx => (hC x hx _).contDiffWithinAt, ⟨?_, ?_, ?_, ?_, |a|, ?_⟩, ?_⟩
  · exact fun x hx => (hC x (hne x (le_of_lt hx)) _).contDiffWithinAt
  · exact fun x hx => (hC x (hne x (hcl x hx)) 2).continuousAt.continuousWithinAt
  · intro x hx
    have hx0 := hne x (le_of_lt hx)
    rw [L_radial hd hx0 (hC x hx0 2), hp, mul_zero]
  · intro x hx
    have := frontier_lt_subset_eq (continuous_const (y := (1 : ℝ)))
      (continuous_norm (E := EuclideanSpace ℝ (Fin N))) hx
    exact h1 x this.symm
  · intro x hx
    have hx1 : 1 < ‖x‖ := hx
    have hx0 := hne x hx1.le
    have hxp : 0 < ‖x‖ := by linarith
    have h3 : ‖gradient h x‖ = |a| * ‖x‖ ^ p * ‖x‖ := by
      unfold gradient
      rw [LinearIsometryEquiv.norm_map, (hd x hx0).fderiv, norm_smul, innerSL_apply_norm,
        Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hxp p)]
    have h4 : ‖x‖ ^ (σ + 1) * (|a| * ‖x‖ ^ p * ‖x‖) = |a| * ‖x‖ ^ (σ + 1 + p + 1) := by
      rw [Real.rpow_add_one hxp.ne' (σ + 1 + p), Real.rpow_add hxp (σ + 1) p]; ring
    rw [h3, h4]
    have h5 : ‖x‖ ^ (σ + 1 + p + 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1.le hσ
    nlinarith [abs_nonneg a]
  · have h3 := exists_norm hN 2 (by norm_num)
    exact ⟨_, by rw [h3]; norm_num, h2 _ h3⟩

lemma exterior_ball : IsExterior {x : EuclideanSpace ℝ (Fin N) | 1 < ‖x‖} := by
  refine ⟨isOpen_lt continuous_const continuous_norm, ?_, ?_⟩
  · refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin N))) (r := 1)).subset ?_
    intro x hx
    simpa using hx
  · intro hx
    have h : (1 : ℝ) ≤ ‖(0 : EuclideanSpace ℝ (Fin N))‖ :=
      closure_minimal (fun y (hy : 1 < ‖y‖) => hy.le)
        (isClosed_le continuous_const continuous_norm) hx
    rw [norm_zero] at h
    linarith

lemma liouville {γ σ : ℝ} (hN : 1 ≤ N) (hγ : -1 < γ) (hσ : ((N : ℝ) - 1) / (γ + 1) - 1 < σ)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsExterior Ω)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (h : IsSolution γ σ Ω φ) : ∀ x ∈ Ω, φ x ≤ 0 := by
  obtain ⟨ho, hbd, h0⟩ := hΩ
  obtain ⟨hu, hc, hL, hb, C, hC⟩ := h
  have hg1 : 0 < γ + 1 := by linarith
  obtain ⟨R, hR⟩ := hbd.subset_closedBall 0
  set ρ : ℝ := max 1 (R + 1) with hρdef
  have hρ1 : 1 ≤ ρ := le_max_left _ _
  have hρ : 0 < ρ := by linarith
  have hρΩ : ∀ y : EuclideanSpace ℝ (Fin N), ρ ≤ ‖y‖ → y ∈ Ω := by
    intro y hy
    by_contra hn
    have h1 := hR hn
    rw [mem_closedBall_zero_iff] at h1
    have h2 : R + 1 ≤ ρ := le_max_right _ _
    linarith
  have hg : ∀ y, ρ ≤ ‖y‖ → ‖fderiv ℝ φ y‖ ≤ |C| * ‖y‖ ^ (-σ - 1) := by
    intro y hy
    have hy0 : 0 < ‖y‖ := by linarith
    have h1 := hC y (hρΩ y hy)
    unfold gradient at h1
    rw [LinearIsometryEquiv.norm_map] at h1
    have h2 : ‖y‖ ^ (-σ - 1) * ‖y‖ ^ (σ + 1) = 1 := by
      rw [← Real.rpow_add hy0]; simp
    have h3 : 0 < ‖y‖ ^ (-σ - 1) := by positivity
    calc ‖fderiv ℝ φ y‖ = ‖y‖ ^ (-σ - 1) * (‖y‖ ^ (σ + 1) * ‖fderiv ℝ φ y‖) := by
          rw [← mul_assoc, h2, one_mul]
      _ ≤ ‖y‖ ^ (-σ - 1) * |C| := by gcongr; exact h1.trans (le_abs_self C)
      _ = _ := by ring
  set t : ℝ := ((N : ℝ) - 1) / (γ + 1) - 1 with ht
  have htN : (γ + 1) * (t + 1) = (N : ℝ) - 1 := by rw [ht]; field_simp; ring
  rcases lt_or_ge t 0 with hneg | hpos
  · set s : ℝ := max (-t / 2) (-σ) with hs
    have hs0 : 0 < s := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hs1 : -σ ≤ s := le_max_right _ _
    have hs2 : s < -t := max_lt (by linarith) (by linarith)
    refine case_one ho h0 hu hc hγ hL hb hρ (abs_nonneg C) hρΩ (s := s) (m := (s + -t) / 2)
      ?_ hs0 (by linarith) ?_
    · intro y hy
      refine (hg y hy).trans ?_
      gcongr ?_ * ?_
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    · nlinarith [mul_pos hg1 (show (0 : ℝ) < -t - s by linarith)]
  · have hN2 : 2 ≤ N := by
      by_contra hn
      have : N = 1 := by omega
      subst this
      norm_num at htN
      rcases htN with h | h <;> linarith
    refine case_two hN2 ho h0 hu hc hγ hL hb hρ (abs_nonneg C) hρΩ (σ := σ) (m := (t + σ) / 2)
      hg (by linarith) (by linarith) ?_
    nlinarith [mul_pos hg1 (show (0 : ℝ) < σ - t by linarith)]

lemma isSolution_neg {γ σ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (ho : IsOpen Ω)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (h : IsSolution γ σ Ω φ) :
    IsSolution γ σ Ω (fun y => -φ y) := by
  obtain ⟨hu, hc, hL, hb, C, hC⟩ := h
  refine ⟨hu.neg, hc.neg, ?_, ?_, C, ?_⟩
  · intro x hx
    have h1 := L_comb (hu.contDiffAt (ho.mem_nhds hx))
      (contDiffAt_const (c := (0 : ℝ))) γ (-1) 0 0
    rw [hL x hx] at h1
    simpa using h1
  · intro x hx
    simp [hb x hx]
  · intro x hx
    have h1 := hC x hx
    unfold gradient at h1 ⊢
    rw [LinearIsometryEquiv.norm_map] at h1 ⊢
    have h2 : fderiv ℝ (fun y => -φ y) x = - fderiv ℝ φ x := fderiv_fun_neg
    rw [h2, norm_neg]
    exact h1

end C2aux

theorem OMA.solution : type_of% @OMA.S_mo_420024_c2.main := by
  intro N γ σ hN hγ
  have hg1 : 0 < γ + 1 := by linarith
  refine ⟨?_, ?_⟩
  · intro hσ Ω hΩ φ hφ x hx
    have h1 := C2aux.liouville hN hγ hσ hΩ hφ x hx
    have h2 : -φ x ≤ 0 := C2aux.liouville hN hγ hσ hΩ (C2aux.isSolution_neg hΩ.1 hφ) x hx
    linarith
  · intro hσ
    refine ⟨C2aux.exterior_ball, ?_⟩
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 - ((N : ℝ) - 1) / (γ + 1) := ⟨_, rfl⟩
    have htN : (γ + 1) * (1 - t) = (N : ℝ) - 1 := by rw [ht]; field_simp; ring
    have hσt : σ ≤ -t := by rw [ht]; linarith
    by_cases h0 : t = 0
    · refine ⟨_, C2aux.sharp_aux (a := 1) (p := 0 - 2) hN
        (fun y hy => C2aux.hasFDerivAt_log_norm hy) (fun y hy n => C2aux.contDiffAt_log_norm hy n)
        ?_ ?_ ?_ ?_⟩
      · rw [h0] at htN; linarith
      · intro x hx; rw [hx]; simp
      · intro x hx; rw [hx]; exact (Real.log_pos (by norm_num)).ne'
      · linarith
    · refine ⟨_, C2aux.sharp_aux (a := t) (p := t - 2)
        (h := fun y : EuclideanSpace ℝ (Fin N) => ‖y‖ ^ t - 1) hN
        (fun y hy => (C2aux.hasFDerivAt_rpow_norm hy t).sub_const 1)
        (fun y hy n => (C2aux.contDiffAt_rpow_norm hy t n).sub contDiffAt_const) ?_ ?_ ?_ ?_⟩
      · linarith
      · intro x hx; simp [hx]
      · intro x hx
        rw [hx]
        intro h1
        have h2 : (2 : ℝ) ^ t = 1 := by linarith
        rcases lt_or_gt_of_ne h0 with h | h
        · exact absurd h2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) h).ne
        · exact absurd h2 (Real.one_lt_rpow (by norm_num) h).ne'
      · linarith
