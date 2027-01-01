import OMAStatements.S_mo_423993_c2
import Mathlib

namespace MO423993c2
open Set InnerProductSpace OMA.S_mo_423993_c2 Filter Topology Metric

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma line_deriv {G : E → E →L[ℝ] ℝ} {G' : E →L[ℝ] E →L[ℝ] ℝ} {p : E} (h : HasFDerivAt G G' p)
    (e : E) : deriv (fun t : ℝ => G (p + t • e) e) 0 = G' e e := by
  have hl : HasDerivAt (fun t : ℝ => p + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add p
  have h' : HasFDerivAt G G' (p + (0 : ℝ) • e) := by rwa [zero_smul, add_zero]
  have h1 : HasDerivAt (fun t : ℝ => G (p + t • e)) (G' e) 0 := h'.comp_hasDerivAt 0 hl
  exact (((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt).comp_hasDerivAt 0 h1).deriv

/-- second derivative test along a line -/
lemma second_nonpos {f : E → ℝ} {p : E} (hf : ContDiffAt ℝ 2 f p) (hm : IsLocalMax f p) (e : E) :
    fderiv ℝ (fderiv ℝ f) p e e ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => p + t • e) e t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const e).const_add p
  have hc : Tendsto (fun t : ℝ => p + t • e) (𝓝 0) (𝓝 p) := by
    simpa using (hl 0).continuousAt.tendsto
  have hd : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ f x := by
    have := hf.eventually (by simp)
    filter_upwards [this] with x hx using hx.differentiableAt (by simp)
  set g : ℝ → ℝ := fun t => f (p + t • e) with hg
  have h1 : deriv g =ᶠ[𝓝 0] fun t => fderiv ℝ f (p + t • e) e := by
    filter_upwards [hc.eventually hd] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hl t)).deriv
  have hdd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h2 : deriv (deriv g) 0 = fderiv ℝ (fderiv ℝ f) p e e := by
    rw [h1.deriv_eq]
    exact line_deriv hdd.hasFDerivAt e
  have hmax : IsLocalMax g 0 := by
    have : ∀ᶠ t in 𝓝 (0 : ℝ), f (p + t • e) ≤ f p := hc.eventually hm
    filter_upwards [this] with t ht
    simpa [hg] using ht
  have hcont : ContinuousAt g 0 := by
    have : ContinuousAt f (p + (0 : ℝ) • e) := by simpa using hf.continuousAt
    exact ContinuousAt.comp (f := fun t : ℝ => p + t • e) this (hl 0).continuousAt
  have hmin := isLocalMin_of_deriv_deriv_pos (by rw [h2]; exact hpos) hmax.deriv_eq_zero hcont
  have hconst : g =ᶠ[𝓝 0] fun _ => g 0 := by
    filter_upwards [hmax, hmin] with t h3 h4 using le_antisymm h3 h4
  have : deriv (deriv g) 0 = 0 := by
    rw [hconst.deriv.deriv_eq]; simp
  linarith

variable [FiniteDimensional ℝ E]

lemma lap_eq (f : E → ℝ) (x : E) :
    Laplacian.laplacian f x = ∑ i, fderiv ℝ (fderiv ℝ f) x (stdOrthonormalBasis ℝ E i)
      (stdOrthonormalBasis ℝ E i) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp [iteratedFDeriv_two_apply]

lemma fderiv2_sq (p e : E) :
    fderiv ℝ (fderiv ℝ fun x : E => ‖x‖ ^ 2) p e e = 2 * ‖e‖ ^ 2 := by
  have h : fderiv ℝ (fun x : E => ‖x‖ ^ 2) = fun x => (2 : ℝ) • innerSL ℝ x := by
    funext x
    rw [(hasStrictFDerivAt_norm_sq x).hasFDerivAt.fderiv, ofNat_smul_eq_nsmul ℝ]
  rw [h]
  have h2 : HasFDerivAt (fun x : E => (2 : ℝ) • innerSL ℝ x) ((2 : ℝ) • (innerSL ℝ : E →L[ℝ] _)) p :=
    HasFDerivAt.fun_const_smul ((innerSL ℝ : E →L[ℝ] _).hasFDerivAt) 2
  rw [h2.fderiv]
  change (2 : ℝ) * inner ℝ e e = _
  rw [real_inner_self_eq_norm_sq]

/-- Weak maximum principle. -/
lemma weak_max [Nontrivial E] {Ω : Set E} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) {w : E → ℝ}
    (hw : HarmonicOnNhd w Ω) (hc : ContinuousOn w (closure Ω)) {m : ℝ}
    (hm : ∀ x ∈ frontier Ω, w x ≤ m) : ∀ x ∈ closure Ω, w x ≤ m := by
  intro x₀ hx₀
  by_contra hlt
  push Not at hlt
  obtain ⟨R, hR⟩ := hb.closure.exists_norm_le
  set δ : ℝ := (w x₀ - m) / (2 * (R ^ 2 + 1)) with hδ
  have hδ0 : 0 < δ := div_pos (by linarith) (by positivity)
  have hδR : δ * R ^ 2 < w x₀ - m := by
    rw [hδ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg R]
  set φ : E → ℝ := fun x => w x + δ * ‖x‖ ^ 2 with hφ
  have hK : IsCompact (closure Ω) := Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn ⟨x₀, hx₀⟩
    (show ContinuousOn φ (closure Ω) from hc.add (by fun_prop))
  have h1 : φ x₀ ≤ φ p := hmax hx₀
  have h2 : w x₀ ≤ φ p := le_trans (by simp only [hφ]; nlinarith [sq_nonneg ‖x₀‖]) h1
  have hpΩ : p ∈ Ω := by
    by_contra hn
    have hf : p ∈ frontier Ω := by rw [ho.frontier_eq]; exact ⟨hp, hn⟩
    have h3 := hm p hf
    have h4 : ‖p‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hR p hp) 2
    have : φ p ≤ m + δ * R ^ 2 := add_le_add h3 (mul_le_mul_of_nonneg_left h4 hδ0.le)
    linarith
  have hloc : IsLocalMax φ p := (hmax.filter_mono (by
    rw [Filter.le_principal_iff]; exact mem_of_superset (ho.mem_nhds hpΩ) subset_closure))
  obtain ⟨cw, lw⟩ := hw p hpΩ
  have cs : ContDiffAt ℝ 2 (fun x : E => δ * ‖x‖ ^ 2) p :=
    contDiffAt_const.mul (contDiff_norm_sq ℝ).contDiffAt
  have hlap : Laplacian.laplacian φ p = Laplacian.laplacian w p +
      δ * ∑ i : Fin (Module.finrank ℝ E), 2 := by
    have e1 : φ = w + δ • fun x : E => ‖x‖ ^ 2 := by funext x; simp [hφ]
    rw [e1, ContDiffAt.laplacian_add cw (by exact cs),
      laplacian_smul δ (contDiff_norm_sq ℝ).contDiffAt, lap_eq (fun x : E => ‖x‖ ^ 2)]
    simp only [fderiv2_sq, OrthonormalBasis.norm_eq_one, smul_eq_mul]
    norm_num
  have hle : Laplacian.laplacian φ p ≤ 0 := by
    rw [lap_eq]
    exact Finset.sum_nonpos fun i _ => second_nonpos (cw.add cs) hloc _
  rw [hlap, lw.self_of_nhds] at hle
  have hn : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
  simp at hle
  have := mul_pos hδ0 hn
  nlinarith

lemma stab [Nontrivial E] {Ω Γ₁ Γ₂ : Set E} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hf : frontier Ω = Γ₁ ∪ Γ₂) {g₁ g₂ h₁ h₂ u v : E → ℝ} {ε : ℝ}
    (hu : Solves Ω Γ₁ Γ₂ g₁ g₂ u) (hv : Solves Ω Γ₁ Γ₂ h₁ h₂ v)
    (e1 : ∀ x ∈ Γ₁, |g₁ x - h₁ x| ≤ ε) (e2 : ∀ x ∈ Γ₂, |g₂ x - h₂ x| ≤ ε) :
    ∀ x ∈ closure Ω, |u x - v x| ≤ ε := by
  obtain ⟨u1, u2, u3, u4⟩ := hu
  obtain ⟨v1, v2, v3, v4⟩ := hv
  have hF : ∀ x ∈ frontier Ω, |u x - v x| ≤ ε := by
    intro x hx
    rw [hf] at hx
    rcases hx with hx | hx
    · rw [u3 x hx, v3 x hx]; exact e1 x hx
    · rw [u4 x hx, v4 x hx]; exact e2 x hx
  intro x hx
  rw [abs_le]
  have a1 := weak_max ho hb (u1.sub v1) (u2.sub v2) (fun y hy => (abs_le.1 (hF y hy)).2) x hx
  have a2 := weak_max ho hb (v1.sub u1) (v2.sub u2) (m := ε)
    (fun y hy => by have := (abs_le.1 (hF y hy)).1; simp only [Pi.sub_apply]; linarith) x hx
  simp only [Pi.sub_apply] at a1 a2
  exact ⟨by linarith, a1⟩

lemma closure_pdisc : closure (ball (0 : ℂ) 1 \ {0}) = closedBall 0 1 := by
  rw [show ball (0 : ℂ) 1 \ {0} = ball 0 1 ∩ {0}ᶜ from rfl, ← closure_ball (0 : ℂ) one_ne_zero]
  refine subset_antisymm (closure_mono inter_subset_left) (closure_minimal ?_ isClosed_closure)
  exact (dense_compl_singleton (0 : ℂ)).open_subset_closure_inter isOpen_ball

/-- removable singularity estimate by comparison with the logarithm -/
lemma center_le {u : ℂ → ℝ} (hu : HarmonicOnNhd u (ball (0 : ℂ) 1 \ {0}))
    (hc : ContinuousOn u (closedBall 0 1)) (hs : ∀ z ∈ sphere (0 : ℂ) 1, u z = 0) : u 0 ≤ 0 := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hc
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  have key : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → u z ≤ 0 := by
    intro z hz hz1
    have hzp : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hε : ∀ ε > 0, u z + ε * Real.log ‖z‖ ≤ 0 := by
      intro ε hε
      set ρ : ℝ := min (‖z‖ / 2) (Real.exp (-C / ε)) with hρ
      have hρ0 : 0 < ρ := lt_min (by linarith) (Real.exp_pos _)
      have hρz : ρ < ‖z‖ := (min_le_left _ _).trans_lt (by linarith)
      have hρlog : C + ε * Real.log ρ ≤ 0 := by
        have h1 : Real.log ρ ≤ -C / ε := by
          rw [← Real.log_exp (-C / ε)]
          exact Real.log_le_log hρ0 (min_le_right _ _)
        have := mul_le_mul_of_nonneg_left h1 hε.le
        rw [mul_div_cancel₀ _ hε.ne'] at this
        linarith
      set A : Set ℂ := {x | ρ < ‖x‖ ∧ ‖x‖ < 1} with hA
      have hAo : IsOpen A := (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
      have hAb : Bornology.IsBounded A := isBounded_ball.subset (s := A) (t := ball 0 1)
        fun x hx => by simpa using hx.2
      have hAc : closure A ⊆ {x | ρ ≤ ‖x‖ ∧ ‖x‖ ≤ 1} :=
        closure_minimal (fun x hx => ⟨hx.1.le, hx.2.le⟩)
          ((isClosed_le continuous_const continuous_norm).inter
            (isClosed_le continuous_norm continuous_const))
      have hne : ∀ x ∈ closure A, x ≠ 0 := fun x hx h => by
        have := (hAc hx).1; rw [h, norm_zero] at this; linarith
      refine weak_max hAo hAb (w := fun x => u x + ε * Real.log ‖x‖) (m := 0) ?_ ?_ ?_ z
        (subset_closure ⟨hρz, hz1⟩)
      · intro x hx
        have h0 := hne x (subset_closure hx)
        have h1 : HarmonicAt (fun x : ℂ => Real.log ‖x‖) x :=
          AnalyticAt.harmonicAt_log_norm (f := fun x => x) analyticAt_id h0
        exact (hu x ⟨by simpa using hx.2, h0⟩).add (h1.const_smul (c := ε))
      · refine (hc.mono fun x hx => by simpa using (hAc hx).2).add (continuousOn_const.mul ?_)
        exact continuous_norm.continuousOn.log fun x hx => norm_ne_zero_iff.2 (hne x hx)
      · intro x hx
        rw [hAo.frontier_eq] at hx
        obtain ⟨h1, h2⟩ := hAc hx.1
        have h3 : ‖x‖ = ρ ∨ ‖x‖ = 1 := by
          by_contra h
          push Not at h
          exact hx.2 ⟨lt_of_le_of_ne h1 h.1.symm, lt_of_le_of_ne h2 h.2⟩
        rcases h3 with h3 | h3
        · have := (le_abs_self _).trans (hC x (by simpa using h2))
          simp only [h3]; linarith
        · simp only [h3, hs x (by simpa using h3)]; simp
    have hl : Tendsto (fun ε : ℝ => u z + ε * Real.log ‖z‖) (𝓝[>] 0) (𝓝 (u z + 0 * Real.log ‖z‖)) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    have := le_of_tendsto hl (by filter_upwards [self_mem_nhdsWithin] with ε h using hε ε h)
    simpa using this
  have h0 : (0 : ℂ) ∈ closure (ball (0 : ℂ) 1 \ {0}) := by rw [closure_pdisc]; simp
  have hcl : MapsTo u (closure (ball (0 : ℂ) 1 \ {0})) (closure (Iic 0)) :=
    MapsTo.closure_of_continuousOn (fun z hz => key z hz.2 (by simpa using hz.1))
      (by rw [closure_pdisc]; exact hc)
  simpa using hcl h0

end MO423993c2

open Set InnerProductSpace OMA.S_mo_423993_c2 MO423993c2 Metric in
theorem OMA.solution : type_of% @OMA.S_mo_423993_c2.main := by
  refine ⟨fun n Ω Γ₁ Γ₂ hn ho hb hf => ?_, ?_, fun a b => ⟨?_, ?_⟩⟩
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine ⟨fun g₁ g₂ h₁ h₂ u v ε hu hv e1 e2 => stab ho hb hf hu hv e1 e2,
      fun g₁ g₂ u v hu hv x hx => ?_⟩
    have := stab (ε := 0) ho hb hf hu hv (by simp) (by simp) x hx
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  · rw [(isOpen_ball.sdiff isClosed_singleton).frontier_eq, closure_pdisc]
    ext z
    simp only [mem_sdiff, mem_closedBall, dist_zero_right, mem_ball, mem_singleton_iff, mem_union,
      mem_sphere]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hz : z = 0
      · exact Or.inl hz
      · exact Or.inr (le_antisymm h1 (not_lt.1 fun h => h2 ⟨h, hz⟩))
    · rintro (rfl | h)
      · simp
      · exact ⟨h.le, fun h' => h'.1.ne h⟩
  · rintro ⟨u, h1, h2, h3, h4⟩
    rw [closure_pdisc] at h2
    have h0 := h3 0 rfl
    have hk : ∀ c : ℝ, HarmonicOnNhd (fun _ : ℂ => c) (ball (0 : ℂ) 1 \ {0}) :=
      fun c x _ => harmonicAt_const c
    have a1 := center_le (h1.sub (hk b)) (h2.sub continuousOn_const)
      (fun z hz => by simp [h4 z hz])
    have a2 := center_le ((hk b).sub h1) (continuousOn_const.sub h2)
      (fun z hz => by simp [h4 z hz])
    simp only [Pi.sub_apply, h0] at a1 a2
    linarith
  · rintro rfl
    exact ⟨fun _ => a, fun x _ => harmonicAt_const a, continuousOn_const, fun _ _ => rfl, fun _ _ => rfl⟩
