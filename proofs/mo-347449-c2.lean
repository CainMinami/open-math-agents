import OMAStatements.S_mo_347449_c2
import Mathlib

-- Upstream: lefttosolve statements/mo-347449-c2.lean (declaration OMA.S_mo_347449_c2.main)
-- Credit: @TataSatyaPratheek
-- Proof. Parts 1-2: at a zero P of A the bracket is DV(P)(0) - DA(P)(V P) = -DA(V P); exp(sL)
-- is a one-parameter group (commuting exponents) with derivative L exp(tL). Part 3, with
-- L = DA(P), for t ≥ 0 (t < 0 follows by applying it to -A and s ↦ g(-s)):
-- (a) differentiability at P gives ‖A(P+u) - L u‖ ≤ ε‖u‖ for ‖u‖ < δ(ε); with ε = 1,
--     ‖A(P+u)‖ ≤ K‖u‖ (K = ‖L‖ + 1) near P.
-- (b) barrier (Mathlib's `image_norm_le_of_norm_deriv_right_lt_deriv_boundary`): for small v
--     and η > 0, ‖g_s(P+v) - P‖ ≤ (‖v‖ + η) e^{(K+1)s} on [0, t]; with v = 0 and η → 0 this
--     gives g_t(P) = P (no uniqueness theorem needed).
-- (c) w(s) = g_s(P+v) - P - exp(sL)v has w(0) = 0 and ‖w'‖ ≤ ‖L‖‖w‖ + 2ε‖v‖e^{(K+1)t}
--     on [0, t]; Grönwall gives ‖w(t)‖ ≤ C ε ‖v‖ with C depending only on L and t, which is
--     the little-o estimate for the derivative exp(tL) at P.
-- (The barrier-then-Grönwall route follows the outline in review issue #387713.)

open NormedSpace Filter Topology Set

namespace W62mo347449

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Parts 1 and 2 (the previous edition). -/
theorem part12 (A : E → E) (P : E) (hA : A P = 0) :
    let lieBracket : (E → E) → (E → E) → E → E :=
        fun X Y x => fderiv ℂ Y x (X x) - fderiv ℂ X x (Y x)
    let DA : E →L[ℂ] E := fderiv ℂ A P
    let Φ : ℂ → (E →L[ℂ] E) := fun t => exp (t • DA)
    (∀ V : E → E, lieBracket A V P = -(DA (V P))) ∧
    (∀ V₁ V₂ : E → E, V₁ P = V₂ P → lieBracket A V₁ P = lieBracket A V₂ P) ∧
    Φ 0 = 1 ∧
    (∀ s t : ℂ, Φ (s + t) = Φ s * Φ t) ∧
    (∀ t : ℂ, HasDerivAt Φ (DA * Φ t) t) ∧
    HasDerivAt Φ DA 0 := by
  intro lieBracket DA Φ
  have h1 : ∀ V : E → E, lieBracket A V P = -(DA (V P)) := by
    intro V
    simp only [lieBracket, DA, hA, map_zero, zero_sub]
  refine ⟨h1, fun V₁ V₂ h => by rw [h1, h1, h], ?_, ?_, ?_, ?_⟩
  · simp [Φ]
  · intro s t
    simp only [Φ, add_smul]
    exact exp_add_of_commute_of_mem_ball (𝕂 := ℂ)
      (((Commute.refl DA).smul_left s).smul_right t)
      ((expSeries_radius_eq_top ℂ (E →L[ℂ] E)).symm ▸ edist_lt_top _ _)
      ((expSeries_radius_eq_top ℂ (E →L[ℂ] E)).symm ▸ edist_lt_top _ _)
  · intro t
    exact hasDerivAt_exp_smul_const' DA t
  · have := hasDerivAt_exp_smul_const' DA (0 : ℂ)
    simpa [Φ] using this

/-- `s ↦ exp (s L) v` solves `y' = L y` (real time). -/
theorem hasDerivAt_expv (L : E →L[ℂ] E) (v : E) (s : ℝ) :
    HasDerivAt (fun r : ℝ => exp ((r : ℂ) • L) v) (L (exp ((s : ℂ) • L) v)) s := by
  have hc : HasDerivAt (fun u : ℂ => exp (u • L)) (L * exp ((s : ℂ) • L)) (s : ℂ) :=
    hasDerivAt_exp_smul_const' L (s : ℂ)
  have hcv : HasDerivAt (fun u : ℂ => exp (u • L) v) (L (exp ((s : ℂ) • L) v)) (s : ℂ) := by
    have := hc.clm_apply (hasDerivAt_const (s : ℂ) v)
    simpa using this
  have hh : HasDerivAt (fun y : ℝ => ((id y : ℝ) : ℂ)) 1 s := (hasDerivAt_id s).ofReal_comp
  have h2 := hcv.scomp s hh
  simpa [Function.comp_def] using h2

theorem gb_lin (K x c : ℝ) : gronwallBound 0 K c x = c * gronwallBound 0 K 1 x := by
  unfold gronwallBound; split_ifs <;> ring

omit [CompleteSpace E] in
theorem local_est {A : E → E} {L : E →L[ℂ] E} {P : E} (hL : HasFDerivAt A L P) (hA : A P = 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ u : E, ‖u‖ < δ → ‖A (P + u) - L u‖ ≤ ε * ‖u‖ := by
  have h2 := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hL).def hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨δ, hδ, fun u hu => ?_⟩
  have := hball (y := u) (by simpa [dist_zero_right] using hu)
  simpa [hA] using this

omit [CompleteSpace E] in
/-- Barrier estimate: near `P` the orbit of `P + v` grows at most exponentially. -/
theorem barrier {A : E → E} {P : E} {g : ℝ → E → E} (hg0 : ∀ x, g 0 x = x)
    (hg : ∀ x t, HasDerivAt (fun s => g s x) (A (g t x)) t)
    {K δ T : ℝ} (hK : 0 ≤ K) (hloc : ∀ u : E, ‖u‖ < δ → ‖A (P + u)‖ ≤ K * ‖u‖)
    (v : E) {η : ℝ} (hη : 0 < η) (hsmall : (‖v‖ + η) * Real.exp ((K + 1) * T) < δ) :
    ∀ s ∈ Icc 0 T, ‖g s (P + v) - P‖ ≤ (‖v‖ + η) * Real.exp ((K + 1) * s) := by
  have hcont : ContinuousOn (fun s => g s (P + v) - P) (Icc 0 T) := fun s _ =>
    ((hg (P + v) s).continuousAt.sub continuousAt_const).continuousWithinAt
  have hder : ∀ s ∈ Ico 0 T,
      HasDerivWithinAt (fun s => g s (P + v) - P) (A (g s (P + v))) (Ici s) s :=
    fun s _ => ((hg (P + v) s).sub_const P).hasDerivWithinAt
  have hB : ∀ s, HasDerivAt (fun s => (‖v‖ + η) * Real.exp ((K + 1) * s))
      ((‖v‖ + η) * ((K + 1) * Real.exp ((K + 1) * s))) s := by
    intro s
    have := (((hasDerivAt_id' s).const_mul (K + 1)).exp).const_mul (‖v‖ + η)
    exact this.congr_deriv (by ring)
  refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary hcont hder
    (by simp [hg0]; linarith) hB ?_
  intro s hs heq
  have hpos : 0 < (‖v‖ + η) * Real.exp ((K + 1) * s) := by positivity
  have hle : (‖v‖ + η) * Real.exp ((K + 1) * s) ≤ (‖v‖ + η) * Real.exp ((K + 1) * T) := by
    gcongr
    exact hs.2.le
  have hu : ‖g s (P + v) - P‖ < δ := by rw [heq]; linarith
  have h1 := hloc _ hu
  have e : P + (g s (P + v) - P) = g s (P + v) := by abel
  rw [e] at h1
  calc ‖A (g s (P + v))‖ ≤ K * ‖g s (P + v) - P‖ := h1
    _ = K * ((‖v‖ + η) * Real.exp ((K + 1) * s)) := by rw [heq]
    _ < (‖v‖ + η) * ((K + 1) * Real.exp ((K + 1) * s)) := by nlinarith

/-- Forward time. -/
theorem flow_fwd {A : E → E} {P : E} {g : ℝ → E → E} {L : E →L[ℂ] E} (hA : A P = 0)
    (hL : HasFDerivAt A L P) (hg0 : ∀ x, g 0 x = x)
    (hg : ∀ x t, HasDerivAt (fun s => g s x) (A (g t x)) t) (T : ℝ) (hT : 0 ≤ T) :
    HasFDerivAt (g T) (exp ((T : ℂ) • L)) P := by
  set K := ‖L‖ + 1 with hKdef
  have hK : 0 ≤ K := by positivity
  obtain ⟨δ₁, hδ₁, h₁⟩ := local_est hL hA one_pos
  have hloc : ∀ u : E, ‖u‖ < δ₁ → ‖A (P + u)‖ ≤ K * ‖u‖ := by
    intro u hu
    have := h₁ u hu
    calc ‖A (P + u)‖ = ‖(A (P + u) - L u) + L u‖ := by rw [sub_add_cancel]
      _ ≤ ‖A (P + u) - L u‖ + ‖L u‖ := norm_add_le _ _
      _ ≤ 1 * ‖u‖ + ‖L‖ * ‖u‖ := add_le_add this (L.le_opNorm u)
      _ = K * ‖u‖ := by rw [hKdef]; ring
  set ex := Real.exp ((K + 1) * T) with hexdef
  have hex : 0 < ex := Real.exp_pos _
  have hfix : g T P = P := by
    have hb : ∀ η, 0 < η → η * ex < δ₁ → ‖g T P - P‖ ≤ η * ex := by
      intro η hη hsm
      have := barrier hg0 hg hK hloc 0 hη (by simpa using hsm) T ⟨hT, le_rfl⟩
      simpa using this
    by_contra hne
    have hd : 0 < ‖g T P - P‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    set η := min (δ₁ / (2 * ex)) (‖g T P - P‖ / (2 * ex)) with hηdef
    have hη : 0 < η := lt_min (by positivity) (by positivity)
    have h1 : η * ex < δ₁ := by
      calc η * ex ≤ δ₁ / (2 * ex) * ex := by gcongr; exact min_le_left _ _
        _ = δ₁ / 2 := by field_simp
        _ < δ₁ := by linarith
    have h2 := hb η hη h1
    have h3 : η * ex ≤ ‖g T P - P‖ / 2 := by
      calc η * ex ≤ ‖g T P - P‖ / (2 * ex) * ex := by gcongr; exact min_le_right _ _
        _ = ‖g T P - P‖ / 2 := by field_simp
    linarith
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
  set G := 2 * ex * gronwallBound 0 ‖L‖ 1 T with hGdef
  set ε := c / (|G| + 1) with hεdef
  have hG1 : 0 < |G| + 1 := by positivity
  have hε : 0 < ε := by positivity
  obtain ⟨δ₂, hδ₂, h₂⟩ := local_est hL hA hε
  have hρ : 0 < min δ₁ δ₂ / (2 * ex) := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : E) hρ] with v hv
  rw [mem_ball_zero_iff] at hv
  rw [hfix]
  rcases eq_or_ne v 0 with rfl | hv0
  · simp [hfix]
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hv2 : 2 * ‖v‖ * ex < min δ₁ δ₂ := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ex)).1 hv
    linarith
  have hs1 : (‖v‖ + ‖v‖) * ex < δ₁ := by
    have := min_le_left δ₁ δ₂; linarith
  have hs2 : (‖v‖ + ‖v‖) * ex < δ₂ := by
    have := min_le_right δ₁ δ₂; linarith
  have hbar := barrier hg0 hg hK hloc v hvpos hs1
  set w : ℝ → E := fun s => g s (P + v) - P - exp ((s : ℂ) • L) v with hwdef
  have hw0 : w 0 = 0 := by simp [w, hg0]
  have hwd : ∀ s, HasDerivAt w (A (g s (P + v)) - L (exp ((s : ℂ) • L) v)) s := fun s =>
    ((hg (P + v) s).sub_const P).sub (hasDerivAt_expv L v s)
  have hbound : ∀ s ∈ Ico 0 T, ‖A (g s (P + v)) - L (exp ((s : ℂ) • L) v)‖ ≤
      ‖L‖ * ‖w s‖ + ε * ((‖v‖ + ‖v‖) * ex) := by
    intro s hs
    have hu := hbar s (Ico_subset_Icc_self hs)
    have hule : ‖g s (P + v) - P‖ ≤ (‖v‖ + ‖v‖) * ex := by
      refine hu.trans ?_
      rw [hexdef]
      gcongr
      exact hs.2.le
    have hloc2 := h₂ (g s (P + v) - P) (by linarith)
    have e : A (g s (P + v)) - L (exp ((s : ℂ) • L) v) =
        (A (P + (g s (P + v) - P)) - L (g s (P + v) - P)) + L (w s) := by
      have e1 : P + (g s (P + v) - P) = g s (P + v) := by abel
      rw [e1]
      simp only [w, map_sub]
      abel
    rw [e]
    calc ‖(A (P + (g s (P + v) - P)) - L (g s (P + v) - P)) + L (w s)‖
        ≤ ‖A (P + (g s (P + v) - P)) - L (g s (P + v) - P)‖ + ‖L (w s)‖ := norm_add_le _ _
      _ ≤ ε * ‖g s (P + v) - P‖ + ‖L‖ * ‖w s‖ := add_le_add hloc2 (L.le_opNorm _)
      _ ≤ ‖L‖ * ‖w s‖ + ε * ((‖v‖ + ‖v‖) * ex) := by nlinarith
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (f := w) (δ := 0) (K := ‖L‖)
    (ε := ε * ((‖v‖ + ‖v‖) * ex)) (a := 0) (b := T)
    (fun s _ => (hwd s).continuousAt.continuousWithinAt) (fun s _ => (hwd s).hasDerivWithinAt)
    (by simp [hw0]) hbound T ⟨hT, le_rfl⟩
  rw [sub_zero, gb_lin] at hgr
  have hwT : w T = g T (P + v) - P - exp ((T : ℂ) • L) v := rfl
  rw [← hwT]
  calc ‖w T‖ ≤ ε * ((‖v‖ + ‖v‖) * ex) * gronwallBound 0 ‖L‖ 1 T := hgr
    _ = ε * ‖v‖ * G := by rw [hGdef]; ring
    _ ≤ ε * ‖v‖ * (|G| + 1) := by
        gcongr; linarith [le_abs_self G]
    _ = c * ‖v‖ := by rw [hεdef]; field_simp

/-- All real times (negative times by reversing the field). -/
theorem flow_all {A : E → E} {P : E} {g : ℝ → E → E} {L : E →L[ℂ] E} (hA : A P = 0)
    (hL : HasFDerivAt A L P) (hg0 : ∀ x, g 0 x = x)
    (hg : ∀ x t, HasDerivAt (fun s => g s x) (A (g t x)) t) (t : ℝ) :
    HasFDerivAt (g t) (exp ((t : ℂ) • L)) P := by
  rcases le_or_gt 0 t with ht | ht
  · exact flow_fwd hA hL hg0 hg t ht
  · have hg' : ∀ x s, HasDerivAt (fun r => g (-r) x) ((fun y => -A y) (g (-s) x)) s := by
      intro x s
      have := (hg x (-s)).scomp s (hasDerivAt_neg s)
      simpa [Function.comp_def] using this
    have := flow_fwd (A := fun y => -A y) (g := fun r x => g (-r) x) (L := -L) (by simp [hA])
      hL.neg (by simpa using hg0) hg' (-t) (by linarith)
    simpa using this

end W62mo347449

open W62mo347449 in
theorem OMA.solution : type_of% @OMA.S_mo_347449_c2.main := by
  refine ⟨fun E _ _ _ A P hA => part12 A P hA, ?_⟩
  intro E _ _ _ A P g hA hd hg0 hg t
  exact flow_all hA hd.hasFDerivAt hg0 hg t
