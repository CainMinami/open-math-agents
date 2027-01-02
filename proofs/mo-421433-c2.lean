import OMAStatements.S_mo_421433_c2
import Mathlib

namespace P421433
open OMA.S_mo_421433_c2 Metric Set ComplexConjugate

lemma mem_D {z : ℂ} : z ∈ D ↔ Complex.normSq z < 1 := by
  rw [D, mem_ball_zero_iff, Complex.normSq_eq_norm_sq]
  constructor
  · intro h; have := norm_nonneg z; nlinarith
  · intro h; have := norm_nonneg z; nlinarith

noncomputable def mob (w z : ℂ) : ℂ := (z + w) / (1 + conj w * z)

lemma ident (w z : ℂ) : Complex.normSq (1 + conj w * z) - Complex.normSq (z + w) =
    (1 - Complex.normSq w) * (1 - Complex.normSq z) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

lemma den_pos {w z : ℂ} (hw : w ∈ D) (hz : z ∈ D) : 0 < Complex.normSq (1 + conj w * z) := by
  have h1 := ident w z
  have h2 := mul_pos (sub_pos.2 (mem_D.1 hw)) (sub_pos.2 (mem_D.1 hz))
  have := Complex.normSq_nonneg (z + w)
  linarith

lemma den_ne {w z : ℂ} (hw : w ∈ D) (hz : z ∈ D) : 1 + conj w * z ≠ 0 :=
  Complex.normSq_pos.1 (den_pos hw hz)

lemma mob_maps {w : ℂ} (hw : w ∈ D) : MapsTo (mob w) D D := by
  intro z hz
  rw [mem_D, mob, map_div₀, div_lt_one (den_pos hw hz)]
  have h1 := ident w z
  have h2 := mul_pos (sub_pos.2 (mem_D.1 hw)) (sub_pos.2 (mem_D.1 hz))
  linarith

lemma mob_deriv {w z : ℂ} (hw : w ∈ D) (hz : z ∈ D) :
    HasDerivAt (mob w) ((1 - conj w * w) / (1 + conj w * z) ^ 2) z := by
  have h1 : HasDerivAt (fun z : ℂ => z + w) 1 z := (hasDerivAt_id z).add_const w
  have h2 : HasDerivAt (fun z : ℂ => 1 + conj w * z) (conj w) z := by
    simpa using ((hasDerivAt_id z).const_mul (conj w)).const_add 1
  have := h1.div h2 (den_ne hw hz)
  exact this.congr_deriv (by congr 1; ring)

lemma schwarz {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f D) (hm : MapsTo f D D) (h0 : f 0 = 0) :
    ‖deriv f 0‖ ≤ 1 := by
  apply Complex.norm_deriv_le_one_of_mapsTo_ball hd _ one_pos
  rw [h0]
  exact hm.mono_right ball_subset_closedBall

lemma D_nhds {z : ℂ} (hz : z ∈ D) : D ∈ nhds z := isOpen_ball.mem_nhds hz

lemma zero_D : (0 : ℂ) ∈ D := by simp [D]

lemma cw (w : ℂ) : conj w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma pick {g g' : ℂ → ℂ} (hg : DifferentiableOn ℂ g D) (hgm : MapsTo g D D)
    (hg' : DifferentiableOn ℂ g' D) (hgm' : MapsTo g' D D) (hl : LeftInvOn g' g D) :
    ‖deriv g 0‖ = 1 - ‖g 0‖ ^ 2 := by
  set w := g 0 with hw0
  have hw : w ∈ D := hgm zero_D
  have hnw : -w ∈ D := by rw [mem_D, Complex.normSq_neg]; exact mem_D.1 hw
  have hpos : 0 < 1 - ‖w‖ ^ 2 := by
    have := mem_D.1 hw; rw [Complex.normSq_eq_norm_sq] at this; linarith
  have dg : HasDerivAt g (deriv g 0) 0 := (hg.differentiableAt (D_nhds zero_D)).hasDerivAt
  have dg' : HasDerivAt g' (deriv g' w) w := (hg'.differentiableAt (D_nhds hw)).hasDerivAt
  have nc : ‖(1 : ℂ) - conj w * w‖ = 1 - ‖w‖ ^ 2 := by
    rw [cw, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  have dm : ∀ v ∈ D, DifferentiableOn ℂ (mob v) D := fun v hv z hz =>
    (mob_deriv hv hz).differentiableAt.differentiableWithinAt
  have a1 : ‖deriv g 0‖ ≤ 1 - ‖w‖ ^ 2 := by
    have h1 := schwarz (f := mob (-w) ∘ g) ((dm _ hnw).comp hg hgm) ((mob_maps hnw).comp hgm)
      (by simp [mob, ← hw0])
    have h2 := (HasDerivAt.comp (0 : ℂ) (h₂ := mob (-w)) (by rw [← hw0]; exact mob_deriv hnw hw) dg).deriv
    rw [h2] at h1
    have e : (1 - conj (-w) * -w) / (1 + conj (-w) * w) ^ 2 = (1 - conj w * w)⁻¹ := by
      have hne : (1 : ℂ) - conj w * w ≠ 0 := by rw [← norm_pos_iff, nc]; exact hpos
      have e1 : (1 : ℂ) - conj (-w) * -w = 1 - conj w * w := by simp
      have e2 : (1 : ℂ) + conj (-w) * w = 1 - conj w * w := by simp; ring
      rw [e1, e2]; field_simp
    rw [e, norm_mul, norm_inv, nc, inv_mul_le_iff₀ hpos, mul_one] at h1
    exact h1
  have a2 : ‖deriv g' w‖ * (1 - ‖w‖ ^ 2) ≤ 1 := by
    have m0 : mob w 0 = w := by simp [mob]
    have h1 := schwarz (f := g' ∘ mob w) (hg'.comp (dm _ hw) (mob_maps hw)) (hgm'.comp (mob_maps hw))
      (by simp only [Function.comp_apply, m0]; exact hl zero_D)
    have h2 := (HasDerivAt.comp (0 : ℂ) (h₂ := g') (by rw [m0]; exact dg') (mob_deriv hw zero_D)).deriv
    rw [h2, norm_mul] at h1
    simpa [nc] using h1
  have a3 : ‖deriv g' w‖ * ‖deriv g 0‖ = 1 := by
    have h1 := HasDerivAt.comp (0 : ℂ) (h₂ := g') (by rw [← hw0]; exact dg') dg
    have h2 : HasDerivAt (g' ∘ g) 1 0 :=
      (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (D_nhds zero_D) fun z hz => hl hz)
    rw [← norm_mul, h1.unique h2, norm_one]
  apply le_antisymm a1
  have hp : 0 ≤ ‖deriv g 0‖ := norm_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right a2 hp]

lemma second (A c x : ℝ) (hc : 0 < c) (f : ℝ → ℝ)
    (hf : f =ᶠ[nhds 0] fun t => A - 2 * Real.log (c - 2 * x * t - t ^ 2)) :
    deriv (deriv f) 0 = (4 * c + 8 * x ^ 2) / c ^ 2 := by
  have hq : ∀ t : ℝ, HasDerivAt (fun t => c - 2 * x * t - t ^ 2) (-(2 * x) - 2 * t) t := by
    intro t
    have := (((hasDerivAt_id t).const_mul (2 * x)).const_sub c).sub ((hasDerivAt_id t).pow 2)
    exact this.congr_deriv (by simp)
  have hev : ∀ᶠ t in nhds (0 : ℝ), 0 < c - 2 * x * t - t ^ 2 := by
    have : ContinuousAt (fun t : ℝ => c - 2 * x * t - t ^ 2) 0 := (hq 0).continuousAt
    exact this.eventually (lt_mem_nhds (by simpa using hc))
  have h1 : deriv f =ᶠ[nhds 0] fun t => -(2 * ((-(2 * x) - 2 * t) / (c - 2 * x * t - t ^ 2))) := by
    refine hf.deriv.trans ?_
    filter_upwards [hev] with t ht
    exact ((((hq t).log ht.ne').const_mul 2).const_sub A).deriv
  rw [h1.deriv_eq]
  have hn : HasDerivAt (fun t : ℝ => -(2 * x) - 2 * t) (-2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_sub (-(2 * x))
  have h2 := ((hn.div (hq 0) (by simpa using hc.ne')).const_mul 2).neg
  refine h2.deriv.trans ?_
  simp; field_simp; ring

end P421433

open P421433 OMA.S_mo_421433_c2 Metric Set in
theorem OMA.solution : type_of% @OMA.S_mo_421433_c2.main := by
  intro h hpos hom
  have hc : ∀ z ∈ D, 0 < 1 - ‖z‖ ^ 2 := by
    intro z hz
    have := mem_D.1 hz; rw [Complex.normSq_eq_norm_sq] at this; linarith
  have key : ∀ z ∈ D, h z = h 0 / (1 - ‖z‖ ^ 2) ^ 2 := by
    intro w hw
    obtain ⟨g, ⟨hg, hgm, ⟨g', hg', hgm', hl, -⟩, hiso⟩, rfl⟩ := hom w hw
    rw [eq_div_iff (pow_pos (hc _ hw) 2).ne', ← pick hg hgm hg' hgm' hl]
    exact hiso 0 zero_D
  refine ⟨key, fun z hz => ?_⟩
  have h0 := hpos 0 zero_D
  have hlog : ∀ w ∈ D, Real.log (h w) = Real.log (h 0) - 2 * Real.log (1 - ‖w‖ ^ 2) := by
    intro w hw
    rw [key w hw, Real.log_div h0.ne' (pow_pos (hc _ hw) 2).ne', Real.log_pow]; simp
  have l1 : deriv (deriv fun t : ℝ => Real.log (h (z + t))) 0 =
      (4 * (1 - ‖z‖ ^ 2) + 8 * z.re ^ 2) / (1 - ‖z‖ ^ 2) ^ 2 := by
    apply second (Real.log (h 0)) _ _ (hc z hz)
    have : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 := by fun_prop
    filter_upwards [this.eventually_mem (D_nhds (z := z + ((0 : ℝ) : ℂ)) (by simpa using hz))] with t ht
    rw [hlog _ ht]
    congr 3
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have l2 : deriv (deriv fun t : ℝ => Real.log (h (z + t * Complex.I))) 0 =
      (4 * (1 - ‖z‖ ^ 2) + 8 * z.im ^ 2) / (1 - ‖z‖ ^ 2) ^ 2 := by
    apply second (Real.log (h 0)) _ _ (hc z hz)
    have : ContinuousAt (fun t : ℝ => z + (t : ℂ) * Complex.I) 0 := by fun_prop
    filter_upwards [this.eventually_mem (D_nhds (z := z + ((0 : ℝ) : ℂ) * Complex.I)
      (by simpa using hz))] with t ht
    rw [hlog _ ht]
    congr 3
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hs : scalarCurvature h z = -8 / h 0 := by
    rw [scalarCurvature, laplace, l1, l2, key z hz]
    have h3 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have h4 := (hc z hz).ne'
    field_simp
    rw [h3]; ring
  exact ⟨hs, by rw [hs]; exact div_neg_of_neg_of_pos (by norm_num) h0⟩
