import OMAStatements.S_mo_111494_c2
import Mathlib

namespace W111494
open OMA.S_mo_111494_c2
open scoped ContDiff

private lemma dd {h : ℝ × ℝ → ℝ} (hh : ContDiff ℝ ∞ h) : Differentiable ℝ h := hh.differentiable (by simp)

private lemma p1 {h : ℝ × ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (p : ℝ × ℝ) :
    HasDerivAt (fun s => h (s, p.2)) (fderiv ℝ h p (1, 0)) p.1 :=
  HasFDerivAt.comp_hasDerivAt (l := h) p.1 (dd hh p).hasFDerivAt
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))

private lemma p2 {h : ℝ × ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (p : ℝ × ℝ) :
    HasDerivAt (fun s => h (p.1, s)) (fderiv ℝ h p (0, 1)) p.2 :=
  HasFDerivAt.comp_hasDerivAt (l := h) p.2 (dd hh p).hasFDerivAt
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))

private lemma fd {h : ℝ × ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (p v : ℝ × ℝ) :
    fderiv ℝ h p v = v.1 * dθ h p + v.2 * dζ h p := by
  have h1 : dθ h p = _ := (p1 hh p).deriv
  have h2 : dζ h p = _ := (p2 hh p).deriv
  rw [h1, h2]
  have : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  conv_lhs => rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private lemma push {h : ℝ × ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {a : ℝ} (ha : a ≠ 0) (p : ℝ × ℝ) :
    fderiv ℝ (Ψ h a) p (X h a 0 p) = (1 + dθ h p / a) • ((0, -a) : ℝ × ℝ) := by
  have h1 : HasFDerivAt (Ψ h a)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ + a⁻¹ • fderiv ℝ h p).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    have h2 : HasFDerivAt (fun q => a⁻¹ • h q) (a⁻¹ • fderiv ℝ h p) p := (dd hh p).hasFDerivAt.const_smul a⁻¹
    have h3 := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).add h2
    have h4 := h3.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    refine h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
    simp [Ψ, div_eq_inv_mul]
  rw [h1.fderiv]
  ext
  · simp [fd hh, X]
    field_simp
    ring
  · simp [X]
    field_simp
    ring

private lemma bij {h : ℝ × ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hp : Periodic h) {a : ℝ} (ha : a ≠ 0)
    (h0 : ∀ p, a + dθ h p ≠ 0) : Function.Bijective (Ψ h a) := by
  have hg : ∀ z t, HasDerivAt (fun s => s + h (s, z) / a) (1 + dθ h (t, z) / a) t := fun z t => by
    have h1 := p1 hh (t, z)
    have h2 : dθ h (t, z) = _ := h1.deriv
    rw [h2]
    exact (hasDerivAt_id t).add (h1.div_const a)
  have hne : ∀ z t, 1 + dθ h (t, z) / a ≠ 0 := fun z t e => h0 (t, z) (by field_simp at e; linarith)
  have hc : ∀ z, Continuous (fun s => s + h (s, z) / a) := fun z =>
    continuous_iff_continuousAt.2 fun t => (hg z t).continuousAt
  constructor
  · rintro ⟨s, z⟩ ⟨t, w⟩ e
    simp only [Ψ, Prod.mk.injEq] at e
    obtain ⟨e1, rfl⟩ := e
    have key : ∀ s t, s < t → s + h (s, z) / a = t + h (t, z) / a → False := fun s t hst e => by
      obtain ⟨c, _, h3⟩ := exists_hasDerivAt_eq_zero hst (hc z).continuousOn e fun x _ => hg z x
      exact hne z c h3
    rcases lt_trichotomy s t with h3 | h3 | h3
    · exact (key s t h3 e1).elim
    · rw [h3]
    · exact (key t s h3 e1.symm).elim
  · rintro ⟨y, z⟩
    have hs : ∀ n : ℤ, (n : ℝ) + h ((n : ℝ), z) / a = n + h (0, z) / a := fun n => by
      have := hp (0, z) n 0
      simp at this
      rw [this]
    obtain ⟨m, hm⟩ := exists_int_lt (y - h (0, z) / a)
    obtain ⟨n, hn⟩ := exists_int_gt (y - h (0, z) / a)
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge (hc z) (c := y) ⟨(m : ℝ), by rw [hs]; linarith⟩
      ⟨(n : ℝ), by rw [hs]; linarith⟩
    exact ⟨(t, z), by simpa [Ψ] using ht⟩

private noncomputable def k (p : ℝ × ℝ) : ℝ := Real.sin (2 * Real.pi * (p.2 + Real.sin (2 * Real.pi * p.1)))

private lemma ks : ContDiff ℝ ∞ k := by unfold k; fun_prop

private lemma kp : Periodic k := by
  intro p m n
  have h1 : Real.sin (2 * Real.pi * (p.1 + m)) = Real.sin (2 * Real.pi * p.1) := by
    rw [show 2 * Real.pi * (p.1 + m) = 2 * Real.pi * p.1 + m * (2 * Real.pi) by ring, Real.sin_add_int_mul_two_pi]
  simp only [k]
  rw [h1, show 2 * Real.pi * (p.2 + n + Real.sin (2 * Real.pi * p.1)) =
    2 * Real.pi * (p.2 + Real.sin (2 * Real.pi * p.1)) + n * (2 * Real.pi) by ring, Real.sin_add_int_mul_two_pi]

private lemma kX (p : ℝ × ℝ) : X k 1 0 p ≠ 0 := by
  intro e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only [X, Prod.fst_zero, Prod.snd_zero, add_zero] at e1 e2
  have h1 : dζ k p = Real.cos (2 * Real.pi * (p.2 + Real.sin (2 * Real.pi * p.1))) * (2 * Real.pi) := by
    have : HasDerivAt (fun s => 2 * Real.pi * (s + Real.sin (2 * Real.pi * p.1))) (2 * Real.pi) p.2 := by
      simpa using ((hasDerivAt_id p.2).add_const (Real.sin (2 * Real.pi * p.1))).const_mul (2 * Real.pi)
    exact this.sin.deriv
  have h2 : dθ k p = Real.cos (2 * Real.pi * (p.2 + Real.sin (2 * Real.pi * p.1))) *
      (2 * Real.pi * (Real.cos (2 * Real.pi * p.1) * (2 * Real.pi))) := by
    have h3 : HasDerivAt (fun s => 2 * Real.pi * s) (2 * Real.pi) p.1 := by
      simpa using (hasDerivAt_id p.1).const_mul (2 * Real.pi)
    exact ((h3.sin.const_add p.2).const_mul (2 * Real.pi)).sin.deriv
  rw [h1] at e1
  have h4 := (mul_eq_zero.1 e1).resolve_right (by positivity)
  rw [h2, h4] at e2
  norm_num at e2

end W111494

open OMA.S_mo_111494_c2 W111494 in
theorem OMA.solution : type_of% @OMA.S_mo_111494_c2.main := by
  refine ⟨fun h a hh hp ha => ⟨fun p m n => ?_, push hh ha, bij hh hp ha⟩, k, fun _ => rfl, ks, kp, kX, ?_⟩
  · simp only [Ψ, hp p m n]
    ext <;> simp; ring
  · have hpi := Real.pi_pos
    have hz : Real.sin (2 * Real.pi * (Real.arcsin (1 / 24) / (2 * Real.pi))) = 1 / 24 := by
      rw [mul_div_cancel₀ _ (by positivity), Real.sin_arcsin (by norm_num) (by norm_num)]
    refine ⟨(1 / 12, Real.arcsin (1 / 24) / (2 * Real.pi)), (0, Real.arcsin (1 / 24) / (2 * Real.pi)), ?_, ?_⟩
    · intro m hm
      have h1 : (1 : ℝ) = 12 * m := by simp only at hm; linarith
      have h2 : (1 : ℤ) = 12 * m := by exact_mod_cast h1
      omega
    · have h1 : Real.sin (2 * Real.pi * (1 / 12)) = 1 / 2 := by
        rw [show 2 * Real.pi * (1 / 12) = Real.pi / 6 by ring, Real.sin_pi_div_six]
      simp only [Ψ, k]
      rw [h1, mul_add, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.sin_add_pi, hz]
      rw [mul_zero, Real.sin_zero, add_zero, hz]
      norm_num
