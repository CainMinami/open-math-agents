import OMAStatements.S_mo_283314_c2
import Mathlib

namespace W283314
open OMA.S_mo_283314_c2
open scoped ContDiff

private lemma sd {f : ℝ → ℝ} (h : Smooth f) : Differentiable ℝ f := h.differentiable (by simp)
private lemma s' {f : ℝ → ℝ} (h : Smooth f) : Smooth (deriv f) := (contDiff_infty_iff_deriv.1 h).2

private lemma expand {a b f : ℝ → ℝ} (hb : Smooth b) (hf : Smooth f) (t : ℝ) :
    F a (F b f) t = deriv (deriv f) t - (deriv b t * f t + b t * deriv f t) - a t * (deriv f t - b t * f t) := by
  have h : HasDerivAt (fun s => deriv f s - b s * f s)
      (deriv (deriv f) t - (deriv b t * f t + b t * deriv f t)) t :=
    (sd (s' hf) t).hasDerivAt.sub ((sd hb t).hasDerivAt.mul (sd hf t).hasDerivAt)
  have h2 : deriv (F b f) t = _ := h.deriv
  simp only [F] at h2 ⊢
  rw [h2]

private lemma one (p q a b : ℝ → ℝ) (hb : Smooth b) :
    Factors p q a b ↔ (∀ t, a t = -p t - b t) ∧ ∀ t, deriv b t + b t ^ 2 + p t * b t + q t = 0 := by
  constructor
  · intro h
    have h1 : ∀ t, q t = - deriv b t + a t * b t := fun t => by
      have := congrFun (h (fun _ => 1) contDiff_const) t
      rw [expand hb contDiff_const] at this
      simp [L] at this
      linarith
    have h2 : ∀ t, a t = -p t - b t := fun t => by
      have := congrFun (h (fun s => s) contDiff_id) t
      rw [expand (f := fun s => s) hb contDiff_id] at this
      simp [L] at this
      rw [h1 t] at this
      linarith
    exact ⟨h2, fun t => by rw [h1 t, h2 t]; ring⟩
  · rintro ⟨h1, h2⟩ f hf
    funext t
    rw [expand hb hf, h1 t]
    have : q t = -(deriv b t + b t ^ 2 + p t * b t) := by linarith [h2 t]
    simp only [L]
    rw [this]; ring

private lemma ofSol (p q y : ℝ → ℝ) (hp : Smooth p) (hy : Smooth y) (h0 : ∀ t, y t ≠ 0)
    (h : ∀ t, L p q y t = 0) :
    Smooth (fun t => deriv y t / y t) ∧ ∃ a, Smooth a ∧ Factors p q a (fun t => deriv y t / y t) := by
  have hb : Smooth (fun t => deriv y t / y t) := ContDiff.div (s' hy) hy h0
  refine ⟨hb, fun t => -p t - deriv y t / y t, ContDiff.sub (ContDiff.neg hp) hb, (one _ _ _ _ hb).2 ⟨fun _ => rfl, ?_⟩⟩
  intro t
  have hd : deriv (fun t => deriv y t / y t) t = _ :=
    ((sd (s' hy) t).hasDerivAt.div (sd hy t).hasDerivAt (h0 t)).deriv
  rw [hd]
  have := h t
  simp only [L] at this
  have h3 := h0 t
  field_simp
  linear_combination (y t) * this

private lemma toSol (p q a b : ℝ → ℝ) (hb : Smooth b) (h : Factors p q a b) :
    ∃ y, Smooth y ∧ (∀ t, y t ≠ 0) ∧ ∀ t, L p q y t = 0 := by
  have hc : Continuous b := (sd hb).continuous
  have hI : ∀ t, HasDerivAt (fun u => ∫ s in (0:ℝ)..u, b s) (b t) t := fun t =>
    (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hIs : Smooth (fun u => ∫ s in (0:ℝ)..u, b s) := by
    refine contDiff_infty_iff_deriv.2 ⟨fun t => (hI t).differentiableAt, ?_⟩
    have : deriv (fun u => ∫ s in (0:ℝ)..u, b s) = b := funext fun t => (hI t).deriv
    rw [this]; exact hb
  have hy : Smooth (fun u => Real.exp (∫ s in (0:ℝ)..u, b s)) := ContDiff.exp hIs
  refine ⟨_, hy, fun t => (Real.exp_pos _).ne', fun t => ?_⟩
  rw [h _ hy]
  have : F b (fun u => Real.exp (∫ s in (0:ℝ)..u, b s)) = fun _ => 0 := by
    funext u
    simp only [F]
    rw [(hI u).exp.deriv]; ring
  rw [this]; simp [F]

private lemma noSol (y : ℝ → ℝ) (hy : Smooth y) (h0 : ∀ t, y t ≠ 0)
    (h : ∀ t, L (fun _ => 0) (fun _ => 1) y t = 0) : False := by
  have hu : ∀ t, HasDerivAt (fun t => deriv y t * Real.sin t - y t * Real.cos t) 0 t := fun t => by
    have := ((sd (s' hy) t).hasDerivAt.mul (Real.hasDerivAt_sin t)).sub
      ((sd hy t).hasDerivAt.mul (Real.hasDerivAt_cos t))
    refine this.congr_deriv ?_
    have h2 := h t
    simp only [L] at h2
    linear_combination (Real.sin t) * h2
  have hc := is_const_of_deriv_eq_zero (fun t => (hu t).differentiableAt) (fun t => (hu t).deriv) Real.pi 0
  simp at hc
  have hcy : Continuous y := (sd hy).continuous
  rcases lt_or_gt_of_ne (h0 0) with h1 | h1
  · obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hcy ⟨0, h1.le⟩ ⟨Real.pi, by linarith⟩
    exact h0 t ht
  · obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hcy ⟨Real.pi, by linarith⟩ ⟨0, h1.le⟩
    exact h0 t ht

end W283314

open OMA.S_mo_283314_c2 W283314 in
theorem OMA.solution : type_of% @OMA.S_mo_283314_c2.main := by
  refine ⟨fun p q a b _ _ _ hb => one p q a b hb, fun p q hp _ => ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rintro ⟨a, b, _, hb, h⟩
    exact toSol p q a b hb h
  · rintro ⟨y, hy, h0, h⟩
    obtain ⟨hb, a, ha, hf⟩ := ofSol p q y hp hy h0 h
    exact ⟨a, _, ha, hb, hf⟩
  · intro y hy h0 h
    exact (ofSol p q y hp hy h0 h).2
  · rintro ⟨a, b, _, hb, h⟩
    obtain ⟨y, hy, h0, h1⟩ := toSol _ _ a b hb h
    exact noSol y hy h0 h1
