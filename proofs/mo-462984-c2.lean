import OMAStatements.S_mo_462984_c2
import Mathlib

namespace X4_462984
open OMA.S_mo_462984_c2

theorem trX (a : ℝ → ℝ) : IsTransport a X flowX shiftX := by
  refine ⟨fun p => by simp [flowX], fun t p => ?_, fun σ => ?_, fun t σ => ?_, fun t p σ => ?_⟩
  · exact ((hasDerivAt_id t).const_add p.1).prodMk (hasDerivAt_const t p.2)
  · ext p; simp [shiftX]
  · ext p; simp [shiftX]
  · simpa [shiftX, flowX, X] using hasDerivAt_const t (σ p)

theorem trV (a g : ℝ → ℝ) : IsTransport a (V g) (flowV g) (shiftV a g) := by
  refine ⟨fun p => by simp [flowV], fun t p => ?_, fun σ => ?_, fun t σ => ?_, fun t p σ => ?_⟩
  · have h := ((hasDerivAt_id t).mul_const (g p.1)).const_add p.2
    rw [one_mul] at h
    exact (hasDerivAt_const t p.1).prodMk h
  · ext p; simp [shiftV]
  · ext p
    simp only [shiftV]
    rw [← mul_assoc, ← Real.exp_add]
    simp
  · have h2 : ∀ s, shiftV a g s σ (flowV g s p) = Real.exp (-(a p.1 * g p.1 * s)) * σ p := by
      intro s; simp [shiftV, flowV]
    have h3 : HasDerivAt (fun s : ℝ => -(a p.1 * g p.1 * s)) (-(a p.1 * g p.1)) t := by
      exact ((hasDerivAt_id t).const_mul (a p.1 * g p.1)).neg.congr_deriv (by simp)
    simp only [h2]
    refine (h3.exp.mul_const (σ p)).congr_deriv ?_
    simp only [flowV, V]; ring

theorem bracket {f : ℝ → ℝ} (hf : Differentiable ℝ f) : VectorField.lieBracket ℝ X (V f) = V (deriv f) := by
  ext1 p
  have h1 : HasFDerivAt (V f) (ContinuousLinearMap.prod (0 : ℝ × ℝ →L[ℝ] ℝ)
      (deriv f p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
    (hasFDerivAt_const (0 : ℝ) p).prodMk ((hf p.1).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_fst)
  have h2 : HasFDerivAt X (0 : ℝ × ℝ →L[ℝ] ℝ × ℝ) p := hasFDerivAt_const _ p
  rw [VectorField.lieBracket, h1.fderiv, h2.fderiv]
  simp [X, V]

/-- the closed form of the commutator of transports -/
theorem comm (a f : ℝ → ℝ) (σ : ℝ × ℝ → ℝ) (t s : ℝ) (p : ℝ × ℝ) :
    shiftX (-t) (shiftV a f (-s) (shiftX t (shiftV a f s σ))) p =
      Real.exp (s * (a (p.1 + t) * f (p.1 + t) - a p.1 * f p.1)) * σ (p.1, p.2 + s * (f (p.1 + t) - f p.1)) := by
  simp only [shiftX, shiftV, sub_neg_eq_add, add_sub_cancel_right]
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  · ring
  · ext1
    · rfl
    · simp only; ring

/-- derivative in `s` of `exp (s u) σ (x, y + s v)` -/
theorem dS {σ : ℝ × ℝ → ℝ} (hσ : Differentiable ℝ σ) (p : ℝ × ℝ) (u v : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (s * u) * σ (p.1, p.2 + s * v)) (u * σ p + v * fderiv ℝ σ p (0, 1)) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => Real.exp (s * u)) u 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const u).exp
    simpa using this
  have h2 : HasDerivAt (fun s : ℝ => ((p.1, p.2 + s * v) : ℝ × ℝ)) (0, v) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add p.2
    rw [one_mul] at h
    exact (hasDerivAt_const _ p.1).prodMk h
  have h3 : HasFDerivAt σ (fderiv ℝ σ p) ((p.1, p.2 + (0 : ℝ) * v) : ℝ × ℝ) := by
    simpa using (hσ p).hasFDerivAt
  have h4 := h1.mul (h3.comp_hasDerivAt (0 : ℝ) h2)
  have h5 : fderiv ℝ σ p (0, v) = v * fderiv ℝ σ p (0, 1) := by
    simpa using (fderiv ℝ σ p).map_smul v ((0 : ℝ), (1 : ℝ))
  exact h4.congr_deriv (by simp [h5])

theorem dd {a f : ℝ → ℝ} (ha : Differentiable ℝ a) (hf : Differentiable ℝ f) {σ : ℝ × ℝ → ℝ} (hσ : ContDiff ℝ 2 σ)
    (p : ℝ × ℝ) : cov a X (cov a (V f) σ) p - cov a (V f) (cov a X σ) p =
      (deriv a p.1 * f p.1 + a p.1 * deriv f p.1) * σ p + deriv f p.1 * fderiv ℝ σ p (0, 1) := by
  have hd : Differentiable ℝ σ := hσ.differentiable (by norm_num)
  have hS : HasFDerivAt (fderiv ℝ σ) (fderiv ℝ (fderiv ℝ σ) p) p :=
    ((hσ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) p).hasFDerivAt
  have hsymm : IsSymmSndFDerivAt ℝ σ p := (hσ.contDiffAt (x := p)).isSymmSndFDerivAt (by simp)
  have hV : HasFDerivAt (V f) (ContinuousLinearMap.prod (0 : ℝ × ℝ →L[ℝ] ℝ)
      (deriv f p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
    (hasFDerivAt_const (0 : ℝ) p).prodMk ((hf p.1).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_fst)
  have haf : HasFDerivAt (fun q : ℝ × ℝ => a q.1 * f q.1)
      ((deriv a p.1 * f p.1 + a p.1 * deriv f p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    ((ha p.1).hasDerivAt.mul (hf p.1).hasDerivAt).comp_hasFDerivAt p hasFDerivAt_fst
  have h1 : HasFDerivAt (cov a (V f) σ) _ p := (hS.clm_apply hV).add (haf.mul (hd p).hasFDerivAt)
  have e : cov a X σ = fun q => fderiv ℝ σ q ((1, 0) : ℝ × ℝ) := by ext q; simp [cov, X]
  have h2 := hS.clm_apply (hasFDerivAt_const ((1, 0) : ℝ × ℝ) p)
  rw [← e] at h2
  have e5 : ∀ v : ℝ, fderiv ℝ σ p (0, v) = v * fderiv ℝ σ p (0, 1) := by
    intro v; simpa using (fderiv ℝ σ p).map_smul v ((0 : ℝ), (1 : ℝ))
  have e6 := hsymm (1, 0) (0, f p.1)
  rw [cov, h1.fderiv, show cov a (V f) (cov a X σ) p =
    fderiv ℝ (cov a X σ) p (V f p) + a p.1 * (V f p).2 * cov a X σ p from rfl, h2.fderiv]
  simp [X, V, cov, e5 (deriv f p.1), e6]
  ring

end X4_462984

open X4_462984 OMA.S_mo_462984_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_462984_c2.main := by
  intro a f ha hf
  rw [bracket hf]
  refine ⟨trX a, trV a f, trV a (deriv f), fun σ hσ p => ?_⟩
  have hd : Differentiable ℝ σ := hσ.differentiable (by norm_num)
  have e5 : ∀ v : ℝ, fderiv ℝ σ p (0, v) = v * fderiv ℝ σ p (0, 1) := by
    intro v; simpa using (fderiv ℝ σ p).map_smul v ((0 : ℝ), (1 : ℝ))
  have hc : cov a (V (deriv f)) σ p = deriv f p.1 * fderiv ℝ σ p (0, 1) + a p.1 * deriv f p.1 * σ p := by
    rw [cov, V, e5]
  have hfa : HasDerivAt (fun t : ℝ => a (p.1 + t) * f (p.1 + t)) (deriv a p.1 * f p.1 + a p.1 * deriv f p.1) 0 := by
    have h : HasDerivAt (fun x => a x * f x) (deriv a p.1 * f p.1 + a p.1 * deriv f p.1) (p.1 + 0) := by
      rw [add_zero]; exact (ha p.1).hasDerivAt.mul (hf p.1).hasDerivAt
    exact h.comp_const_add p.1 0
  have hf' : HasDerivAt (fun t : ℝ => f (p.1 + t)) (deriv f p.1) 0 := by
    have h : HasDerivAt f (deriv f p.1) (p.1 + 0) := by rw [add_zero]; exact (hf p.1).hasDerivAt
    exact h.comp_const_add p.1 0
  have hid : ∀ c : ℝ, HasDerivAt (fun t : ℝ => t * c) c 0 := fun c => by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const c
  refine ⟨⟨fun t => (a (p.1 + t) * f (p.1 + t) - a p.1 * f p.1) * σ p + (f (p.1 + t) - f p.1) * fderiv ℝ σ p (0, 1),
      fun t => ?_, ?_⟩,
    ⟨fun t => (a (p.1 + t) * f (p.1 + t) - a p.1 * f p.1 - t * (a p.1 * deriv f p.1)) * σ p +
        (f (p.1 + t) - f p.1 - t * deriv f p.1) * fderiv ℝ σ p (0, 1), fun t => ?_, ?_⟩, ?_⟩
  · simp only [comm]
    exact dS hd p _ _
  · rw [dd ha hf hσ]
    exact ((hfa.sub_const _).mul_const _).add ((hf'.sub_const _).mul_const _)
  · convert dS hd p (a (p.1 + t) * f (p.1 + t) - a p.1 * f p.1 - t * (a p.1 * deriv f p.1))
      (f (p.1 + t) - f p.1 - t * deriv f p.1) using 1
    ext s
    rw [shiftV, comm, ← mul_assoc, ← Real.exp_add]
    congr 2
    · ring
    · ext1
      · rfl
      · simp only; ring
  · rw [dd ha hf hσ, hc]
    refine ((((hfa.sub_const _).sub (hid (a p.1 * deriv f p.1))).mul_const (σ p)).add
      (((hf'.sub_const _).sub (hid (deriv f p.1))).mul_const (fderiv ℝ σ p (0, 1)))).congr_deriv ?_
    ring
  · rw [dd ha hf hσ, hc]; ring
