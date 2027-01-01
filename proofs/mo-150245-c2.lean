import OMAStatements.S_mo_150245_c2
open OMA.S_mo_150245_c2 Polynomial
noncomputable section

namespace Hopf
def p (i : Fin 3) : Phase →L[ℝ] ℝ := ContinuousLinearMap.proj i
def a (d : ℝ) : Phase →L[ℝ] Phase :=
  ContinuousLinearMap.pi ![d • p 0 - p 1, p 0 + d • p 1, 0]
def e : Phase := ![0,0,1]
def drift (x : Phase) : ℝ :=
  Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) - Real.sqrt (x 2 ^ 2)
def model (k d : ℝ) (x : Phase) : Phase := a d x + (k * drift x) • e

lemma spec (d : ℝ) :
    (a d).toLinearMap.charpoly = X * ((X - C d)^2 + C ((1 : ℝ)^2)) := by
  rw [← LinearMap.charpoly_toMatrix _ (Pi.basisFun ℝ (Fin 3))]
  simp [Matrix.charpoly, Matrix.det_fin_three, a, p]
  ring

lemma driftD : HasFDerivAt drift (0 : Phase →L[ℝ] ℝ) e := by
  have h (i : Fin 3) := (p i).hasFDerivAt (x := e)
  have H (i : Fin 3) := (h i).mul (h i)
  have h₁ := (((H 0).add (H 1)).add (H 2)).sqrt (by simp [p,e])
  have h₂ := (H 2).sqrt (by simp [p,e])
  unfold drift
  simpa [p, e, pow_two] using! h₁.sub h₂

lemma scaling (r : ℝ) (hr : 0 < r) (x : Phase) : drift (r • x) = r * drift x := by
  simp only [drift, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_add,
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le, mul_sub]

lemma chart (F : Phase → Phase) (h : Homogeneous F) (γ : ℝ → Phase)
    (hc : IntegralCurve F γ) (l : Phase →L[ℝ] ℝ) (t : ℝ) (ht : 0 < l (γ t)) :
    let u := fun s : ℝ ↦ (l (γ s))⁻¹ • γ s
    l (u t) = 1 ∧ HasDerivAt u (F (u t) - l (F (u t)) • u t) t ∧
    HasDerivAt (fun s ↦ l (γ s)) (l (γ t) * l (F (u t))) t := by
  dsimp only
  have hl : HasDerivAt (fun s => l (γ s)) (l (F (γ t))) t :=
    l.hasFDerivAt.comp_hasDerivAt t (hc t)
  rw [h _ (inv_pos.mpr ht), map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  refine ⟨inv_mul_cancel₀ ht.ne', ?_, by rwa [mul_inv_cancel_left₀ ht.ne']⟩
  convert (hl.inv ht.ne').smul (hc t) using 1
  all_goals try rfl
  simp only [smul_smul, sub_eq_add_neg, ← neg_smul, div_eq_mul_inv]
  module


lemma family (k : ℝ) : FamilyAt (model k) e e a := by
  intro d
  refine ⟨?_, ?_, ?_⟩
  · intro r hr x
    simp only [model, map_smul, scaling r hr, smul_add, smul_smul]
    rw [mul_left_comm k]
  · intro x
    constructor
    · intro hx
      have h0 : d * x 0 - x 1 = 0 := by
        simpa [model,a,p,e] using congrFun hx 0
      have h1 : x 0 + d * x 1 = 0 := by
        simpa [model,a,p,e] using congrFun hx 1
      have hz : x 0 ^ 2 + x 1 ^ 2 = 0 := by
        linear_combination x 0 * h1 - x 1 * h0
      have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 1)]
      have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0)]
      refine ⟨x 2, ?_⟩
      funext i
      fin_cases i <;> simp [e,hx0,hx1]
    · rintro ⟨r,rfl⟩
      funext i
      fin_cases i <;> simp [model,drift,a,p,e]
  · simpa [model] using (a d).hasFDerivAt.add ((driftD.const_mul k).smul_const e)

lemma noCycle (d : ℝ) (γ : ℝ → Phase) : ¬ Cycle (model 1 d) γ := by
  rintro ⟨hc, ⟨T,hT,hper⟩, s,t,hne⟩
  let z := fun u => γ u 2
  have hd (u : ℝ) : HasDerivAt z (drift (γ u)) u := by
    simpa [z,model,a,e] using hasDerivAt_pi.mp (hc u) 2
  have hm : Monotone z := by
    apply monotone_of_deriv_nonneg (fun u => (hd u).differentiableAt)
    intro u
    rw [(hd u).deriv, drift]
    exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (γ u 0), sq_nonneg (γ u 1)]))
  have bound (u v : ℝ) : z u ≤ z v := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((u-v)/T)
    have hi := (div_lt_iff₀ hT).mp hn
    have he : z (v + n*T) = z v := congrFun (hper.nat_mul n v) 2
    exact (hm (show u ≤ v + n*T by linarith)).trans_eq he
  have hz : z = fun _ => z 0 := funext fun u => le_antisymm (bound u 0) (bound 0 u)
  have axis (u : ℝ) : γ u = z u • e := by
    have h := hd u
    rw [hz] at h
    have he := sub_eq_zero.mp (show drift (γ u) = 0 from h.unique (hasDerivAt_const u _))
    have hs := congrArg (fun x : ℝ => x^2) he
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hs
    have h0 : γ u 0 = 0 := by nlinarith [sq_nonneg (γ u 1)]
    have h1 : γ u 1 = 0 := by nlinarith [sq_nonneg (γ u 0)]
    funext i
    fin_cases i <;> simp [e,z,h0,h1]
  exact hne (by rw [axis s, axis t, hz])

lemma circles (ε : ℝ) (hε : 0 < ε) :
    ∃ γ, Cycle (model 0 0) γ ∧ ∀ t, ‖γ t - e‖ < ε := by
  let r := ε / 2
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < ε := by unfold r; linarith
  let γ : ℝ → Phase := fun t => ![r * Real.cos t, r * Real.sin t, 1]
  refine ⟨γ, ⟨?_, ⟨2 * Real.pi, by positivity, ?_⟩, 0, Real.pi, ?_⟩, ?_⟩
  · intro t
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa [γ,model,a,p] using (Real.hasDerivAt_cos t).const_mul r
    · simpa [γ,model,a,p] using (Real.hasDerivAt_sin t).const_mul r
    · simpa [γ,model,a,p] using hasDerivAt_const t (1 : ℝ)
  · intro t
    simp [γ, Real.cos_periodic t, Real.sin_periodic t]
  · intro h
    have h' := congrFun h 0
    simp [γ] at h'
    linarith
  · intro t
    rw [pi_norm_lt_iff hε]
    intro i
    fin_cases i <;> simp [γ,e,Real.norm_eq_abs,abs_of_pos hr,hε]
    · exact lt_of_le_of_lt (mul_le_of_le_one_right hr.le (Real.abs_cos_le_one t)) hr'
    · exact lt_of_le_of_lt (mul_le_of_le_one_right hr.le (Real.abs_sin_le_one t)) hr'

end Hopf
open Hopf

theorem OMA.solution : type_of% @OMA.S_mo_150245_c2.main := by
  have he : e ≠ 0 := fun h => by simpa [e] using congrFun h 2
  exact ⟨chart, model 0, model 1, e, e, a, id, fun _ => 1, 0, he, he,
    ⟨1, (one_smul ℝ e).symm⟩, family 0, family 1, spec, rfl, one_ne_zero,
    differentiableAt_id, by simp, circles, noCycle⟩
