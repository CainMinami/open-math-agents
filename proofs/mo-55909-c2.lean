import OMAStatements.S_mo_55909_c2

namespace OMA.S_mo_55909_c2
noncomputable section
open Complex
variable {Γ : Type} [AddCommGroup Γ]

private theorem extendModes {P : Obs Γ → Prop}
    (add : ∀ f g, P f → P g → P (f + g))
    (scale : ∀ (c : ℂ) f, P f → P (c • f))
    (basis : ∀ k, P (mode k)) (f : Obs Γ) : P f := by
  induction f using Finsupp.induction_linear with
  | zero => simpa using scale 0 _ (basis 0)
  | add f g hf hg => exact add f g hf hg
  | single k c => simpa [mode, ← Finsupp.single_smul] using scale c _ (basis k)

private theorem convMode (w : Γ → Γ → ℂ) (k l : Γ) :
    convolution w (mode k) (mode l) = w k l • mode (k+l) := by
  simp [convolution, mode, Finsupp.linearCombination_single]

variable (B : Γ →+ Γ →+ ℝ)
private def phase (h : ℝ) (k l : Γ) : ℂ := exp (h * I * (B k l : ℂ) / 2)
private def op (h : ℝ) : ProductMap Γ := convolution (phase B h)

private theorem onModes (h : ℝ) (k l : Γ) :
    op B h (mode k) (mode l) = phase B h k l • mode (k+l) :=
  convMode _ _ _

private theorem assocOp (h : ℝ) (f g u : Obs Γ) :
    op B h (op B h f g) u = op B h f (op B h g u) := by
  induction f using extendModes with
  | add f g hf hg => simp [hf, hg]
  | scale c f hf => simp [hf]
  | basis k =>
    induction g using extendModes with
    | add f g hf hg => simp [hf, hg]
    | scale c f hf => simp [hf]
    | basis l =>
      induction u using extendModes with
      | add f g hf hg => simp [hf, hg]
      | scale c f hf => simp [hf]
      | basis m =>
        simp only [onModes, map_smul, LinearMap.smul_apply, smul_smul,
          phase, ← exp_add, map_add, AddMonoidHom.add_apply, ofReal_add, add_assoc]
        congr 2
        ring

private theorem dphase (k l : Γ) :
    HasDerivAt (fun h => phase B h k l) (I * (B k l : ℂ) / 2) 0 := by
  have hd : HasDerivAt (fun h : ℝ => (h : ℂ)) 1 0 := by
    simpa using! (ofRealCLM.hasDerivAt (x := (0 : ℝ)))
  simpa [phase] using (((hd.mul_const I).mul_const (B k l : ℂ)).div_const 2).cexp

private theorem correspondence (skew : ∀ k l, B k l = -B l k) (H f : Obs Γ) (m : Γ) :
    HasDerivAt (fun h => (op B h H f - op B h f H) m)
      (I * poisson B H f m) 0 := by
  induction H using extendModes with
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, add_sub_add_comm, Finsupp.add_apply, mul_add]
    exact ha.add hb
  | scale c a ha =>
    simp only [map_smul, LinearMap.smul_apply, ← smul_sub, Finsupp.smul_apply, smul_eq_mul]
    rw [mul_left_comm]
    exact ha.const_mul c
  | basis k =>
    induction f using extendModes with
    | add a b ha hb =>
      simp only [map_add, LinearMap.add_apply, add_sub_add_comm, Finsupp.add_apply, mul_add]
      exact ha.add hb
    | scale c a ha =>
      simp only [map_smul, LinearMap.smul_apply, ← smul_sub, Finsupp.smul_apply, smul_eq_mul]
      rw [mul_left_comm]
      exact ha.const_mul c
    | basis l =>
      simp only [onModes, poisson, convMode, Finsupp.sub_apply, Finsupp.smul_apply,
        smul_eq_mul, add_comm l k]
      have hd := ((dphase B k l).sub (dphase B l k)).mul_const (mode (k+l) m)
      simp only [Pi.sub_apply, sub_mul] at hd
      convert! hd using 1
      rw [skew l k, ofReal_neg]
      ring

end
end OMA.S_mo_55909_c2

open OMA.S_mo_55909_c2

theorem OMA.solution : type_of% @OMA.S_mo_55909_c2.main := by
  intro Γ inst B skew
  refine ⟨⟨op B, ?_, ?_, ?_, ?_, onModes B, correspondence B skew⟩⟩
  · unfold op
    congr 1
    funext k l
    simp [phase]
  · intro h
    apply LinearMap.ext
    intro f
    induction f using extendModes with
    | add f g hf hg => simp only [map_add, hf, hg]
    | scale c f hf => simp only [map_smul, hf]
    | basis k => simp [onModes, phase]
  · intro h f
    induction f using extendModes with
    | add f g hf hg => simp [hf, hg]
    | scale c f hf => simp [hf]
    | basis k => simp [onModes, phase]
  · intro h f g
    exact LinearMap.ext (assocOp B h f g)
