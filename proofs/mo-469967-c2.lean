import OMAStatements.S_mo_469967_c2

open MeasureTheory UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ComplexConjugate
open OMA.S_mo_469967_c2

namespace OMA.S_mo_469967_c2

noncomputable section

private lemma four_dvd (A : Gamma1 4) : 4 ∣ A.val 1 0 := by
  have h := ((Gamma1_mem 4 A.val).mp A.property).2.2
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp h

private lemma lower (A : Gamma1 4) : 4 * (A.val 1 0 / 4) = A.val 1 0 :=
  Int.mul_ediv_cancel' (four_dvd A)

/- W₄ 将 [a,b;c,d] 共轭到 [d,-c/4;-4b,a]。 -/
private def flip4 (A : Gamma1 4) : Gamma1 4 :=
  ⟨⟨!![A.val 1 1, -(A.val 1 0 / 4); -4 * A.val 0 1, A.val 0 0], by
    have h := A.val.property
    rw [Matrix.det_fin_two] at h
    simp [Matrix.det_fin_two]
    linear_combination h - A.val 0 1 * lower A⟩, by
    obtain ⟨ha, hd, _⟩ := (Gamma1_mem 4 A.val).mp A.property
    apply (Gamma1_mem 4 _).mpr
    have h : (4 : ZMod 4) = 0 := by decide
    simp [ha, hd, h]⟩

private lemma flip_twice : Function.Involutive flip4 := by
  intro A
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flip4, lower]
  all_goals have := lower A; omega

private def twist (b : ℤ) : Gamma1 4 ≃ Gamma1 4 :=
  (show Gamma1 4 ≃ Gamma1 4 from ⟨flip4, flip4, flip_twice, flip_twice⟩).trans
    (MulAut.conj (delta b)).toEquiv

private lemma twist_lower (b : ℤ) (A : Gamma1 4) :
    (twist b A).val 1 0 =
      4 * A.val 1 0 + 4 * (1 + 4*b) *
        (A.val 1 1 - A.val 0 0 - (1 + 4*b) * A.val 0 1) := by
  change ((delta b).val.val * (flip4 A).val.val * Matrix.adjugate (delta b).val.val) 1 0 = _
  simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, delta, flip4]
  linear_combination 4 * lower A

private lemma twist_level {M : ℕ} {b : ℤ} (hb : (M : ℤ) ∣ 1 + 4*b) (A : Gamma1 4) :
    A ∈ level M ↔ twist b A ∈ level M := by
  change A.val ∈ Gamma0 (4*M) ↔ (twist b A).val ∈ Gamma0 (4*M)
  rw [Gamma0_mem, Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd,
    ZMod.intCast_zmod_eq_zero_iff_dvd, twist_lower]
  push_cast
  have hd : (4 : ℤ) * M ∣ 4 * (1 + 4*b) := mul_dvd_mul_left _ hb
  rw [dvd_add_left (dvd_mul_of_dvd_left hd _)]
  refine ⟨fun h => dvd_mul_of_dvd_right h _, fun h => ?_⟩
  have hc := mul_dvd_mul (four_dvd A) hb
  rw [show A.val 1 0 = A.val 1 0 * (1 + 4*b) - 4 * A.val 1 0 * b by ring]
  exact dvd_sub hc (dvd_mul_of_dvd_left h b)

private def perm {M : ℕ} {b : ℤ} (hb : (M : ℤ) ∣ 1 + 4*b) : level M ≃ level M :=
  (twist b).subtypeEquiv (p := fun A => A ∈ level M) (q := fun A => A ∈ level M)
    (twist_level hb)

private lemma intertwine (A : Gamma1 4) (z : ℍ) :
    fricke • (A • z) = flip4 A • (fricke • z) := by
  have hl : 4 * (↑(A.val 1 0 / 4) : ℝ) = ↑(A.val 1 0) := by exact_mod_cast lower A
  have h : SpecialLinearGroup.mapGL ℝ fricke * SpecialLinearGroup.mapGL ℝ A.val =
      SpecialLinearGroup.mapGL ℝ (flip4 A).val * SpecialLinearGroup.mapGL ℝ fricke := by
    apply GeneralLinearGroup.ext
    intro i j
    simp only [Units.val_mul, SpecialLinearGroup.mapGL_coe_matrix,
      SpecialLinearGroup.map_apply_coe, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [fricke, flip4]
    all_goals try rw [← hl]
    all_goals ring
  change SpecialLinearGroup.mapGL ℝ fricke • (SpecialLinearGroup.mapGL ℝ A.val • z) =
    SpecialLinearGroup.mapGL ℝ (flip4 A).val • (SpecialLinearGroup.mapGL ℝ fricke • z)
  rw [← mul_smul, ← mul_smul, h]

private lemma W_action {M : ℕ} {b : ℤ} (hb : (M : ℤ) ∣ 1 + 4*b)
    (A : level M) (z : ℍ) : W b (A • z) = perm hb A • W b z := by
  change delta b • (fricke • (A.val • z)) =
    (delta b * flip4 A.val * (delta b)⁻¹) • (delta b • (fricke • z))
  rw [intertwine, mul_smul, inv_smul_smul, mul_smul]

/- 由 Jacobi 变换公式计算 W₄ 的酉因子，包括虚部的四次方根。 -/
private lemma root_norm (z : ℍ) : ‖root z‖ = ‖2 * (z : ℂ)‖ ^ (1/2 : ℝ) := by
  unfold root
  rw [show (1/2 : ℂ) = ↑(1/2 : ℝ) by norm_num, Complex.norm_cpow_real]
  simp

private lemma phase_norm (z : ℍ) : ‖phase z‖ = 1 := by
  have hp : 0 < ‖root z‖ := by
    rw [root_norm]
    exact Real.rpow_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero two_ne_zero z.ne_zero)) _
  rw [phase, norm_div, Complex.norm_of_nonneg hp.le, div_self hp.ne']

private lemma fricke_im (z : ℍ) : (fricke • z).im = z.im / ‖2 * (z : ℂ)‖ ^ 2 := by
  change (SpecialLinearGroup.mapGL ℝ fricke • z).im = _
  rw [UpperHalfPlane.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq]
  simp [denom, SpecialLinearGroup.mapGL_coe_matrix]
  simp [fricke]

private lemma theta_fricke (z : ℍ) : theta (fricke • z) = phase z * theta z := by
  let t : ℍ := ⟨2 * (z : ℂ), by simp; positivity⟩
  have hS : 2 * (↑(fricke • z) : ℂ) = ↑(ModularGroup.S • t) := by
    rw [modular_S_smul, coe_mk, coe_specialLinearGroup_apply]
    simp [fricke, t]
    field_simp
  have hy : (fricke • z).im ^ (1/4 : ℝ) = z.im ^ (1/4 : ℝ) / ‖root z‖ := by
    rw [fricke_im, Real.div_rpow z.im_pos.le (sq_nonneg _), root_norm,
      ← Real.rpow_natCast_mul (norm_nonneg _)]
    norm_num
  unfold theta phase
  rw [hy, hS, jacobiTheta_S_smul, Complex.ofReal_div]
  change _ * (root z * jacobiTheta (2 * (z : ℂ))) = _
  ring

private lemma level_countable (M : ℕ) : Countable (level M) := by
  let e : level M → Fin 2 → Fin 2 → ℤ := fun A i j => A.val.val i j
  apply Function.Injective.countable (f := e)
  intro A B h
  apply Subtype.ext
  apply Subtype.ext
  exact Subtype.ext h

private lemma period_change {M : ℕ} {b : ℤ} (hb : (M : ℤ) ∣ 1 + 4*b) {D : Set ℍ}
    (hD : IsFundamentalDomain (level M) D volume) (F : ℍ → ℂ)
    (hF : ∀ (A : level M) z, F (A • z) = F z) :
    (∫ z in D, F z) = ∫ z in D, F (W b z) := by
  let : Countable (level M) := level_countable M
  let : MeasurableConstSMul (level M) ℍ :=
    ⟨fun A => measurable_const_smul (SpecialLinearGroup.mapGL ℝ A.val.val)⟩
  let : SMulInvariantMeasure (level M) ℍ volume :=
    ⟨fun A _ _ => measure_preimage_smul volume (SpecialLinearGroup.mapGL ℝ A.val.val) _⟩
  let w := SpecialLinearGroup.mapGL ℝ (delta b).val * SpecialLinearGroup.mapGL ℝ fricke
  have hw : W b = fun z : ℍ => w • z := by
    funext z
    dsimp only [w]
    rw [mul_smul]
    rfl
  have hm : MeasurePreserving (W b) volume volume := by
    rw [hw]
    exact measurePreserving_smul w volume
  have he : MeasurableEmbedding (W b) := by
    rw [hw]
    exact measurableEmbedding_const_smul w
  have hD' : IsFundamentalDomain (level M) (W b ⁻¹' D) volume :=
    hD.preimage_of_equiv hm.quasiMeasurePreserving (perm hb).symm.bijective (by
      intro A z
      change W b ((perm hb).symm A • z) = A • W b z
      rw [W_action hb, Equiv.apply_symm_apply])
  have hcomp (A : level M) (z : ℍ) : F (W b (A • z)) = F (W b z) := by
    rw [W_action hb, hF]
  exact (hm.setIntegral_preimage_emb he F D).symm.trans
    (hD'.setIntegral_eq hD (f := fun z => F (W b z)) hcomp)

private lemma unit_cancel {u : ℂ} (hu : ‖u‖ = 1) : u * conj u = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
  norm_num

end

end OMA.S_mo_469967_c2

theorem OMA.solution : type_of% @OMA.S_mo_469967_c2.main := by
  intro M b _hM hb D hD f g j ε η hf _hg hj ht hga hf₂ hg₂ hε hη hne hfw hgw
  let F := fun z : ℍ => f z * conj (theta z) * conj (g z)
  have hi : IntegrableOn F D volume := hf₂.integrable_mul hg₂.star
  have hF (A : level M) (z : ℍ) : F (A • z) = F z := by
    have hfa : f (A • z) = f z := hf.2.1 ⟨A.val.val, A.property⟩ z
    have hta : theta (A • z) = j A.val z * theta z := ht A.val z
    dsimp only [F]
    rw [hfa, hta, hga, map_mul, map_mul, starRingEnd_self_apply]
    linear_combination (f z * conj (theta z) * conj (g z)) * unit_cancel (hj A.val z)
  have hs : ε * η = -1 := by
    have hp : (ε - η) * (ε + η) = 0 := by linear_combination hε - hη
    have hm := (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hne)
    linear_combination ε * hm - hε
  have hsc : (ε : ℂ) * (η : ℂ) = -1 := by exact_mod_cast hs
  have hop (z : ℍ) : F (W b z) = -F z := by
    let u := j (delta b) (fricke • z) * phase z
    have hu : ‖u‖ = 1 := by simp [u, hj, phase_norm]
    have hw : theta (W b z) = u * theta z := by
      rw [W, ht, theta_fricke, ← mul_assoc]
    have hgw' : g (W b z) = η * conj u * g z := hgw z
    clear_value u
    dsimp only [F]
    rw [hfw, hw, hgw', map_mul, map_mul, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
    linear_combination (f z * conj (theta z) * conj (g z)) *
      ((u * conj u) * hsc - unit_cancel hu)
  have heq := period_change hb hD F hF
  have hi' : IntegrableOn (fun z => F (W b z)) D volume := by
    simp_rw [hop]
    exact hi.neg
  have hz : (∫ z in D, F z) + (∫ z in D, F z) = 0 := by
    conv_lhs => rhs; rw [heq]
    rw [← integral_add hi hi']
    simp [hop]
  change (∫ z in D, F z) = 0
  linear_combination hz / 2
