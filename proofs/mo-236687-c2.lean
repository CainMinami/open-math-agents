import OMAStatements.S_mo_236687_c2

open scoped Manifold ContDiff ComplexConjugate
namespace OMA.S_mo_236687_c2
noncomputable section
private instance planeRank : Fact (Module.finrank ℝ ℂ = 2) := Complex.finrank_real_complex_fact

private theorem area (u v : ℂ) :
    Complex.orientation.volumeForm ![u,v] = (conj u * v).im := by
  rw [← Orientation.areaForm_to_volumeForm, Complex.areaForm]

private def plane : ℂ [⋀^Fin 2]→L[ℝ] ℝ :=
  ⟨⟨Complex.orientation.volumeForm.toMultilinearMap, by
      change Continuous (fun v : Fin 2 → ℂ => Complex.orientation.volumeForm v)
      have eq : (fun v : Fin 2 → ℂ => Complex.orientation.volumeForm v) =
          fun v => (conj (v 0) * v 1).im := by
        funext v
        have h : ![v 0,v 1] = v := by ext i; fin_cases i <;> rfl
        exact h ▸ area (v 0) (v 1)
      rw [eq]
      fun_prop⟩, Complex.orientation.volumeForm.map_eq_zero_of_eq⟩

private theorem eval_plane (u v : ℂ) : plane ![u,v] = (conj u * v).im :=
  area u v

private theorem tangent (g : Circle) (z u : ℂ) :
    fderiv ℝ (fun w : ℂ => g • w) z u = (g : ℂ) * u := by
  change fderiv ℝ (fun w : ℂ => (g : ℂ) * id w) z u = _
  rw [fderiv_const_mul (differentiableAt_id), fderiv_id]
  rfl

private theorem rotation : hamiltonian (fun _ => plane) := by
  refine ⟨contDiff_const, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    ext v
    simp [extDeriv_apply]
  · intro z u h
    have h₁ := h 1
    have h₂ := h Complex.I
    simp [eval_plane] at h₁ h₂
    exact Complex.ext (by simpa using h₂) (by simpa using h₁)
  · have : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact
    have hm : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun p : ℂ × ℂ => p.1 * p.2) := by
      rw [contMDiff_iff]
      exact ⟨continuous_mul, fun x y => contDiff_mul.contDiffOn⟩
    have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun g : Circle => (g : ℂ)) :=
      contMDiff_coe_sphere
    exact hm.comp (hc.prodMap (contMDiff_id (I := 𝓘(ℝ, ℂ))))
  · intro g z u v
    rw [tangent, tangent, eval_plane, eval_plane, map_mul]
    congr 1
    calc
      _ = ((g : ℂ) * conj (g : ℂ)) * (conj u * v) := by ring
      _ = _ := by rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one, one_mul]
  · unfold moment
    simp only [Complex.normSq_apply]
    change ContDiff ℝ ∞ (fun z : ℂ => -(Complex.reCLM z * Complex.reCLM z + Complex.imCLM z * Complex.imCLM z) / 2)
    fun_prop
  · intro g z
    change moment ((g : ℂ) * z) = _
    simp [moment, Complex.normSq_mul]
  · intro a z
    refine ⟨(a : ℂ) * Complex.I * z, ?_, ?_⟩
    · have h := (((((hasDerivAt_id' (0 : ℝ)).mul_const a).ofReal_comp).mul_const
        Complex.I).cexp).mul_const z
      simpa [Circle.smul_def, smul_eq_mul] using h
    · intro v
      have hr := ((hasDerivAt_id' (0 : ℝ)).mul_const v.re).const_add z.re
      have hi := ((hasDerivAt_id' (0 : ℝ)).mul_const v.im).const_add z.im
      have h := (((((hr.mul hr).add (hi.mul hi)).neg).div_const 2).const_mul a)
      simp only [moment, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      rw [eval_plane]
      convert! h using 1
      simp [Complex.mul_im, Complex.mul_re]
      ring

private theorem abelian (H K : Subgroup Circle) : sameType H K ↔ H = K := by
  constructor
  · rintro ⟨g,h⟩
    ext x
    simpa [mul_comm g x, mul_assoc] using h x
  · rintro rfl
    exact ⟨1, fun h => by simp⟩

private theorem generic : stratum ⊥ = ({0} : Set ℂ)ᶜ := by
  ext z
  change sameType (MulAction.stabilizer Circle z) ⊥ ↔ z ≠ 0
  rw [abelian]
  constructor
  · intro h hz
    subst z
    have hm : Circle.exp Real.pi ∈ MulAction.stabilizer Circle (0 : ℂ) := by
      rw [MulAction.mem_stabilizer_iff]
      change (_ : ℂ) * 0 = 0
      exact mul_zero _
    rw [h, Subgroup.mem_bot] at hm
    exact Circle.exp_pi_ne_one hm
  · intro hz
    apply le_bot_iff.mp
    intro g hg
    rw [MulAction.mem_stabilizer_iff] at hg
    rw [Subgroup.mem_bot, ← Circle.coe_eq_one]
    exact mul_right_cancel₀ hz (show (g : ℂ) * z = 1 * z by rw [one_mul]; exact hg)

private theorem zero_level (z : Level) : z.val = 0 := by
  have h := z.property
  simpa [moment, Complex.normSq_eq_zero] using h

private theorem full : piece ⊤ = Set.univ := by
  apply Set.eq_univ_of_forall
  intro q
  induction q using Quotient.inductionOn with
  | _ z =>
    refine ⟨z, ?_, rfl⟩
    change sameType (MulAction.stabilizer Circle z.val) ⊤
    rw [abelian, zero_level]
    ext g
    simp [MulAction.mem_stabilizer_iff]

private theorem connected : ConnectedSpace Reduced := by
  let o : Level := ⟨0, by simp [moment]⟩
  have hs : (Set.univ : Set Reduced).Subsingleton := by
    intro x _ y _
    induction x using Quotient.inductionOn with
    | _ z =>
      induction y using Quotient.inductionOn with
      | _ w =>
        have he : z = w := Subtype.ext ((zero_level z).trans (zero_level w).symm)
        rw [he]
  exact connectedSpace_iff_univ.mpr ⟨⟨Quotient.mk levelRel o, Set.mem_univ _⟩,
    hs.isPreconnected⟩

end
end OMA.S_mo_236687_c2

open OMA.S_mo_236687_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_236687_c2.main := by
  refine ⟨inferInstance, inferInstance, inferInstance, ⟨_, rotation⟩, connected,
    ⊥, ⊤, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change IsClosed ({1} : Set Circle)
    exact isClosed_singleton
  · exact isClosed_univ
  · rw [generic]
    exact isOpen_compl_singleton
  · rw [generic]
    exact dense_compl_singleton _
  · rw [full]
    exact isOpen_univ
  · rw [full]
    exact dense_univ
  · rw [abelian]
    intro h
    apply Circle.exp_pi_ne_one
    rw [← Subgroup.mem_bot, h]
    exact Subgroup.mem_top _
