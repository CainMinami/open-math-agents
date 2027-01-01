import OMAStatements.S_mo_14189_c2

open OMA.S_mo_14189_c2

private theorem swap_dim (e : ℂ) (he : e = 1 ∨ e = -1) : swapMultiplicity e = 1 := by
  let T := (LinearEquiv.prodComm ℂ ℂ ℂ).toLinearMap
  let E := Module.End.eigenspace T e
  let f : E →ₗ[ℂ] ℂ := (LinearMap.fst ℂ ℂ ℂ).comp E.subtype
  have second (x : E) : x.val.2 = e * x.val.1 :=
    congrArg Prod.fst (Module.End.mem_eigenspace_iff.mp x.property)
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      change x.val.1 = y.val.1 at h
      exact Subtype.ext (Prod.ext h (by rw [second x, second y, h]))
    · intro z
      have hz : (z, e * z) ∈ E := by
        apply Module.End.mem_eigenspace_iff.mpr
        change (e * z, z) = (e * z, e * (e * z))
        rcases he with rfl | rfl <;> simp
      exact ⟨⟨_, hz⟩, rfl⟩
  exact (LinearEquiv.ofBijective f hf).finrank_eq.trans (Module.finrank_self ℂ)

private theorem diagonal (a b c s : ℂ) (p : ℤ) :
    inducedRealL a b c s (p,p) = a * b * Complex.Gammaℂ (s - p) := by
  rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
  by_cases h : Even p <;>
    simp [inducedRealL, h, swap_dim 1 (Or.inl rfl), swap_dim (-1) (Or.inr rfl)] <;> ring

private theorem criterion (a b c : ℂ) : respectsInduction a b c ↔ c = a * b := by
  constructor
  · intro h
    have h₁ := h [(0,0)] 1
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      diagonal, complexL, min_self, Int.cast_zero, sub_zero] at h₁
    have hn : Complex.Gammaℂ 1 ≠ 0 := by
      rw [Complex.Gammaℂ_one]
      exact div_ne_zero one_ne_zero (by exact_mod_cast Real.pi_ne_zero)
    exact mul_right_cancel₀ hn h₁.symm
  · rintro rfl H s
    apply congrArg List.prod
    apply List.map_congr_left
    rintro ⟨p,q⟩ _
    by_cases hp : p = q
    · subst q
      simp only [diagonal, complexL, min_self]
    · simp [inducedRealL, complexL, hp]

theorem OMA.solution : type_of% @OMA.S_mo_14189_c2.main := by
  refine ⟨fun a b c _ _ _ => criterion a b c, ?_⟩
  intro h
  have bad := (criterion 1 1 2).mp (h 1 1 2 one_ne_zero one_ne_zero (by norm_num))
  norm_num at bad
