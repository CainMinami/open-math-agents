import OMAStatements.S_mo_330474_c2

open OMA.S_mo_330474_c2

namespace FourSquares

private def product {R : Type} [CommRing R] (p x : Fin 4 → R) : Fin 4 → R :=
  ![p 0*x 0 - p 1*x 1 - p 2*x 2 - p 3*x 3,
    p 0*x 1 + p 1*x 0 + p 2*x 3 - p 3*x 2,
    p 0*x 2 - p 1*x 3 + p 2*x 0 + p 3*x 1,
    p 0*x 3 + p 1*x 2 - p 2*x 1 + p 3*x 0]

private noncomputable def left (p : E 4) : E 4 →ₗ[ℝ] E 4 where
  toFun x := WithLp.toLp 2 (product p x)
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [product] <;> ring
  map_smul' c x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [product] <;> ring

private theorem integral {p x : E 4} (hp : p ∈ grid 4) (hx : x ∈ grid 4) :
    left p x ∈ grid 4 := by
  change ∀ i, ∃ z : ℤ, p i = (z : ℝ) at hp
  change ∀ i, ∃ z : ℤ, x i = (z : ℝ) at hx
  choose a ha using hp
  choose b hb using hx
  intro i
  refine ⟨product a b i, ?_⟩
  change product p x i = _
  fin_cases i <;> simp [product, ha, hb]

private theorem length_mul (p x : E 4) : ‖left p x‖ = ‖p‖ * ‖x‖ := by
  have h : ‖left p x‖ ^ 2 = (‖p‖ * ‖x‖) ^ 2 := by
    rw [mul_pow]
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Real.norm_eq_abs,
      sq_abs, left, product]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp h

private noncomputable def e : E 4 := WithLp.toLp 2 ![1, 0, 0, 0]

private theorem e_mem : e ∈ grid 4 := by
  intro i
  refine ⟨![1, 0, 0, 0] i, ?_⟩
  fin_cases i <;> simp [e]

private theorem e_norm : ‖e‖ = 1 := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_four, e]

private theorem left_e (p : E 4) : left p e = p := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [left, product, e]

private theorem minimum {d : ℕ} (x : E d) (hx : x ∈ grid d) (hn : x ≠ 0) :
    1 ≤ ‖x‖ := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hn (PiLp.ext h)
  obtain ⟨z, hz⟩ := hx i
  refine le_trans ?_ (PiLp.norm_apply_le x i)
  rw [hz, Real.norm_eq_abs]
  rw [hz] at hi
  have h : z ≠ 0 := by intro he; subst z; exact hi (Int.cast_zero)
  exact_mod_cast Int.one_le_abs h

end FourSquares

open FourSquares

theorem OMA.solution : type_of% @OMA.S_mo_330474_c2.main := by
  refine ⟨⟨LinearEquiv.refl ℝ (E 4), (Set.image_id (grid 4)).symm⟩, ⟨e, e_mem, e_norm⟩, minimum, ?_⟩
  intro p hp hn
  have h : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  let U : E 4 →ₗᵢ[ℝ] E 4 :=
    { toLinearMap := ‖p‖⁻¹ • left p
      norm_map' := by
        intro x
        change ‖‖p‖⁻¹ • left p x‖ = ‖x‖
        rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg p),
          length_mul, inv_mul_cancel_left₀ h] }
  let R := U.toLinearIsometryEquiv rfl
  have scale (x : E 4) : ‖p‖ • R x = left p x := by
    change ‖p‖ • ‖p‖⁻¹ • left p x = _
    rw [smul_smul, mul_inv_cancel₀ h, one_smul]
  refine ⟨R, ⟨e, e_mem, (scale e).trans (left_e p)⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  change ‖p‖ • R x ∈ grid 4
  rw [scale]
  exact integral hp hx
