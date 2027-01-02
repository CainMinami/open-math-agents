import OMAStatements.S_mo_436975_c2

open Matrix Polynomial Complex

namespace HermitianDensity

variable {n k : ℕ}

private theorem factor (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ U : Matrix (Fin n) (Fin A.rank) ℂ, ∃ V : Matrix (Fin A.rank) (Fin n) ℂ,
      U * V = A := by
  let f := A.mulVecLin
  let e := LinearEquiv.ofFinrankEq (R := ℂ) (LinearMap.range f) (Fin A.rank → ℂ)
    (by rw [Module.finrank_pi, Fintype.card_fin]; rfl)
  let u := (LinearMap.range f).subtype ∘ₗ e.symm.toLinearMap
  let v := e.toLinearMap ∘ₗ f.rangeRestrict
  have h : u ∘ₗ v = f := by
    apply LinearMap.ext
    intro x
    change (e.symm (e (f.rangeRestrict x))).val = f x
    rw [e.symm_apply_apply]
    rfl
  refine ⟨u.toMatrix', v.toMatrix', ?_⟩
  rw [← LinearMap.toMatrix'_comp, h]
  exact LinearMap.toMatrix'_toLin' A

private theorem specialize (p : MvPolynomial (Fin n × Fin n) ℂ)
    (U : Matrix (Fin n) (Fin k) ℂ) (V : Matrix (Fin k) (Fin n) ℂ)
    (h : ∀ W : Matrix (Fin n) (Fin k) ℂ,
      MvPolynomial.eval (fun ij => (W * Wᴴ) ij.1 ij.2) p = 0) :
    MvPolynomial.eval (fun ij => (U * V) ij.1 ij.2) p = 0 := by
  -- At real parameters the two factors are adjoints. At I they become U and V.
  let a := fun z : ℂ => (1 - I * z) * (2 : ℂ)⁻¹
  let b := fun z : ℂ => (1 + I * z) * (2 : ℂ)⁻¹
  let L := fun z => a z • U + b z • Vᴴ
  let R := fun z => b z • Uᴴ + a z • V
  let s : ℂ[X] := (1 - C I * X) * C (2 : ℂ)⁻¹
  let t : ℂ[X] := (1 + C I * X) * C (2 : ℂ)⁻¹
  let g := fun ij : Fin n × Fin n => ∑ l : Fin k,
    (s * C (U ij.1 l) + t * C (Vᴴ ij.1 l)) *
    (t * C (Uᴴ l ij.2) + s * C (V l ij.2))
  let q := MvPolynomial.eval₂Hom C g p
  have he (z : ℂ) : q.eval z =
      MvPolynomial.eval (fun ij => (L z * R z) ij.1 ij.2) p := by
    have eq : (evalRingHom z).comp (MvPolynomial.eval₂Hom C g) =
        MvPolynomial.eval (fun ij : Fin n × Fin n => (L z * R z) ij.1 ij.2) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp
      · intro ij
        simp [g, s, t, L, R, a, b, Matrix.mul_apply]
    exact DFunLike.congr_fun eq p
  have hq : q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.infinite_range_of_injective Complex.ofReal_injective).mono ?_
    rintro _ ⟨x, rfl⟩
    have hr : R x = (L x)ᴴ := by
      simp [L, R, a, b, sub_eq_add_neg]
    change q.eval (x : ℂ) = 0
    rw [he, hr]
    exact h _
  have ha : a I = 1 := by norm_num [a, I_mul_I]
  have hb : b I = 0 := by norm_num [b, I_mul_I]
  simpa [hq, L, R, ha, hb] using (he I).symm

end HermitianDensity

theorem OMA.solution : type_of% @OMA.S_mo_436975_c2.main := by
  intro n r p
  constructor
  · intro h A hA
    obtain ⟨U, V, huv⟩ := HermitianDensity.factor A
    have hp := HermitianDensity.specialize p U V (fun W =>
      h _ (isHermitian_mul_conjTranspose_self W)
        ((rank_mul_le_left W Wᴴ).trans (W.rank_le_width.trans hA)))
    rwa [huv] at hp
  · exact fun h A _ hr => h A hr
