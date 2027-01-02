import OMAStatements.S_mo_231449_c2

namespace OMA.S_mo_231449_c2

noncomputable section

variable {H K : Type} [Ring H] [Ring K] [HopfAlgebra ℂ H] [HopfAlgebra ℂ K]
  [FiniteDimensional ℂ H] [FiniteDimensional ℂ K]

private theorem mem_lifts (χ : CentralChar H) :
    χ ∈ lifts H ↔ χ ^ 2 = 1 ∧ ∀ x : H, IsGroupLikeElem ℂ x →
      χ.val x = LinearMap.det (LinearMap.mul ℂ H x) := by
  classical
  simp [lifts]

private theorem sign_sq (H : Type) [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] :
    WithConv.toConv (signRep H) ^ 2 = 1 := by
  have h : (∏ χ ∈ lifts H, χ) ^ 2 = 1 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_one fun χ hχ => ((mem_lifts χ).mp hχ).1
  exact congrArg Subtype.val h

/-- 群状元素的余乘法使卷积在该点成为普通乘法。 -/
private def evalAt (x : H) (hx : IsGroupLikeElem ℂ x) : CentralChar H →* ℂ where
  toFun χ := χ.val x
  map_one' := by
    change (1 : WithConv (H →ₐ[ℂ] ℂ)) x = 1
    rw [AlgHom.convOne_apply, hx.counit_eq_one, map_one]
  map_mul' χ ψ := by
    change (χ.val * ψ.val) x = χ.val x * ψ.val x
    rw [AlgHom.convMul_apply, hx.comul_eq_tmul_self]
    simp

private theorem sign_eval (x : H) (hx : IsGroupLikeElem ℂ x) :
    signRep H x = LinearMap.det (LinearMap.mul ℂ H x) ^ (lifts H).card := by
  change evalAt x hx (∏ χ ∈ lifts H, χ) = _
  rw [map_prod, ← Finset.prod_const]
  exact Finset.prod_congr rfl fun χ hχ => ((mem_lifts χ).mp hχ).2 x hx

/-- 沿双代数同构拉回保持卷积，故也保持中心。 -/
private def pull (e : H ≃ₐc[ℂ] K) :
    WithConv (K →ₐ[ℂ] ℂ) ≃* WithConv (H →ₐ[ℂ] ℂ) where
  toFun χ := WithConv.toConv (χ.ofConv.comp e.toBialgHom.toAlgHom)
  invFun χ := WithConv.toConv (χ.ofConv.comp e.symm.toBialgHom.toAlgHom)
  left_inv χ := by
    apply WithConv.ofConv_injective
    ext y
    change χ (e (e.symm y)) = χ y
    rw [e.apply_symm_apply]
  right_inv χ := by
    apply WithConv.ofConv_injective
    ext x
    change χ (e.symm (e x)) = χ x
    rw [e.symm_apply_apply]
  map_mul' χ ψ := by
    apply WithConv.ofConv_injective
    apply AlgHom.toLinearMap_injective
    exact LinearMap.convMul_comp_coalgHom_distrib
      (WithConv.toConv χ.ofConv.toLinearMap) (WithConv.toConv ψ.ofConv.toLinearMap)
      e.toBialgHom.toCoalgHom

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ K] in
private theorem det_transport (e : H ≃ₐc[ℂ] K) (x : H) :
    LinearMap.det (LinearMap.mul ℂ K (e x)) = LinearMap.det (LinearMap.mul ℂ H x) := by
  have h := LinearMap.det_conj (LinearMap.mul ℂ H x) e.toAlgEquiv.toLinearEquiv
  refine Eq.trans (congrArg LinearMap.det ?_) h
  ext y
  change e x * y = e (x * e.symm y)
  rw [map_mul, e.apply_symm_apply]

private theorem sign_transport (e : H ≃ₐc[ℂ] K) (x : H) :
    signRep K (e x) = signRep H x := by
  let p : CentralChar K ≃* CentralChar H := Submonoid.centerCongr (pull e)
  have hm (χ : CentralChar K) : χ ∈ lifts K ↔ p χ ∈ lifts H := by
    rw [mem_lifts, mem_lifts, ← map_pow, ← map_one p, p.injective.eq_iff]
    refine and_congr_right fun _ => ⟨fun h y hy => ?_, fun h y hy => ?_⟩
    · change χ.val (e y) = _
      rw [h (e y) (hy.map e), det_transport]
    · obtain ⟨z, rfl⟩ := (show Function.Surjective e from e.toEquiv.surjective) y
      rw [det_transport]
      exact h z ((isGroupLikeElem_map_equiv e).mp hy)
  have h : p (∏ χ ∈ lifts K, χ) = ∏ χ ∈ lifts H, χ := by
    rw [map_prod]
    exact Finset.prod_equiv p.toEquiv hm (fun _ _ => rfl)
  exact congrArg (fun χ : CentralChar H => χ.val x) h

section GroupAlgebra

open MonoidAlgebra

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

private def regularSign (G : Type) [Group G] [Fintype G] [DecidableEq G] : G →* ℂ where
  toFun g := ((Equiv.Perm.sign (Equiv.mulLeft g) : ℤ) : ℂ)
  map_one' := by
    have h : Equiv.mulLeft (1 : G) = 1 := by ext y; exact one_mul y
    simp [h]
  map_mul' g h := by
    have he : Equiv.mulLeft (g * h) = Equiv.mulLeft g * Equiv.mulLeft h := by
      ext y
      exact mul_assoc g h y
    simp [he]

private theorem regularSign_sq (G : Type) [Group G] [Fintype G] [DecidableEq G] :
    regularSign G ^ 2 = 1 := by
  ext g
  change (((Equiv.Perm.sign (Equiv.mulLeft g) : ℤ) : ℂ) ^ 2) = 1
  rw [← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq]
  simp

/-- 正则基在左乘下按原题的置换重排。 -/
private theorem group_det (g : G) :
    LinearMap.det (LinearMap.mul ℂ (MonoidAlgebra ℂ G) (single g 1)) = regularSign G g := by
  let b := MonoidAlgebra.basis G ℂ
  let f := LinearMap.mul ℂ (MonoidAlgebra ℂ G) (single g 1)
  have hf : f ∘ b = b ∘ Equiv.mulLeft g := by
    funext y
    change single g (1 : ℂ) * single y 1 = single (g * y) 1
    rw [single_mul_single, one_mul]
  have hd := b.det_comp f b
  rw [hf, AlternatingMap.map_perm, b.det_self, mul_one] at hd
  simpa [Units.smul_def, regularSign] using hd.symm

private theorem group_lifts (G : Type) [Group G] [Fintype G] [DecidableEq G] :
    (lifts (MonoidAlgebra ℂ G)).card = 1 := by
  let L := MonoidAlgebra.liftMulEquiv ℂ ℂ G
  let χ : CentralChar (MonoidAlgebra ℂ G) :=
    ⟨L (regularSign G), Submonoid.mem_center_iff.mpr fun ψ => mul_comm ψ _⟩
  have hχ (g : G) : χ.val (single g 1) = regularSign G g := by
    change MonoidAlgebra.lift ℂ ℂ G (regularSign G) (single g 1) = _
    simp
  apply Finset.card_eq_one.mpr
  refine ⟨χ, ?_⟩
  ext ψ
  rw [Finset.mem_singleton, mem_lifts]
  constructor
  · intro h
    apply Subtype.ext
    apply WithConv.ofConv_injective
    apply (MonoidAlgebra.lift ℂ ℂ G).symm.injective
    apply MonoidHom.ext
    intro g
    change ψ.val (single g 1) = χ.val (single g 1)
    rw [h.2 _ (isGroupLikeElem_single_one g), group_det, hχ]
  · rintro rfl
    constructor
    · apply Subtype.ext
      change L (regularSign G) ^ 2 = 1
      rw [← map_pow, regularSign_sq, map_one]
    · intro x hx
      obtain ⟨g, rfl⟩ := isGroupLikeElem_iff_mem_range_single_one.mp hx
      rw [hχ, group_det]

end GroupAlgebra

end

end OMA.S_mo_231449_c2

open OMA.S_mo_231449_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_231449_c2.main := by
  refine ⟨fun H _ _ _ _ => ⟨sign_sq H, fun x hx => sign_eval x hx⟩,
    fun _ _ _ _ _ _ _ _ _ _ e x => sign_transport e x, ?_⟩
  intro G _ _ _
  refine ⟨group_lifts G, fun g => ?_⟩
  rw [sign_eval _ (MonoidAlgebra.isGroupLikeElem_single_one g), group_lifts, pow_one, group_det]
  rfl
