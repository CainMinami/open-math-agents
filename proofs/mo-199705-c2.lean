import OMAStatements.S_mo_199705_c2
open NumberField Module OMA.S_mo_199705_c2

/- The degree-two obstruction adapts the proof of mo-199705. -/
private theorem obstruction :
    ¬ ∀ (E : Type) [Field E] [NumberField E], 1 < finrank ℚ E →
      ∀ m : ℕ, 0 < m → HasExtension E m false := by
  intro h
  let K := CyclotomicField 3 ℚ
  have : IsCyclotomicExtension {3} ℚ K := CyclotomicField.isCyclotomicExtension 3 ℚ
  have d : Module.finrank ℚ K = 2 := IsCyclotomicExtension.finrank (n := 3) K (Polynomial.cyclotomic.irreducible_rat (by decide))
  have c : (discr K).natAbs = 3 := by
   rw [IsCyclotomicExtension.Rat.discr_prime (p := 3)]; decide
  obtain ⟨L, _, _, _, r, u, _⟩ := h K (by omega) 2 (by decide)
  have l := Module.finrank_mul_finrank ℚ K L
  rw [d, r] at l
  have b := abs_discr_ge (K := L) (by omega)
  rw [c] at u
  have i : |discr L| = 9 := by rw [← Int.natCast_natAbs, u]; decide
  rw [← l, i] at b
  have p : (9/4)^4 ≤ (3*Real.pi/4)^4 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.pi_gt_three]) 4
  norm_num at b p
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_199705_c2.main := by
  refine ⟨obstruction, ?_, ?_⟩
  · intro d D
    refine (NumberField.finite_of_discr_bdd ℂ D).subset ?_
    intro F h
    let : NumberField F.val := @NumberField.mk _ _ inferInstance F.prop
    change |discr F.val| ≤ (D : ℤ)
    rw [← Int.natCast_natAbs, h.2]
  intro K _ _ hk n _ inf
  let b := Field.powerBasisOfFiniteOfSeparable ℚ K
  constructor
  · rintro ⟨L, _, _, _, hr, hd, hs⟩
    let f : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
    let e := f.equivFieldRange
    let : FiniteDimensional ℚ f.fieldRange := e.toLinearEquiv.finiteDimensional
    let : NumberField f.fieldRange := @NumberField.mk _ _ inferInstance inferInstance
    refine ⟨⟨f.fieldRange, inferInstance⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · exact e.toLinearEquiv.finrank_eq.symm.trans
        ((finrank_mul_finrank ℚ K L).symm.trans (by rw [hr]))
    · exact (congrArg Int.natAbs (discr_eq_discr_of_algEquiv L e).symm).trans hd
    · intro hi
      exact (Nat.card_congr (AlgEquiv.arrowCongr e (@AlgEquiv.refl ℚ ℝ _ _ _))).symm.trans (hs hi)
    · let g := e.toAlgHom.comp (IsScalarTower.toAlgHom ℚ K L)
      exact ⟨(b.liftEquiv g).val, (b.liftEquiv g).property⟩
  · rintro ⟨F, ⟨hr, hd⟩, hs, x, hx⟩
    let : NumberField F.val := @NumberField.mk _ _ inferInstance F.prop
    let : Algebra K F.val := (b.lift x hx).toRingHom.toAlgebra
    refine ⟨F.val, inferInstance, inferInstance, inferInstance, ?_, hd, hs⟩
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < finrank ℚ K)
      ((finrank_mul_finrank ℚ K F.val).trans hr)
