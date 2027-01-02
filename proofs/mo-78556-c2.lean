import OMAStatements.S_mo_78556_c2

open OMA.S_mo_78556_c2 MulAction

private theorem invariant {n : ℕ} (g h : Sn n) (w : FreeGroup Bool) (k : Powers g) :
    word g (k • h) w = 1 ↔ word g h w = 1 := by
  let u := ConjAct.ofConjAct k.val
  have hc : Commute g u := by
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp k.property
    unfold u
    rw [← hi, map_zpow]
    exact (Commute.refl g).zpow_right i
  have he : MulAut.conj u (word g h w) = word g (k • h) w := by
    unfold word
    apply FreeGroup.lift_unique ((MulAut.conj u).toMonoidHom.comp
      (FreeGroup.lift (fun b : Bool => if b then h else g)))
    intro b
    simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
    cases b
    · change u * g * u⁻¹ = g
      rw [← hc.eq, mul_assoc, mul_inv_cancel, mul_one]
    · rfl
  rw [← he, map_eq_one_iff _ (MulAut.conj u).injective]

theorem OMA.solution : type_of% @OMA.S_mo_78556_c2.main := by
  classical
  intro n g w
  let _ := Fintype.ofFinite (orbitRel.Quotient (Powers g) (Sn n))
  let _ := Fintype.ofFinite (Powers g)
  let f (h : Sn n) : ℕ := if word g h w = 1 then 1 else 0
  let e := selfEquivSigmaOrbits (Powers g) (Sn n)
  change _ = ∑ q : orbitRel.Quotient (Powers g) (Sn n),
    if word g q.out w = 1 then orderOf g / Nat.card (stabilizer (Powers g) q.out) else 0
  rw [Finset.card_filter]
  change (∑ h, f h) = _
  rw [← Equiv.sum_comp e.symm f, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro q _
  have hc := card_orbit_mul_card_stabilizer_eq_card_group (Powers g) q.out
  have ho : Fintype.card (Powers g) = orderOf g := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, MulEquiv.orderOf_eq]
  rw [← ho, ← hc, Nat.card_eq_fintype_card, Nat.mul_div_cancel _ (Fintype.card_pos)]
  have hf (y : orbit (Powers g) q.out) : f (e.symm ⟨q,y⟩) = f q.out := by
    change f y.val = _
    obtain ⟨k, hk⟩ := mem_orbit_iff.mp y.property
    unfold f
    rw [← hk]
    simp only [invariant]
  simp only [hf, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  unfold f
  split <;> simp
