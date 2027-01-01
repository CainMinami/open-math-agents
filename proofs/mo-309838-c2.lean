import OMAStatements.S_mo_309838_c2

open OMA.S_mo_309838_c2

theorem OMA.solution : type_of% @OMA.S_mo_309838_c2.main := by
  classical
  intro G H K X Y _ _ _ _ _ _ _ _ _ _ _ compat
  letI act : MulAction (G × H) (X → Colors K Y) := {
    smul := fun p c x => recolor compat p.2 (c (p.1⁻¹ • x))
    one_smul := by
      intro c
      funext x
      change recolor compat (1 : H) (c ((1 : G)⁻¹ • x)) = c x
      rw [inv_one, one_smul]
      induction c x using Quotient.inductionOn with
      | _ y =>
        change Quotient.mk (MulAction.orbitRel K Y) ((1 : H) • y) = _
        rw [one_smul]
    mul_smul := by
      intro p q c
      funext x
      change recolor compat (p.2 * q.2) (c ((p.1 * q.1)⁻¹ • x)) =
        recolor compat p.2 (recolor compat q.2 (c (q.1⁻¹ • p.1⁻¹ • x)))
      rw [mul_inv_rev, mul_smul]
      induction c (q.1⁻¹ • p.1⁻¹ • x) using Quotient.inductionOn with
      | _ y =>
        change Quotient.mk (MulAction.orbitRel K Y) ((p.2 * q.2) • y) = _
        rw [mul_smul]
        rfl
  }
  let S := MulAction.orbitRel (G × H) (X → Colors K Y)
  let π : (X → Y) → X → Colors K Y := fun f x => Quotient.mk _ (f x)
  let R := Setoid.comap π S
  refine ⟨R, ?_, ?_⟩
  · intro f t
    refine Iff.trans (show R f t ↔ R t f from ⟨R.symm, R.symm⟩) ?_
    change (∃ p : G × H, p • π f = π t) ↔ _
    constructor
    · rintro ⟨⟨g,h⟩, e⟩
      have he : ∀ x, ∃ k : K, k • (h • f (g⁻¹ • x)) = t x := by
        intro x
        exact Quotient.exact (show Quotient.mk (MulAction.orbitRel K Y) (t x) =
          Quotient.mk _ (h • f (g⁻¹ • x)) from (congrFun e x).symm)
      choose k hk using he
      exact ⟨g,h,k,fun x => (hk x).symm⟩
    · rintro ⟨g,h,k,hk⟩
      refine ⟨(g,h), ?_⟩
      funext x
      change Quotient.mk (MulAction.orbitRel K Y) (h • f (g⁻¹ • x)) =
        Quotient.mk _ (t x)
      symm
      apply Quotient.sound
      exact ⟨k x, (hk x).symm⟩
  · let m : Quotient R → Quotient S := Quotient.map π (fun _ _ h => h)
    have bij : Function.Bijective m := by
      constructor
      · intro a b
        induction a using Quotient.inductionOn with
        | _ f =>
          induction b using Quotient.inductionOn with
          | _ t =>
            intro e
            exact Quotient.sound (show S (π f) (π t) from Quotient.exact e)
      · intro a
        induction a using Quotient.inductionOn with
        | _ c =>
          refine ⟨Quotient.mk R (fun x => (c x).out), ?_⟩
          change Quotient.mk S (π _) = Quotient.mk S c
          exact congrArg (Quotient.mk S) (funext fun x => Quotient.out_eq (c x))
    rw [Nat.card_congr (Equiv.ofBijective m bij)]
    letI := Fintype.ofFinite (Quotient S)
    letI := fun p : G × H => Fintype.ofFinite (MulAction.fixedBy (X → Colors K Y) p)
    rw [Nat.card_eq_fintype_card, ← MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun c => funext_iff)
