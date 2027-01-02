import OMAStatements.S_mo_381972_c2
open OMA.S_mo_381972_c2

private def model (A : Type) (s : A ≃ A ⊕ A) : Derivation where
  D X := A × X
  map f := Prod.map id f
  ident _ _ := rfl
  comp _ _ _ := rfl
  add X Y := Equiv.prodSumDistrib A X Y
  naturalAdd f g x := by rcases x with ⟨a,x|y⟩ <;> rfl
  mul X Y := ((Equiv.prodCongr s (Equiv.refl (X × Y))).trans
    (Equiv.sumProdDistrib A A (X × Y))).trans
    (Equiv.sumCongr (Equiv.prodAssoc A X Y).symm ⟨fun p => (p.2.1,p.1,p.2.2), fun p => (p.2.1,p.1,p.2.2), fun _ => rfl, fun _ => rfl⟩)
  naturalMul f g x := by
    rcases x with ⟨a,x,y⟩
    simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply, id_eq]
    cases s a <;> rfl

private theorem realize (A : Type) (s : A ≃ A ⊕ A) :
    ∃ (d : Derivation) (e : d.D Unit ≃ A), ∀ x, Sum.map e e (split d x) = s (e x) := by
  refine ⟨model A s, Equiv.prodPUnit A, ?_⟩
  rintro ⟨a,u⟩
  change Sum.map (Prod.fst : A × Unit → A) (Prod.fst : A × Unit → A)
    (Sum.map Prod.fst Prod.snd
      (Sum.map (fun p : A × Unit × Unit => ((p.1,p.2.1),p.2.2))
        (fun p : A × Unit × Unit => (p.2.1,p.1,p.2.2))
        (Equiv.sumProdDistrib A A (Unit × Unit) (s a,u,u)))) = s a
  cases s a <;> rfl

private theorem bij (d : Derivation) : Function.Bijective (split d) := by
  let e : d.D Unit ≃ d.D (Unit × Unit) :=
    { toFun := d.map (fun u => (u,u))
      invFun := d.map Prod.fst
      left_inv := fun x => by rw [← d.comp]; exact d.ident _ x
      right_inv := fun x => by rw [← d.comp]; exact d.ident _ x }
  exact ((e.trans (d.mul Unit Unit)).trans
    (Equiv.sumCongr (Equiv.prodPUnit _) (Equiv.punitProd _))).bijective

open Cardinal in
private theorem power (A : Type) (s : A ≃ A ⊕ A) (Z : Type) :
    Nonempty ((A → Z) ≃ (ℕ → A → Z)) := by
  have h : #A = #(ℕ × A) := by
    cases isEmpty_or_nonempty A with
    | inl h => simp
    | inr h =>
      have : Infinite A := by
        by_contra! hf
        have eq := Nat.card_congr s
        rw [Nat.card_sum] at eq
        have := Nat.card_pos (α := A)
        omega
      rw [mk_prod, mk_nat, lift_id, lift_id, aleph0_mul_eq (aleph0_le_mk A)]
  obtain ⟨e⟩ := Cardinal.eq.mp h
  exact ⟨(Equiv.arrowCongr e (Equiv.refl Z)).trans (Equiv.curry ℕ A Z)⟩

private theorem criterion (d : Derivation) :
    Subsingleton (EndUnit d) ↔ IsEmpty (d.D Unit) := by
  constructor
  · intro h
    refine ⟨fun a => ?_⟩
    obtain ⟨x,hx⟩ := (bij d).2 (.inl a)
    obtain ⟨y,hy⟩ := (bij d).2 (.inr a)
    have he : x = y := congrFun (h.elim (fun _ => x) (fun _ => y)) a
    rw [he,hy] at hx
    contradiction
  · intro h
    exact ⟨fun f g => funext fun x => h.false x |>.elim⟩

theorem OMA.solution : type_of% @OMA.S_mo_381972_c2.main := by
  refine ⟨realize, fun d => ⟨bij d, criterion d, power _ (Equiv.ofBijective _ (bij d))⟩, ?_⟩
  obtain ⟨d,e,_⟩ := realize ℕ Equiv.natSumNatEquivNat.symm
  exact ⟨d, fun h => ((criterion d).mp h).false (e.symm 0),
    power _ (Equiv.ofBijective _ (bij d)) _⟩
