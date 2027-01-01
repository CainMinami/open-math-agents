import OMAStatements.S_mo_285521_c2

open OMA.S_mo_285521_c2

private theorem transportLetters {V A : Type} (x y : V → A) (σ : Equiv.Perm V) :
    (∀ a, move σ (structureOf x a) = structureOf y a) ↔
      ∀ v, y v = x (σ.symm v) := by
  constructor
  · intro h v
    change (fun _ : Fin 1 => v) ∈ structureOf y (x (σ.symm v))
    rw [← h]
    exact ⟨fun _ => σ.symm v, rfl, funext fun _ => σ.apply_symm_apply v⟩
  · intro h a
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      change y (σ (s 0)) = a
      rw [h, σ.symm_apply_apply]
      exact hs
    · intro ht
      refine ⟨σ.symm ∘ t, ?_, funext fun i => σ.apply_symm_apply (t i)⟩
      change x (σ.symm (t 0)) = a
      rw [← h]
      exact ht

theorem OMA.solution : type_of% @OMA.S_mo_285521_c2.main := by
  intro V A _
  refine ⟨?_, transportLetters, ?_⟩
  · intro R
    constructor
    · intro h
      let x := fun v => (h v).exists.choose
      have hx (v) : (fun _ => v) ∈ R (x v) := (h v).exists.choose_spec
      refine ⟨x, ?_, ?_⟩
      · funext a
        ext t
        have ht : t = fun _ => t 0 := funext fun i => congrArg t (Subsingleton.elim i 0)
        rw [ht]
        change x (t 0) = a ↔ _
        exact ⟨fun e => e ▸ hx (t 0), fun ha => (h _).unique (hx _) ha⟩
      · intro y hy
        funext v
        apply (h v).unique _ (hx v)
        rw [← hy]
        rfl
    · rintro ⟨x, rfl, _⟩ v
      exact ⟨x v, rfl, fun _ ha => Eq.symm ha⟩
  · intro x y
    have agrees (f : Iso x y) := (transportLetters x y f.val).mp f.property
    let restrictIso := fun (f : Iso x y) (a : A) =>
      (show {v // x v = a} ≃ {v // y v = a} from
        { toFun := fun v => ⟨f.val v, by rw [agrees f, Equiv.symm_apply_apply]; exact v.property⟩
          invFun := fun v => ⟨f.val.symm v, by rw [← agrees f]; exact v.property⟩
          left_inv := fun v => Subtype.ext (f.val.symm_apply_apply v)
          right_inv := fun v => Subtype.ext (f.val.apply_symm_apply v) })
    have inj : Function.Injective restrictIso := by
      intro f g h
      apply Subtype.ext
      ext v
      exact congrArg (fun k => (k (x v) ⟨v, rfl⟩).val) h
    have surj : Function.Surjective restrictIso := by
      intro k
      let σ := (Equiv.sigmaFiberEquiv x).symm.trans
        ((Equiv.sigmaCongrRight k).trans (Equiv.sigmaFiberEquiv y))
      have hs : ∀ a, move σ (structureOf x a) = structureOf y a := by
        apply (transportLetters x y σ).mpr
        intro v
        exact (k (y v) |>.symm <| ⟨v, rfl⟩).property.symm
      refine ⟨⟨σ, hs⟩, ?_⟩
      funext a
      apply Equiv.ext
      rintro ⟨v, rfl⟩
      rfl
    exact ⟨Equiv.ofBijective restrictIso ⟨inj, surj⟩, fun _ _ _ => rfl⟩
