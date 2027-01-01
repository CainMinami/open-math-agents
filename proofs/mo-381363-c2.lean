import OMAStatements.S_mo_381363_c2

namespace OMA.S_mo_381363_c2

noncomputable def decision (X : Type) : Sum X (X → Empty) := by
  classical
  exact if h : Nonempty X then .inl (Classical.choice h)
    else .inr (fun x => False.elim (h ⟨x⟩))

noncomputable def denote {Γ : Type} {A : Γ → Type} (t : Tm Γ A) : ∀ x, A x :=
  match t with
  | .var _ => fun z => z.2
  | .sub u σ => fun x => denote u (σ x)
  | .lam u => fun x a => denote u ⟨x,a⟩
  | .app _ f a => fun x => denote f x (a x)
  | .inl u => fun x => .inl (denote u x)
  | .inr u => fun x => .inr (denote u x)
  | .split s l r => fun x =>
      Sum.elim (fun a => denote l ⟨x,a⟩) (fun b => denote r ⟨x,b⟩) (denote s x)
  | .abort u => fun x => (denote u x).elim
  | .em F => fun x => decision (F x)

noncomputable def sets : Model where
  eval := denote
  variable_eq := by intros; rfl
  substitution := by intros; rfl
  abstraction := by intros; rfl
  application := by intros; rfl
  left := by intros; rfl
  right := by intros; rfl
  cases_eq := by intros; rfl
  stable := by intros; rfl

end OMA.S_mo_381363_c2

open OMA.S_mo_381363_c2

theorem OMA.solution : type_of% @OMA.S_mo_381363_c2.main := by
  refine ⟨⟨sets, ?_⟩, ⟨fun t => (denote t ()).elim⟩, ?_, ⟨.em El⟩,
    ⟨fun t => (denote t False).down⟩, ⟨fun t => (denote t True ⟨trivial⟩).elim⟩⟩
  · intros
    funext x
    rw [Model.application, Model.abstraction, Model.substitution]
  · exact ⟨Tm.lam (A := fun _ : Unit => Prop) (B := fun z : Sigma (fun _ : Unit => Prop) => Alt El z.2)
      (.em (fun z : Sigma (fun _ : Unit => Prop) => El z.2))⟩
