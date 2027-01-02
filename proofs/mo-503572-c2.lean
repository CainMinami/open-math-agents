import OMAStatements.S_mo_503572_c2

namespace OMA.S_mo_503572_c2

variable {X : ℕ → Type} (S : Species X)

def correspondence : Algebra S ≃ {F : FI X // Extends S F} where
  toFun A := ⟨{
    map := A.run
    idLaw := fun x => (A.unital (Equiv.refl _) x).trans (S.idLaw x)
    comp := A.assoc }, A.unital⟩
  invFun F := {
    run := F.val.map
    balance := fun s f x =>
      (F.val.comp (unit s) f x).trans (congrArg (F.val.map f) (F.property s x))
    natural := fun f s x =>
      (F.val.comp f (unit s) x).trans (F.property s _)
    unital := F.property
    assoc := F.val.comp }
  left_inv _ := rfl
  right_inv _ := rfl

def push {m k : ℕ} (g : P m k) : Free S m → Free S k :=
  Quot.lift (fun r : Rep X m => Quot.mk (Slide S k) ⟨r.1, r.2.1, mult r.2.2 g⟩)
    (by
      intro a b h
      cases h with
      | move s x f => exact Quot.sound (Slide.move s x (mult f g)))

def freeFI : FI (Free S) where
  map := push S
  idLaw := by
    intro n x
    induction x using Quot.inductionOn with
    | _ r => rfl
  comp := by
    intro n m k f g x
    induction x using Quot.inductionOn with
    | _ r => rfl

theorem universal : IsFree S (freeFI S) := by
  constructor
  · intro n m s x
    exact Quot.sound (Slide.move s x (Function.Embedding.refl _))
  intro Y G u hu
  let h : ∀ m, Free S m → Y m := fun m =>
    Quot.lift (fun r : Rep X m => G.map r.2.2 (u r.1 r.2.1)) (by
      intro a b rel
      cases rel with
      | move s x f =>
        exact (G.comp (unit s) f _).trans (congrArg (G.map f) (hu s x).symm))
  refine ⟨h, ⟨?_, fun n x => G.idLaw (u n x)⟩, ?_⟩
  · intro m k g z
    induction z using Quot.inductionOn with
    | _ r => exact G.comp r.2.2 g (u r.1 r.2.1)
  · rintro v ⟨hv, he⟩
    funext m z
    induction z using Quot.inductionOn with
    | _ r =>
      obtain ⟨n, x, f⟩ := r
      exact (hv f (gen S x)).trans (congrArg (G.map f) (he n x))

end OMA.S_mo_503572_c2

open OMA.S_mo_503572_c2

theorem OMA.solution : type_of% @OMA.S_mo_503572_c2.main := by
  refine ⟨?_, ?_, fun X S => ⟨⟨correspondence S, by intros; rfl⟩,
    ⟨freeFI S, universal S⟩⟩⟩
  · constructor <;> intros <;> rfl
  · intro n m
    rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin, Fintype.card_fin]
