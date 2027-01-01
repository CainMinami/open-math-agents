-- corrects: mo-419105
import Mathlib

/-!
MathOverflow 419105. We use the equality-free fluted fragment over one binary
relation, as in Yiwen Ding, Preservation and definability for the fluted
fragment (arXiv:2607.12970, §§2,4). At level n the only possible atom reads
the last two variables in order. Both quantifiers append one variable.
We use negation normal form, so arbitrary negation is expressed by duality
and existential formulas are precisely those without universal quantifiers.
-/
namespace OMA.S_mo_419105_c2

inductive FL : ℕ → Type where
  | top {n} : FL n
  | bot {n} : FL n
  | pos {n} : FL (n + 2)
  | neg {n} : FL (n + 2)
  | conj {n} : FL n → FL n → FL n
  | disj {n} : FL n → FL n → FL n
  | ex {n} : FL (n + 1) → FL n
  | all {n} : FL (n + 1) → FL n

def FL.existential : {n : ℕ} → FL n → Prop
  | _, .all _ => False
  | _, .ex f => f.existential
  | _, .conj f g | _, .disj f g => f.existential ∧ g.existential
  | _, .top | _, .bot | _, .pos | _, .neg => True

/-- Index zero is the most recently bound variable. -/
def eval {A : Type} (R : A → A → Prop) :
    {n : ℕ} → FL n → (Fin n → A) → Prop
  | _, .top, _ => True
  | _, .bot, _ => False
  | _, .pos, s => R (s 1) (s 0)
  | _, .neg, s => ¬ R (s 1) (s 0)
  | _, .conj f g, s => eval R f s ∧ eval R g s
  | _, .disj f g, s => eval R f s ∨ eval R g s
  | _, .ex f, s => ∃ x : A, eval R f (Fin.cons x s)
  | _, .all f, s => ∀ x : A, eval R f (Fin.cons x s)

def holds {A : Type} (R : A → A → Prop) (φ : FL 0) : Prop :=
  eval R φ Fin.elim0

theorem main : ∃ φ : FL 0,
    (∀ (A B : Type) [Nonempty A] [Nonempty B] (R : A → A → Prop) (S : B → B → Prop)
      (i : A ↪ B), (∀ x y, R x y ↔ S (i x) (i y)) → holds R φ → holds S φ) ∧
    ¬ ∃ ψ : FL 0, ψ.existential ∧
      ∀ (A : Type) [Nonempty A] (R : A → A → Prop), holds R φ ↔ holds R ψ := by
  sorry

end OMA.S_mo_419105_c2
