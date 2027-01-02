-- corrects: mo-485048
import Mathlib

/-!
Kleene normal form, MathOverflow 485048.
A finite signature lists relation arities, with repetitions allowed.
The input uses negation normal form and de Bruijn indices. Each second-order
binder adds a fresh relation at the front of the signature.

We work uniformly for every pairing with decoding projections on the
nonempty ordinal, hence in particular the restriction of standard pairing
on a pairing-closed ordinal. Two pairing tags may be chosen arbitrarily
(distinct unless the ordinal is a singleton). The universally quantified
total function is available only through its graph in the output.
-/
namespace OMA.S_mo_485048_c2

abbrev D (α : Ordinal.{0}) := {x : Ordinal.{0} // x < α}

structure Coding (α : Ordinal.{0}) where
  pair : D α → D α → D α
  fst : D α → D α
  snd : D α → D α
  left : ∀ x y, fst (pair x y) = x
  right : ∀ x y, snd (pair x y) = y
  z : D α
  o : D α
  small : z = o → Subsingleton (D α)

inductive Sym : List ℕ → ℕ → Type where
  | here : {r : ℕ} → {L : List ℕ} → Sym (r :: L) r
  | there : {L : List ℕ} → {r s : ℕ} → Sym L r → Sym (s :: L) r

variable {L : List ℕ} {r n : ℕ} {α : Ordinal.{0}}

abbrev Model (L : List ℕ) (α : Ordinal.{0}) :=
  ∀ {r : ℕ}, Sym L r → (Fin r → D α) → Prop

def extend (M : Model L α) (R : (Fin r → D α) → Prop) : Model (r :: L) α
  | _, .here => R
  | _, .there i => M i

inductive Atom (L : List ℕ) (n : ℕ) where
  | eq : Fin n → Fin n → Atom L n
  | mem : Fin n → Fin n → Atom L n
  | rel : {r : ℕ} → Sym L r → (Fin r → Fin n) → Atom L n

def Atom.eval (M : Model L α) (e : Fin n → D α) : Atom L n → Prop
  | .eq i j => e i = e j
  | .mem i j => (e i).val < (e j).val
  | .rel i v => M i (e ∘ v)

inductive FO (L : List ℕ) : ℕ → Type where
  | lit : {n : ℕ} → Bool → Atom L n → FO L n
  | conj : {n : ℕ} → FO L n → FO L n → FO L n
  | disj : {n : ℕ} → FO L n → FO L n → FO L n
  | ex : {n : ℕ} → FO L (n+1) → FO L n
  | all : {n : ℕ} → FO L (n+1) → FO L n

def FO.eval (M : Model L α) : {n : ℕ} → FO L n → (Fin n → D α) → Prop
  | _, .lit b a, e => if b then a.eval M e else ¬ a.eval M e
  | _, .conj p q, e => p.eval M e ∧ q.eval M e
  | _, .disj p q, e => p.eval M e ∨ q.eval M e
  | _, .ex p, e => ∃ x, p.eval M (Fin.cons x e)
  | _, .all p, e => ∀ x, p.eval M (Fin.cons x e)

inductive Sentence : List ℕ → Type where
  | matrix : {L : List ℕ} → FO L 0 → Sentence L
  | universal : {L : List ℕ} → {r : ℕ} → Sentence (r :: L) → Sentence L

def Sentence.eval : {L : List ℕ} → Sentence L → Model L α → Prop
  | _, .matrix p, M => p.eval M Fin.elim0
  | _, .universal p, M => ∀ R, p.eval (extend M R)

inductive Term where
  | ctx | wit | zero | one
  | pair : Term → Term → Term
  | fst : Term → Term
  | snd : Term → Term

def Term.eval (c : Coding α) (e w : D α) : Term → D α
  | .ctx => e
  | .wit => w
  | .zero => c.z
  | .one => c.o
  | .pair a b => c.pair (a.eval c e w) (b.eval c e w)
  | .fst a => c.fst (a.eval c e w)
  | .snd a => c.snd (a.eval c e w)

inductive QF (L : List ℕ) where
  | eq : Term → Term → QF L
  | mem : Term → Term → QF L
  | rel : {r : ℕ} → Sym L r → (Fin r → Term) → QF L
  | graph : Term → Term → QF L
  | neg : QF L → QF L
  | conj : QF L → QF L → QF L
  | disj : QF L → QF L → QF L

def QF.eval (c : Coding α) (M : Model L α) (f : D α → D α) (e w : D α) :
    QF L → Prop
  | .eq a b => a.eval c e w = b.eval c e w
  | .mem a b => (a.eval c e w).val < (b.eval c e w).val
  | .rel i v => M i (Term.eval c e w ∘ v)
  | .graph a b => f (a.eval c e w) = b.eval c e w
  | .neg p => ¬ p.eval c M f e w
  | .conj p q => p.eval c M f e w ∧ q.eval c M f e w
  | .disj p q => p.eval c M f e w ∨ q.eval c M f e w

/-- The auxiliary environment register is fixed to the zero tag, leaving
only ξ free. A single finite expression works across all structures. -/
theorem main : ∀ (L : List ℕ) (φ : Sentence L), ∃ Q : QF L,
    ∀ (α : Ordinal.{0}) (c : Coding α) (M : Model L α),
      φ.eval M ↔ ∀ f : D α → D α, ∃ ξ : D α, Q.eval c M f c.z ξ := by sorry

end OMA.S_mo_485048_c2
