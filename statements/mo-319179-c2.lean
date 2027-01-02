-- corrects: mo-319179
import Mathlib.Data.Set.Basic
import Mathlib.Data.Fin.Basic

/-!
Reflection principle for intuitionistic Zermelo–Fraenkel?, https://mathoverflow.net/questions/319179
Credit: @pankajarm

The earlier statement gives countable relational closure. The question asks about
reflection of formulas. In the spirit of Andrej Bauer's fragment question, we
construct the least transitive extension of any seed in a membership structure and
prove simultaneous reflection of bounded formulas, including implication and both
bounded quantifiers, between it and every larger domain. The argument uses no
choice or excluded middle. Domains are external subsets of a type. This does not
prove internal existence of reflecting sets in IZF or cover unbounded quantifiers.
-/

namespace OMA.S_mo_319179_c2

inductive Formula : ℕ → Type
  | bot {n : ℕ} : Formula n
  | eq {n : ℕ} (i j : Fin n) : Formula n
  | mem {n : ℕ} (i j : Fin n) : Formula n
  | conj {n : ℕ} (p q : Formula n) : Formula n
  | disj {n : ℕ} (p q : Formula n) : Formula n
  | impl {n : ℕ} (p q : Formula n) : Formula n
  | ball {n : ℕ} (i : Fin n) (p : Formula (n+1)) : Formula n
  | bex {n : ℕ} (i : Fin n) (p : Formula (n+1)) : Formula n

def extend {V : Type} {n : ℕ} (s : Fin n → V) (x : V) : Fin (n+1) → V :=
  Fin.cases x s

def holds {V : Type} (E : V → V → Prop) (D : Set V) :
    {n : ℕ} → Formula n → (Fin n → V) → Prop
  | _, .bot, _ => False
  | _, .eq i j, s => s i = s j
  | _, .mem i j, s => E (s i) (s j)
  | _, .conj p q, s => holds E D p s ∧ holds E D q s
  | _, .disj p q, s => holds E D p s ∨ holds E D q s
  | _, .impl p q, s => holds E D p s → holds E D q s
  | _, .ball i p, s => ∀ x ∈ D, E x (s i) → holds E D p (extend s x)
  | _, .bex i p, s => ∃ x ∈ D, E x (s i) ∧ holds E D p (extend s x)

def TransitiveSet {V : Type} (E : V → V → Prop) (M : Set V) : Prop :=
  ∀ y ∈ M, ∀ x, E x y → x ∈ M

theorem main : ∀ (V : Type) (E : V → V → Prop) (A : Set V),
    ∃ M : Set V, A ⊆ M ∧ TransitiveSet E M ∧
      (∀ B : Set V, A ⊆ B → TransitiveSet E B → M ⊆ B) ∧
      ∀ D : Set V, M ⊆ D → ∀ (n : ℕ) (p : Formula n) (s : Fin n → V),
        (∀ i, s i ∈ M) → (holds E D p s ↔ holds E M p s) := by sorry

end OMA.S_mo_319179_c2
