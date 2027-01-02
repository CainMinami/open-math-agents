-- corrects: mo-77617
import Mathlib

/-!
For uncountable cardinals, does first-order reflection with one unary
predicate characterize regularity? https://mathoverflow.net/questions/77617

Use de Bruijn variables, with the newest bound variable at index zero.
Ordinal membership is strict order. Equality is definable by negating
both strict comparisons. Negation, conjunction and existential quantification
give a complete basis for first-order logic.
-/
namespace OMA.S_mo_77617_c2

inductive Formula : ℕ → Type where
  | bot {n} : Formula n
  | mem {n} : Fin n → Fin n → Formula n
  | pred {n} : Fin n → Formula n
  | neg {n} : Formula n → Formula n
  | conj {n} : Formula n → Formula n → Formula n
  | ex {n} : Formula (n + 1) → Formula n

def Holds (a : Ordinal.{0}) (R : Set Ordinal.{0}) :
    {n : ℕ} → Formula n → (Fin n → Ordinal.{0}) → Prop
  | _, .bot, _ => False
  | _, .mem i j, x => x i < x j
  | _, .pred i, x => x i ∈ R
  | _, .neg p, x => ¬ Holds a R p x
  | _, .conj p q, x => Holds a R p x ∧ Holds a R q x
  | _, .ex p, x => ∃ y < a, Holds a R p (Fin.cons y x)

def Weak (k : Cardinal.{0}) : Prop :=
  ∀ (φ : Formula 0) (R : Set Ordinal.{0}), R ⊆ Set.Iio k.ord →
    Holds k.ord R φ Fin.elim0 →
    ∃ a < k.ord, Holds a (R ∩ Set.Iio a) φ Fin.elim0

theorem main : ∀ k : Cardinal.{0}, Cardinal.aleph0 < k → (Weak k ↔ k.IsRegular) := by sorry

end OMA.S_mo_77617_c2
