-- corrects: mo-319968
import Mathlib

/-!
System T, System F and arithmetical hierarchy, https://mathoverflow.net/questions/319968
Credit: @pankajarm
The question asks where the sets of natural numbers given by closed terms `Int → Bool` of System T and of System F
lie in the arithmetical hierarchy. This is a partial answer, for System T only (types `Int`, `Bool`, arrows, products):
all these sets are decidable (the level `Δ⁰₁`), they are exactly the rows of one computable table `U : ℕ → ℕ → Bool`,
and some decidable set is not among them; so the System T sets form a proper part of `Δ⁰₁`.
Model: closed terms are written with the typed combinators `K`, `S` in place of `λ`, and "`t n` normalizes to true" is
read as "the value of `t` at `n` in the standard set-theoretic model is true".
The argument (terms are total computable, then diagonalize) is the one sketched in the answer by Lewandowski.
System F, and the comparison with bounded (`Δ⁰₀`) formulas, stay open here.
-/

namespace OMA.S_mo_319968_c2

/-- Types of System T. -/
inductive Ty where
  | nat : Ty
  | bool : Ty
  | arr : Ty → Ty → Ty
  | prod : Ty → Ty → Ty

/-- Closed terms of System T in combinator form. -/
inductive Tm : Ty → Type where
  | app {a b : Ty} : Tm (.arr a b) → Tm a → Tm b
  | K (a b : Ty) : Tm (.arr a (.arr b a))
  | S (a b c : Ty) : Tm (.arr (.arr a (.arr b c)) (.arr (.arr a b) (.arr a c)))
  | zero : Tm .nat
  | succ : Tm (.arr .nat .nat)
  | R (a : Ty) : Tm (.arr a (.arr (.arr a (.arr .nat a)) (.arr .nat a)))
  | tt : Tm .bool
  | ff : Tm .bool
  | D (a : Ty) : Tm (.arr a (.arr a (.arr .bool a)))
  | pair (a b : Ty) : Tm (.arr a (.arr b (.prod a b)))
  | fst (a b : Ty) : Tm (.arr (.prod a b) a)
  | snd (a b : Ty) : Tm (.arr (.prod a b) b)

/-- The standard model of the types. -/
abbrev Ty.sem : Ty → Type
  | .nat => ℕ
  | .bool => Bool
  | .arr a b => a.sem → b.sem
  | .prod a b => a.sem × b.sem

/-- The value of a closed term. The recursor satisfies `R u v 0 = u`, `R u v (n + 1) = v (R u v n) n`. -/
def Tm.den : {a : Ty} → Tm a → a.sem
  | _, .app f x => f.den x.den
  | _, .K _ _ => fun x _ => x
  | _, .S _ _ _ => fun x y z => x z (y z)
  | _, .zero => (0 : ℕ)
  | _, .succ => fun n : ℕ => n + 1
  | _, .R _ => fun u v n => Nat.rec u (fun k r => v r k) n
  | _, .tt => true
  | _, .ff => false
  | _, .D _ => fun u v b => bif b then u else v
  | _, .pair _ _ => fun x y => (x, y)
  | _, .fst _ _ => fun p => p.1
  | _, .snd _ _ => fun p => p.2

/-- `X` is given by a closed System T term of type `Int → Bool`. -/
def DefinableT (X : Set ℕ) : Prop :=
  ∃ t : Tm (.arr .nat .bool), X = {n | t.den n = true}

theorem main :
    (∀ X : Set ℕ, DefinableT X → ComputablePred (fun n => n ∈ X)) ∧
    (∃ U : ℕ → ℕ → Bool, Computable₂ U ∧
      ∀ X : Set ℕ, DefinableT X ↔ ∃ i, X = {n | U i n = true}) ∧
    (∃ X : Set ℕ, ComputablePred (fun n => n ∈ X) ∧ ¬ DefinableT X) := by sorry

end OMA.S_mo_319968_c2
