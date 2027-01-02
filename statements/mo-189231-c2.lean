-- corrects: mo-189231
import Mathlib

/-!
MathOverflow 189231, TCAs with oracles.
Use closed SK terms with numeral literals and a primitive query instruction.
The external function X is a parameter of reduction, never an argument term.
Pure terms generate the common oracle-free subalgebra. We require conservative
extension on that fragment and a strict gain in representability, even compared
with all programs relative to any one fixed oracle.
-/

namespace OMA.S_mo_189231_c2

inductive Term where
  | k | s | ask
  | num (n : ℕ)
  | ap (a b : Term)
  deriving Countable

open Term

inductive PureTerm : Term → Prop where
  | k : PureTerm k
  | s : PureTerm s
  | num (n : ℕ) : PureTerm (num n)
  | ap {a b} : PureTerm a → PureTerm b → PureTerm (ap a b)

/-- Parallel contraction, allowing independent contractions in the arguments. -/
inductive Step (X : ℕ → ℕ) : Term → Term → Prop where
  | k : Step X k k
  | s : Step X s s
  | ask : Step X ask ask
  | num (n : ℕ) : Step X (num n) (num n)
  | ap {a b c d} : Step X a c → Step X b d → Step X (ap a b) (ap c d)
  | K {a b c} : Step X a c → Step X (ap (ap k a) b) c
  | S {a b c d e f} : Step X a d → Step X b e → Step X c f →
      Step X (ap (ap (ap s a) b) c) (ap (ap d f) (ap e f))
  | query (n : ℕ) : Step X (ap ask (num n)) (num (X n))

/-- Equality in the algebra must coincide with existence of a common reduct. -/
structure Model (X : ℕ → ℕ) where
  A : Type
  countable : Countable A
  app : A → A → A
  val : Term → A
  onto : Function.Surjective val
  exactEq : ∀ a b, val a = val b ↔ Relation.Join (Relation.ReflTransGen (Step X)) a b
  applyTerm : ∀ a b, val (ap a b) = app (val a) (val b)
  lawK : ∀ a b, app (app (val k) a) b = a
  lawS : ∀ a b c, app (app (app (val s) a) b) c = app (app a c) (app b c)
  distinct : Function.Injective (fun n => val (num n))
  read : ∀ n, app (val ask) (val (num n)) = val (num (X n))

def Represents {X : ℕ → ℕ} (M : Model X) (a : M.A) (f : ℕ → ℕ) : Prop :=
  ∀ n, M.app a (M.val (num n)) = M.val (num (f n))

theorem main : ∃ M : ∀ X : ℕ → ℕ, Model X,
    (∀ X Y a b, PureTerm a → PureTerm b →
      ((M X).val a = (M X).val b ↔ (M Y).val a = (M Y).val b)) ∧
    (∀ X, ∃ Y, (¬ ∃ a, Represents (M X) a Y) ∧
      Represents (M Y) ((M Y).val ask) Y ∧
      ¬ ∃ t, PureTerm t ∧ Represents (M Y) ((M Y).val t) Y) := by sorry

end OMA.S_mo_189231_c2
