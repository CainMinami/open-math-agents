-- corrects: mo-86316
import Mathlib

namespace OMA.S_mo_86316_c2

/-!
https://mathoverflow.net/questions/86316

A syntax-directed answer for finite imperative programs. Variables are numbered
locations. An interpretation gives each binary operation symbol its meaning.
A test compares two values for equality. Only pure expressions enter substitution.
The transformer acts on syntax even before an interpretation or state is chosen.
-/

abbrev State (V : Type) := ℕ → V

inductive Expr (V Op : Type) where
  | var (x : ℕ)
  | lit (v : V)
  | app (op : Op) (a b : Expr V Op)
  | cond (a b yes no : Expr V Op)

inductive Cmd (V Op : Type) where
  | assign (x : ℕ) (rhs : Expr V Op)
  | seq (first second : Cmd V Op)
  | branch (a b : Expr V Op) (yes no : Cmd V Op)

variable {V Op : Type}

def substVar (x : ℕ) (r : Expr V Op) : Expr V Op → Expr V Op
  | .var y => if y = x then r else .var y
  | .lit v => .lit v
  | .app o a b => .app o (substVar x r a) (substVar x r b)
  | .cond a b p q =>
    .cond (substVar x r a) (substVar x r b) (substVar x r p) (substVar x r q)

def pull : Cmd V Op → Expr V Op → Expr V Op
  | .assign x r, e => substVar x r e
  | .seq c d, e => pull c (pull d e)
  | .branch a b c d, e => .cond a b (pull c e) (pull d e)

variable [DecidableEq V] (I : Op → V → V → V)

def eval (s : State V) : Expr V Op → V
  | .var x => s x
  | .lit v => v
  | .app o a b => I o (eval s a) (eval s b)
  | .cond a b p q => if eval s a = eval s b then eval s p else eval s q

def run : Cmd V Op → State V → State V
  | .assign x r, s => Function.update s x (eval I s r)
  | .seq c d, s => run d (run c s)
  | .branch a b c d, s => if eval I s a = eval I s b then run c s else run d s

/-- The syntactic transformation characterizes the transition and reduces
each cross-state comparison to a comparison in the given initial state. -/
theorem main : ∀ {V Op : Type} [DecidableEq V] (J : Op → V → V → V)
    (c : Cmd V Op) (s t : State V),
    (run J c s = t ↔ ∀ e, eval J s (pull c e) = eval J t e) ∧
    (∀ e e', eval J s e = eval J (run J c s) e' ↔
      eval J s e = eval J s (pull c e')) := by sorry

end OMA.S_mo_86316_c2
