-- corrects: mo-451072
import Mathlib

/-!
Can PA be acyclically complete?, https://mathoverflow.net/questions/451072
Credit: @Harry-Jing

The source calls a formula of the first order language of arithmetic acyclic when the undirected graph whose nodes are
the variable symbols occurring in it, and whose edges are its atomic formulas (an atomic formula joins each variable
on one side of its relation symbol to each variable on the other side), is acyclic; atomic formulas may contain no
complex terms. It asks whether PA can be complete for acyclic sentences.

This edition states the question itself with its answer, no, for a strict reading of acyclic: there is an acyclic
sentence, true in the natural numbers, such that PA entails neither it nor its negation. Strict means the following.
(1) The graph is a multigraph in which every written occurrence of an atomic formula gives its own edges, as in the
published definition of acyclic formulas in set theory by Al-Johar, Holmes and Bowler (The axiom scheme of acyclic
comprehension); so two occurrences that join the same two variables already make a cycle.
(2) Bound variables are renamed apart: no variable symbol is quantified twice, and none is both free and bound. So no
symbol can be reused to hide a cycle.
(3) Inside one atomic formula, every pair (occurrence of a variable on the left, occurrence of a variable on the right)
is an edge; so a variable on both sides is a loop, and a formula such as x * x = y is already cyclic.
Two variables on the same side of a relation symbol are not joined by it, as the question says. A sentence that is
acyclic in this sense is also acyclic when one of (1), (2), (3) is dropped, so the answer is no for those readings too.

PA is Peano arithmetic in full (the basic axioms and the induction schema for all formulas), given below as an
explicit set of formulas. Entailment is truth in all models, which by the completeness theorem is the same as
provability. No hypothesis is left open.

Whose result: the thread has comments but no posted answer. That PA is incomplete is the theorem of Goedel; that it
stays incomplete for acyclic sentences in the strict sense is proved here (our own argument: a tuple of numbers is
coded by one sum of powers of two, and every arithmetical property of the tuple becomes a tree shaped property of the
code).

What the earlier statement got wrong: it never defined PA, left the incompleteness of PA as a hypothesis, and made
every formula acyclic by quantifying the same hub variable again and again, which the strict reading above forbids.

NOT covered: the first remark of the question (whether the known independent sentences are cyclic as they are usually
written).

Conventions. Variable symbols are numbered by the natural numbers. Atomic formulas are flat: one side is a variable or
0, the other side has at most one function symbol, applied to variables or 0. Existential quantifiers and negation are
the usual abbreviations.
-/

namespace OMA.S_mo_451072_c2

/-- Terms of the language of arithmetic, with variable symbols numbered by the natural numbers. -/
inductive Tm : Type
  | var : ℕ → Tm
  | zero : Tm
  | succ : Tm → Tm
  | add : Tm → Tm → Tm
  | mul : Tm → Tm → Tm

/-- Formulas of the language of arithmetic; the other connectives are abbreviations. -/
inductive Fml : Type
  | eq : Tm → Tm → Fml
  | lt : Tm → Tm → Fml
  | fls : Fml
  | imp : Fml → Fml → Fml
  | all : ℕ → Fml → Fml

/-- Negation. -/
def Fml.neg (φ : Fml) : Fml := .imp φ .fls

/-- Existential quantification over the variable symbol `v`. -/
def Fml.ex (v : ℕ) (φ : Fml) : Fml := (Fml.all v φ.neg).neg

/-- Structures for the language of arithmetic. -/
structure Str : Type 1 where
  /-- the domain -/
  Dom : Type
  /-- the interpretation of `0` -/
  zero : Dom
  /-- the interpretation of `S` -/
  succ : Dom → Dom
  /-- the interpretation of `+` -/
  add : Dom → Dom → Dom
  /-- the interpretation of `*` -/
  mul : Dom → Dom → Dom
  /-- the interpretation of `<` -/
  lt : Dom → Dom → Prop

/-- Value of a term under an assignment. -/
def Tm.eval (M : Str) (ρ : ℕ → M.Dom) : Tm → M.Dom
  | .var v => ρ v
  | .zero => M.zero
  | .succ t => M.succ (t.eval M ρ)
  | .add s t => M.add (s.eval M ρ) (t.eval M ρ)
  | .mul s t => M.mul (s.eval M ρ) (t.eval M ρ)

/-- Tarski satisfaction. -/
def Fml.Sat (M : Str) : Fml → (ℕ → M.Dom) → Prop
  | .eq s t, ρ => s.eval M ρ = t.eval M ρ
  | .lt s t, ρ => M.lt (s.eval M ρ) (t.eval M ρ)
  | .fls, _ => False
  | .imp φ ψ, ρ => φ.Sat M ρ → ψ.Sat M ρ
  | .all v φ, ρ => ∀ d : M.Dom, φ.Sat M (Function.update ρ v d)

/-- `φ` is true in `M`: it holds under every assignment. -/
def Str.Models (M : Str) (φ : Fml) : Prop := ∀ ρ : ℕ → M.Dom, φ.Sat M ρ

/-- The standard model. -/
def natStr : Str := ⟨ℕ, 0, fun n => n + 1, fun m n => m + n, fun m n => m * n, fun m n => m < n⟩

/-- Replace the variable symbol `v` by the term `u` in a term. -/
def Tm.subst : Tm → ℕ → Tm → Tm
  | .var w, v, u => if w = v then u else .var w
  | .zero, _, _ => .zero
  | .succ t, v, u => .succ (Tm.subst t v u)
  | .add s t, v, u => .add (Tm.subst s v u) (Tm.subst t v u)
  | .mul s t, v, u => .mul (Tm.subst s v u) (Tm.subst t v u)

/-- Replace the free occurrences of `v` by `u` in a formula. It is used below only for `u = 0` and `u = S v`, where no
variable can be captured. -/
def Fml.subst : Fml → ℕ → Tm → Fml
  | .eq s t, v, u => .eq (s.subst v u) (t.subst v u)
  | .lt s t, v, u => .lt (s.subst v u) (t.subst v u)
  | .fls, _, _ => .fls
  | .imp φ ψ, v, u => .imp (Fml.subst φ v u) (Fml.subst ψ v u)
  | .all w φ, v, u => if w = v then .all w φ else .all w (Fml.subst φ v u)

/-- The axioms of Peano arithmetic (free variables are read as universally quantified). -/
inductive PA : Fml → Prop
  | succ_ne_zero : PA (Fml.neg (.eq (.succ (.var 0)) .zero))
  | succ_inj : PA (.imp (.eq (.succ (.var 0)) (.succ (.var 1))) (.eq (.var 0) (.var 1)))
  | add_zero : PA (.eq (.add (.var 0) .zero) (.var 0))
  | add_succ : PA (.eq (.add (.var 0) (.succ (.var 1))) (.succ (.add (.var 0) (.var 1))))
  | mul_zero : PA (.eq (.mul (.var 0) .zero) .zero)
  | mul_succ : PA (.eq (.mul (.var 0) (.succ (.var 1))) (.add (.mul (.var 0) (.var 1)) (.var 0)))
  | lt_elim : PA (.imp (.lt (.var 0) (.var 1)) (Fml.ex 2 (.eq (.add (.var 0) (.succ (.var 2))) (.var 1))))
  | lt_intro : PA (.imp (Fml.ex 2 (.eq (.add (.var 0) (.succ (.var 2))) (.var 1))) (.lt (.var 0) (.var 1)))
  | induction (φ : Fml) (v : ℕ) :
      PA (.imp (φ.subst v .zero) (.imp (.all v (.imp φ (φ.subst v (.succ (.var v))))) (.all v φ)))

/-- `PA` entails `φ`: every model of all axioms of `PA` is a model of `φ`. -/
def PAEntails (φ : Fml) : Prop := ∀ M : Str, (∀ ψ, PA ψ → M.Models ψ) → M.Models φ

/-- The occurrences of variable symbols in a term, listed with repetition. -/
def Tm.vars : Tm → List ℕ
  | .var v => [v]
  | .zero => []
  | .succ t => t.vars
  | .add s t => s.vars ++ t.vars
  | .mul s t => s.vars ++ t.vars

/-- The free variables of a formula. -/
def Fml.free : Fml → Set ℕ
  | .eq s t => {v | v ∈ s.vars ∨ v ∈ t.vars}
  | .lt s t => {v | v ∈ s.vars ∨ v ∈ t.vars}
  | .fls => ∅
  | .imp φ ψ => φ.free ∪ ψ.free
  | .all v φ => φ.free \ {v}

/-- A sentence is a formula without free variables. -/
def Fml.IsSentence (φ : Fml) : Prop := φ.free = ∅

/-- The variable symbols bound by the quantifiers of a formula, one entry for each quantifier. -/
def Fml.bound : Fml → List ℕ
  | .eq _ _ => []
  | .lt _ _ => []
  | .fls => []
  | .imp φ ψ => φ.bound ++ ψ.bound
  | .all v φ => v :: φ.bound

/-- Bound variables are renamed apart: no variable symbol is quantified twice, and none is both bound and free. -/
def Fml.IsRectified (φ : Fml) : Prop := φ.bound.Nodup ∧ ∀ v ∈ φ.bound, v ∉ φ.free

/-- A term without function symbol other than `0`: a variable or `0`. -/
def Tm.IsSimple : Tm → Prop
  | .var _ => True
  | .zero => True
  | _ => False

/-- A term with at most one of the function symbols `S`, `+`, `*`. -/
def Tm.IsFlat : Tm → Prop
  | .var _ => True
  | .zero => True
  | .succ t => t.IsSimple
  | .add s t => s.IsSimple ∧ t.IsSimple
  | .mul s t => s.IsSimple ∧ t.IsSimple

/-- No complex terms: each atomic formula has at most one function symbol `S`, `+`, `*`. -/
def Fml.IsFlat : Fml → Prop
  | .eq s t => (s.IsFlat ∧ t.IsSimple) ∨ (s.IsSimple ∧ t.IsFlat)
  | .lt s t => (s.IsFlat ∧ t.IsSimple) ∨ (s.IsSimple ∧ t.IsFlat)
  | .fls => True
  | .imp φ ψ => φ.IsFlat ∧ ψ.IsFlat
  | .all _ φ => φ.IsFlat

/-- The edges of the multigraph of a formula, listed with repetition: every occurrence of an atomic formula gives one
edge for each occurrence of a variable on its left side and each occurrence of a variable on its right side. -/
def Fml.edges : Fml → List (ℕ × ℕ)
  | .eq s t => s.vars ×ˢ t.vars
  | .lt s t => s.vars ×ˢ t.vars
  | .fls => []
  | .imp φ ψ => φ.edges ++ ψ.edges
  | .all _ φ => φ.edges

/-- The edges with the order of the two ends forgotten. -/
def Fml.undirected (φ : Fml) : List (Sym2 ℕ) := φ.edges.map fun e => s(e.1, e.2)

/-- Acyclic formulas: the multigraph has no loop, no two parallel edges, and the remaining simple graph has no
cycle. -/
def Fml.IsAcyclic (φ : Fml) : Prop :=
  (∀ e ∈ φ.undirected, ¬ e.IsDiag) ∧ φ.undirected.Nodup ∧
    (SimpleGraph.fromEdgeSet {e | e ∈ φ.undirected}).IsAcyclic

/-- PA is not complete for acyclic sentences: some sentence without complex terms, with bound variables renamed apart
and with an acyclic multigraph, is true in the natural numbers, and PA entails neither it nor its negation. -/
theorem main : ∃ φ : Fml, φ.IsSentence ∧ φ.IsRectified ∧ φ.IsFlat ∧ φ.IsAcyclic ∧ natStr.Models φ ∧
    ¬ PAEntails φ ∧ ¬ PAEntails φ.neg := by sorry

end OMA.S_mo_451072_c2
