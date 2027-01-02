-- corrects: arxiv-2112.00357
import Mathlib

/-!
Negation-Free Definitions of Paraconsistency, https://arxiv.org/abs/2112.00357 (Sankha S. Basu, Sayantan Roy)
Credit: @pankajarm

Question: "is it possible to describe a notion of paraconsistency that is independent of connectives?" The paper
proposes NF-paraconsistency: some `a` forms an explosive pair `{a, b}` with no `b`. It mentions only the formulas and `⊢`.

Partial answer (the question is open-ended; this supports the paper's proposal and is not a final verdict on it).
`main` proves four facts.
(1) For every relation `⊢` on every set of formulas, NF-paraconsistency holds iff the relation is paraconsistent with
respect to every unary operation on formulas, used as a negation. So this connective-free notion says exactly that no
operation whatever, definable or not, behaves as an explosive negation. (This is close to Remark 2.19 of the paper.)
(2) Priest's logic of paradox LP (variables, negation, conjunction, disjunction) is NF-paraconsistent; in fact no finite
set of LP formulas is explosive.
(3) LP with an added falsum constant is paraconsistent for its own negation but not NF-paraconsistent. That the
converse of "NF implies paraconsistent" fails is already in the paper, with other examples (PWK, minimal logic).
(4) Classical propositional logic, with or without falsum, is not NF-paraconsistent.
The paper's second notion (NFF, with a fusion connective) is not treated.

Modelling: truth values are 0 (false), 1 (both), 2 (true) in `Fin 3`; `Fm C` has one always-false constant for every
element of `C` (`C = Empty`: none, `C = Unit`: falsum). LP-consequence preserves "not 0" over all valuations, classical
consequence preserves 2 over valuations of the variables in {0, 2}.
The parent stated Theorem 3.4 of the paper, a comparison of the two notions which does not address the question.
-/

namespace OMA.S_arxiv_2112_00357_c2

/-- NF-paraconsistency (Definition 2.1 of the paper): for some `a`, no set `{a, b}` derives every formula. -/
def NF {L : Type} (derives : Set L → L → Prop) : Prop :=
  ∃ a, ∀ b, ¬ ∀ c, derives {a, b} c

/-- Paraconsistency with respect to a given unary operation: some `{a, neg a}` does not derive every formula. -/
def ParaconsistentFor {L : Type} (derives : Set L → L → Prop) (neg : L → L) : Prop :=
  ∃ a, ¬ ∀ c, derives {a, neg a} c

/-- Propositional formulas with a falsum constant for every element of `C`. -/
inductive Fm (C : Type) : Type
  | var : ℕ → Fm C
  | falsum : C → Fm C
  | neg : Fm C → Fm C
  | conj : Fm C → Fm C → Fm C
  | disj : Fm C → Fm C → Fm C

/-- Strong Kleene truth tables on `0 < 1 < 2`. -/
def val {C : Type} (v : ℕ → Fin 3) : Fm C → Fin 3
  | .var n => v n
  | .falsum _ => 0
  | .neg a => 2 - val v a
  | .conj a b => min (val v a) (val v b)
  | .disj a b => max (val v a) (val v b)

/-- Consequence of the logic of paradox LP: both 1 and 2 are designated. -/
def LP (C : Type) (Γ : Set (Fm C)) (c : Fm C) : Prop :=
  ∀ v : ℕ → Fin 3, (∀ a ∈ Γ, val v a ≠ 0) → val v c ≠ 0

/-- Classical consequence: two-valued valuations of the variables, 2 is designated. -/
def CPC (C : Type) (Γ : Set (Fm C)) (c : Fm C) : Prop :=
  ∀ v : ℕ → Fin 3, (∀ n, v n = 0 ∨ v n = 2) → (∀ a ∈ Γ, val v a = 2) → val v c = 2

theorem main :
    (∀ (L : Type) (derives : Set L → L → Prop),
      NF derives ↔ ∀ neg : L → L, ParaconsistentFor derives neg) ∧
    (NF (LP Empty) ∧ ∀ Γ : Set (Fm Empty), Γ.Finite → ¬ ∀ c, LP Empty Γ c) ∧
    (ParaconsistentFor (LP Unit) Fm.neg ∧ ¬ NF (LP Unit)) ∧
    (∀ C : Type, ¬ NF (CPC C)) := by sorry

end OMA.S_arxiv_2112_00357_c2
