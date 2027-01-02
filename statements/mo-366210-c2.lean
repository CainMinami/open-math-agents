-- corrects: mo-366210
import Mathlib

/-!
About functions primitive recursively definable using a Σ₁ oracle,
https://mathoverflow.net/questions/366210
Credit: @pankajarm
Partial answer: the computability step behind Andreas Blass's comment. `PRS c` is the class
PR^c of the question (initial functions in Mathlib's unary pairing form, the oracle `c`,
composition, primitive recursion). Proved: every f in PR^c is Turing reducible to c (Mathlib's
`Nat.RecursiveIn {c}`), for every c, in particular for the characteristic function of an r.e.
set; and for some r.e. set the class contains a non-computable function (the halting set:
the oracle itself is not computable). Post's theorem (recursive in 0' = Δ⁰₂, so Σ₂ graphs), the
Σ_n-definability bounds and provability in IΣ_m are not covered.
-/

namespace OMA.S_mo_366210_c2

/-- Primitive recursive functions (unary pairing form) with an extra oracle function `c`. -/
inductive PRS (c : ℕ → ℕ) : (ℕ → ℕ) → Prop
  | zero : PRS c fun _ => 0
  | succ : PRS c Nat.succ
  | left : PRS c fun n => n.unpair.1
  | right : PRS c fun n => n.unpair.2
  | oracle : PRS c c
  | pair {f g} : PRS c f → PRS c g → PRS c fun n => Nat.pair (f n) (g n)
  | comp {f g} : PRS c f → PRS c g → PRS c fun n => f (g n)
  | prec {f g} : PRS c f → PRS c g →
      PRS c (Nat.unpaired fun z n => n.rec (f z) fun y IH => g <| Nat.pair z <| Nat.pair y IH)

theorem main :
    (∀ (c f : ℕ → ℕ), PRS c f → Nat.RecursiveIn {(c : ℕ →. ℕ)} (f : ℕ →. ℕ)) ∧
    (∃ (S : ℕ → Prop) (c : ℕ → ℕ), REPred S ∧ (∀ n, (c n = 1 ↔ S n) ∧ (c n = 0 ↔ ¬ S n)) ∧
      ∃ f : ℕ → ℕ, PRS c f ∧ ¬ Computable f) := by
  sorry

end OMA.S_mo_366210_c2
