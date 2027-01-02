-- corrects: mo-220776
import Mathlib

/-!
Equivalence between Diffie Hellman and Discrete Log, https://mathoverflow.net/questions/220776
Credit: @pankajarm

The easy direction of the equivalence, in a model where the labels of the group elements are opaque, so that the
discrete logarithm is not free: for a cyclic group of order `n`, presented as `ZMod n` through an arbitrary bijection
onto a label type, one discrete-log query plus at most `2 log₂ n + 2` calls to the group law compute the
Diffie-Hellman value of any two labels, by double-and-add; the group law is used only as an oracle, through a
straight-line program on registers holding the labels of `x` and of the identity, whose cost is its number of steps.
The program is chosen from the discrete log of `y` alone and works for every `x`; the statement does not say that
this choice is uniform in `n` or in the labelling, and it does not bound other computation. This is joro's answer: if the discrete log is easy, so is
computational Diffie-Hellman. The parent statement labelled each element by its own exponent, which makes both
problems trivial. Background result: the converse direction, the real content of the question, is not covered.
-/

namespace OMA.S_mo_220776_c2

/-- One step of a straight-line program: register `d` gets the group law applied to registers `a`, `b`. -/
def step {L : Type} (O : L → L → L) (r : ℕ → L) (ins : ℕ × ℕ × ℕ) : ℕ → L :=
  fun j => if j = ins.1 then O (r ins.2.1) (r ins.2.2) else r j

/-- A straight-line program run on the registers `r`; its cost is its length, one group-law call a step. -/
def exec {L : Type} (O : L → L → L) (p : List (ℕ × ℕ × ℕ)) (r : ℕ → L) : ℕ → L :=
  p.foldl (step O) r

theorem main : ∀ (n : ℕ), 2 ≤ n → ∀ (L : Type) (enc : ZMod n ≃ L) (D : L → ℕ),
    (∀ t : L, ((D t : ZMod n) = enc.symm t) ∧ D t < n) →
    ∃ f : ℕ → List (ℕ × ℕ × ℕ),
      (∀ m : ℕ, m < n → (f m).length ≤ 2 * Nat.log 2 n + 2) ∧
      ∀ x y : ZMod n, exec (fun a b => enc (enc.symm a + enc.symm b)) (f (D (enc y)))
        (fun i => if i = 3 then enc x else enc 0) 2 = enc (x * y) := by sorry

end OMA.S_mo_220776_c2
