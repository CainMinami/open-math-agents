-- corrects: mo-325219
import Mathlib

/-!
# Padding and succinct inputs (MathOverflow 325219)

An unconditional example in nonuniform deterministic complexity. A width-four
oblivious branching program has two state bits. Each layer reads one fixed input
coordinate and applies an arbitrary transition on the four states. Length is
sequential time. Programs may differ at each input length.

The same decision problem is encoded either verbatim or with an exponential
block of zero bits (padding). Complexity is measured against the length of the
given encoding, on valid encodings. The change from exponential to polynomial
time does not assert that appending zeros saves steps on an individual instance.
The lower bound ranges over all programs, including those chosen for this problem.
-/
namespace OMA.S_mo_325219_c2

abbrev Word (n : ℕ) := Fin n → Bool
abbrev State := Bool × Bool
abbrev Layer (I : Type) := I × (Bool → State → State)
abbrev Program (I : Type) := List (Layer I)

def run {I : Type} (p : Program I) (x : I → Bool) (s : State) : State :=
  p.foldl (fun a l => l.2 (x l.1) a) s

def solves {n : ℕ} {I : Type} (e : Word n → I → Bool)
    (f : Word n → Bool) (p : Program I) : Prop :=
  ∀ x, (run p (e x) (false, false)).1 = f x

abbrev Padded (n : ℕ) := Fin n ⊕ Fin (2^n)

def pad {n : ℕ} (x : Word n) : Padded n → Bool :=
  Sum.elim x (fun _ => false)

theorem main : ∃ L : (n : ℕ) → Word n → Bool, ∀ k : ℕ,
    let n := 2*k + 24
    let m := Fintype.card (Padded n)
    m = n + 2^n ∧ Function.Injective (@pad n) ∧
    (∀ p : Program (Fin n), solves id (L n) p → 2^k < p.length) ∧
    (∃ p : Program (Fin n), solves id (L n) p ∧ p.length ≤ (n+2)*2^n) ∧
    (∃ q : Program (Padded n), solves pad (L n) q ∧ q.length ≤ m^2) := by sorry

end OMA.S_mo_325219_c2
