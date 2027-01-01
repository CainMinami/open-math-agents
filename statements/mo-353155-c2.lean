-- corrects: mo-353155
import Mathlib

/-!
MathOverflow 353155 asks whether two algebraic facts suffice for decidability.
The post leaves the formula, sentence coding and presentation unspecified.
For a negative answer we give a concrete instance, including the first-order
assertion about the free algebra mentioned in the author's final note.

Take X a point. In the extensional presentation of V^X, sections over the
point are ordinary sets (ZFSet), restriction to the empty open is unique,
and the open truth value of a closed assertion contains the point iff that
assertion holds. Thus even unbounded set quantifiers below use ZFSet.

For the one-element operator poset, 2(T) is the two-element Boolean
algebra with identity operator. In its generated variety the free algebra
on one generator is the algebra of unary term functions on 2. All four
functions occur (constants, projection, negated projection). This is the
Boolean product of two copies of 2. Its maps to 2 are the two evaluations.
We represent functions internally by their graphs of ordered pairs.

Code n denotes the closed sentence ∃ z, (n,z) ∈ R with the fixed check
parameter R below. R is given by a bounded computation test, independently
of the input. A finite list presents a set v of these codes. The assertion
asks for a homomorphism to 2 assigning the generator the truth of the
disjunction coded by v and taking its Heyting negation to 1. This uses only
membership, equality, logical operations and set quantification with fixed
parameters (ordered pairs are definable). Unary serialization of the
standard list code gives a binary word. Even on valid words there can be
no computable reduction to any decidable language, including IPC validity.
-/
namespace OMA.S_mo_353155_c2

open Nat.Partrec
open Encodable

abbrev V := ZFSet.{0}
abbrev Word := List Bool
abbrev Free := Bool → Bool

noncomputable section

def num (n : ℕ) : V := (n : Ordinal.{0}).toZFSet

def bit (b : Bool) : V := num (if b then 1 else 0)

def graph (a : Free) : V :=
  ZFSet.range fun b : Bool => ZFSet.pair (bit b) (bit (a b))

def generator : Free := id

def negGenerator : Free := fun b => generator b ⇨ (⊥ : Bool)

def evaluations : V :=
  ZFSet.range fun b : Bool =>
    ZFSet.range fun a : Free => ZFSet.pair (graph a) (bit (a b))

def records : V :=
  ZFSet.range fun w : {p : Code × ℕ × ℕ // p.2.2 ∈ Code.evaln p.2.1 p.1 0} =>
    ZFSet.pair (num (encode w.val.1)) (ZFSet.pair (num w.val.2.1) (num w.val.2.2))

def codes (l : List Code) : V :=
  ZFSet.range fun c : {c : Code // c ∈ l} => num (encode c.val)

def sentence (n : V) : Prop := ∃ z : V, ZFSet.pair n z ∈ records

def assertion (v : V) : Prop :=
  ∃ h : V, h ∈ evaluations ∧
    (ZFSet.pair (graph generator) (bit true) ∈ h ↔ ∃ n : V, n ∈ v ∧ sentence n) ∧
    ZFSet.pair (graph negGenerator) (bit true) ∈ h

def truth (v : V) : TopologicalSpace.Opens Unit :=
  ⟨{_x : Unit | assertion v}, isOpen_discrete _⟩

def forces (u : TopologicalSpace.Opens Unit) (v : V) : Prop := u ≤ truth v

end

def word (l : List Code) : Word := (List.range (encode l)).map fun _ => true

theorem main : ¬ ∃ (r : Word → Word) (d : Word → Bool),
    Computable r ∧ Computable d ∧
    ∀ l : List Code, d (r (word l)) = true ↔ forces ⊤ (codes l) := by sorry

end OMA.S_mo_353155_c2
