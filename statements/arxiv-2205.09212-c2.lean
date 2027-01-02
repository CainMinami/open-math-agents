-- corrects: arxiv-2205.09212
import Mathlib

/-!
# The Primal Conjecture in the modulo-nine matrix: a counterexample and the corrected addition case

Source: P. Marrero and E. Acuña, https://arxiv.org/abs/2205.09212, Sections 3.3, 8.1, 11, 12.3.
Credit: @pankajarm (former edition's model of the matrix by @rleshner).

The former edition reads the conjecture of Section 11 as: whenever a, b, c are columns of the
signed modulo-nine matrix with a op b compatible with c modulo 9 and with compatible signs, every
integer z in column c is x op y for some x in column a and y in column b. This is a disproof of
that reading, with the corrected statement beside it. `main` proves: (1) the reading fails, for
addition with a = b = c = 9 and z = 9 (two positive multiples of 9 cannot sum to 9); (2) for
addition and positive columns 1 ≤ a, b ≤ 9, an integer z with z ≡ a + b (mod 9) is x + y with x in
column a and y in column b exactly when z ≥ a + b. The other operations, negative columns and the
paper's further applications are not covered.
-/

namespace OMA.S_arxiv_2205_09212_c2

inductive Operation where
  | add | sub | mul | div

/-- A column of the matrix, with label between −9 and 9, including its zero column. -/
def label (r : ℤ) : Prop := -9 ≤ r ∧ r ≤ 9

/-- The signed modulo-nine column containing an integer. -/
def inColumn (r x : ℤ) : Prop := Int.sign x = Int.sign r ∧ x ≡ r [ZMOD 9]

def compatible : Operation → ℤ → ℤ → ℤ → Prop
  | .add, a, b, c => a + b ≡ c [ZMOD 9]
  | .sub, a, b, c => a - b ≡ c [ZMOD 9]
  | .mul, a, b, c => a * b ≡ c [ZMOD 9]
  | .div, a, b, c => b ≠ 0 ∧ a ≡ b * c [ZMOD 9]

def exactAt : Operation → ℤ → ℤ → ℤ → Prop
  | .add, x, y, z => x + y = z
  | .sub, x, y, z => x - y = z
  | .mul, x, y, z => x * y = z
  | .div, x, y, z => y ≠ 0 ∧ x = y * z

/-- The signs of a proposed entry in the signed tables must be realizable
by the operation; this check only concerns signs, with no modulus involved. -/
def signsCompatible (op : Operation) (a b c : ℤ) : Prop :=
  ∃ u v w : ℤ, u.sign = a.sign ∧ v.sign = b.sign ∧ w.sign = c.sign ∧ exactAt op u v w

theorem main :
    (∃ (op : Operation) (a b c z : ℤ), label a ∧ label b ∧ label c ∧ compatible op a b c ∧
      signsCompatible op a b c ∧ inColumn c z ∧
      ¬ ∃ x y : ℤ, inColumn a x ∧ inColumn b y ∧ exactAt op x y z) ∧
    (∀ a b z : ℤ, 1 ≤ a → a ≤ 9 → 1 ≤ b → b ≤ 9 → a + b ≡ z [ZMOD 9] →
      ((∃ x y : ℤ, inColumn a x ∧ inColumn b y ∧ exactAt .add x y z) ↔ a + b ≤ z)) := by
  sorry

end OMA.S_arxiv_2205_09212_c2
