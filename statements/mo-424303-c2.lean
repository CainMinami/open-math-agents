-- corrects: mo-424303
import Mathlib

/-!
MathOverflow 424303, including the complexity issue raised in answer 430988.

The input is propositional syntax for a relation R(hidden, visible). Hidden bits
can include internal wires. Elimination produces plain SAT syntax over just the
visible bits. Its cost can be exponential in the hidden width. It never tests
any output for feasibility.

For the converse reduction, encode an arbitrary QBF ∃ z ∀ x P(x,z) by the
total function (c,z,x) ↦ (c ∧ ¬P(x,z), z). Every untagged output occurs.
The graph has linear size, so an efficient general SAT conversion even just
for function graphs would also convert these two-block QBFs to SAT.
No separation of complexity classes is assumed.
-/

namespace OMA.S_mo_424303_c2

abbrev Bits (V : Type) := V → Bool

inductive Form (V : Type) where
  | bit (i : V)
  | lit (b : Bool)
  | neg (p : Form V)
  | conj (p q : Form V)
  | eqv (p q : Form V)

namespace Form
variable {V W : Type}

def eval (a : Bits V) : Form V → Bool
  | bit i => a i
  | lit b => b
  | neg p => !(eval a p)
  | conj p q => eval a p && eval a q
  | eqv p q => eval a p == eval a q

def nodes : Form V → ℕ
  | bit _ | lit _ => 1
  | neg p => nodes p + 1
  | conj p q | eqv p q => nodes p + nodes q + 1

def subst (s : V → Form W) : Form V → Form W
  | bit i => s i
  | lit b => lit b
  | neg p => neg (subst s p)
  | conj p q => conj (subst s p) (subst s q)
  | eqv p q => eqv (subst s p) (subst s q)

end Form

open Form

abbrev Rel (X Z : Type) := Form (X ⊕ Z)

def Missing {X Z : Type} (r : Rel X Z) (z : Bits Z) : Prop :=
  ¬ ∃ x : Bits X, eval (Sum.elim x z) r = true

def fixFirst {n : ℕ} {Z : Type} (b : Bool) : Fin (n+1) ⊕ Z → Rel (Fin n) Z :=
  Sum.elim (Fin.cases (lit b) (fun i => bit (.inl i))) (fun j => bit (.inr j))

def compileSAT {Z : Type} : (n : ℕ) → Rel (Fin n) Z → Form Z
  | 0, r => neg (subst (Sum.elim Fin.elim0 bit) r)
  | n+1, r => conj (compileSAT n (subst (fixFirst false) r))
                    (compileSAT n (subst (fixFirst true) r))

abbrev Input (n m : ℕ) := Option (Fin m ⊕ Fin n)
abbrev Output (m : ℕ) := Option (Fin m)

variable {n m : ℕ}

def copyBits (is : List (Fin m)) : Rel (Input n m) (Output m) :=
  is.foldr (fun i t => conj (eqv (bit (.inl (some (.inl i))))
    (bit (.inr (some i)))) t) (lit true)

def graph (p : Rel (Fin n) (Fin m)) : Rel (Input n m) (Output m) :=
  conj (copyBits (List.finRange m))
    (eqv (bit (.inr none)) (conj (bit (.inl none))
      (neg (subst (Sum.elim (fun i => bit (.inl (some (.inr i))))
        (fun j => bit (.inl (some (.inl j))))) p))))

def tagged (z : Bits (Fin m)) : Bits (Output m)
  | none => true
  | some i => z i

theorem main :
    (∀ (n m : ℕ) (r : Rel (Fin n) (Fin m)),
      (∀ z, eval z (compileSAT n r) = true ↔ Missing r z) ∧
      nodes (compileSAT n r) + 1 = 2^n * (nodes r + 2)) ∧
    (∀ (n m : ℕ) (p : Rel (Fin n) (Fin m)),
      nodes (graph p) ≤ nodes p + 4*m + 7 ∧
      (∀ a : Bits (Input n m), ∃! b : Bits (Output m),
        eval (Sum.elim a b) (graph p) = true) ∧
      (∀ z, Missing (graph p) (tagged z) ↔
        ∀ x : Bits (Fin n), eval (Sum.elim x z) p = true) ∧
      ((∃ b, Missing (graph p) b) ↔
        ∃ z : Bits (Fin m), ∀ x : Bits (Fin n), eval (Sum.elim x z) p = true)) := by sorry

end OMA.S_mo_424303_c2
