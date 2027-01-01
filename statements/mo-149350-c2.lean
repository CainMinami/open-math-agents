-- corrects: mo-149350
import Mathlib

/-!
# Minimizing squared bilinear measurements over the orthogonal group

Matt, https://mathoverflow.net/questions/149350 (CC BY-SA 3.0).

We take the computational obstruction alternative in the question. The general
real problem always has a minimizer. Even distinguishing zero optimal cost
from optimal cost at least an inverse polynomial, on small integer data,
by polynomial size Boolean circuits would imply NP/poly ⊆ P/poly.
This concerns efficient computation and makes no claim about the syntax
of closed forms.

The classes below use nonuniform fan-in two NAND circuits with unrestricted
fan-out. Input and constant wires are free. Gate numbers give a topological
order, so a consistent valuation in the acceptance definition is unique.
NP/poly allows an additional polynomial length existential input.
-/

namespace OMA.S_mo_149350_c2

def orth {I : Type} [Fintype I] [DecidableEq I] (M : Matrix I I ℝ) : Prop :=
  M.transpose * M = 1

def cost {R I : Type} [Fintype R] [Fintype I] (A B : R → I → ℝ)
    (M : Matrix I I ℝ) : ℝ :=
  ∑ r, (∑ j, (∑ i, A r i * M i j) * B r j) ^ 2

def Minimizes {R I : Type} [Fintype R] [Fintype I] [DecidableEq I]
    (A B : R → I → ℝ) (M : Matrix I I ℝ) : Prop :=
  orth M ∧ ∀ N, orth N → cost A B M ≤ cost A B N

abbrev Wire (X : Type) (g : ℕ) := Bool ⊕ X ⊕ Fin g

structure Circuit (X : Type) (g : ℕ) where
  src : Fin g → Bool → Wire X g
  out : Wire X g
  earlier : ∀ i b j, src i b = .inr (.inr j) → j < i

def value {X : Type} {g : ℕ} (x : X → Bool) (z : Fin g → Bool) : Wire X g → Bool :=
  Sum.elim id (Sum.elim x z)

def accepts {X : Type} {g : ℕ} (C : Circuit X g) (x : X → Bool) : Prop :=
  ∃ z : Fin g → Bool, value x z C.out = true ∧
    ∀ i, z i = !(value x z (C.src i false) && value x z (C.src i true))

abbrev LanguageFamily := (n : ℕ) → (Fin n → Bool) → Prop

def Ppoly : Set LanguageFamily :=
  {L | ∃ k : ℕ, ∀ n, ∃ g : ℕ, g ≤ (n + 2)^k ∧
    ∃ C : Circuit (Fin n) g, ∀ x, L n x ↔ accepts C x}

def NPpoly : Set LanguageFamily :=
  {L | ∃ k : ℕ, ∀ n, ∃ w g : ℕ, w + g ≤ (n + 2)^k ∧
    ∃ C : Circuit (Fin n ⊕ Fin w) g, ∀ x, L n x ↔
      ∃ y : Fin w → Bool, accepts C (Sum.elim x y)}

/- Each entry uses five positive bits and one negative bit, representing
every integer from −1 through 5. The first index chooses A or B. -/
abbrev Port (R I : Type) := Bool × R × I × Fin 6

def bit (b : Bool) : ℝ := if b then 1 else 0

def decode {R I : Type} (u : Port R I → Bool) (b : Bool) (r : R) (i : I) : ℝ :=
  bit (u (b,r,i,0)) + bit (u (b,r,i,1)) + bit (u (b,r,i,2)) +
    bit (u (b,r,i,3)) + bit (u (b,r,i,4)) - bit (u (b,r,i,5))

noncomputable def gap (d : ℕ) : ℝ := (1 / (100 * ((d : ℝ) + 1))) ^ 2

def PolyGapDecision : Prop :=
  ∃ k : ℕ, ∀ (R I : Type) [Fintype R] [Fintype I] [DecidableEq I],
    ∃ g : ℕ, g ≤ (Fintype.card R + Fintype.card I + 2)^k ∧
    ∃ C : Circuit (Port R I) g, ∀ u M, Minimizes (decode u false) (decode u true) M →
      (cost (decode u false) (decode u true) M = 0 → accepts C u) ∧
      (gap (Fintype.card I) ≤ cost (decode u false) (decode u true) M → ¬ accepts C u)

theorem main :
    (∀ (R I : Type) [Fintype R] [Fintype I] [DecidableEq I] (A B : R → I → ℝ),
      ∃ M, Minimizes A B M) ∧
    (PolyGapDecision → NPpoly ⊆ Ppoly) := by sorry

end OMA.S_mo_149350_c2
