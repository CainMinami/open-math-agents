-- corrects: mo-177426
import Mathlib

/-! MathOverflow 177426.  The two tests are linear systems over the prime field.
The columns are reduced products of powers of the input coefficient tables.
Reduction uses X^p = X and Y^p = Y, preserving exponent zero. -/

namespace OMA.S_mo_177426_c2

abbrev Point (p : ℕ) := ZMod p × ZMod p
abbrev Index (n : ℕ) := Fin n × Fin n
abbrev Table (p n : ℕ) := Index n → ZMod p

variable {p n : ℕ} [Fact p.Prime]

def ev (a : Table p n) (x : Point p) : ZMod p :=
  ∑ i, a i * (x.1 ^ i.1.val * x.2 ^ i.2.val)

def red (p : ℕ) [Fact p.Prime] : ℕ → Fin p
  | 0 => 0
  | k+1 => ⟨k % (p-1) + 1, by
      have h := (Fact.out : p.Prime).one_lt
      have := Nat.mod_lt k (show 0 < p-1 by omega)
      omega⟩

def term (p : ℕ) [Fact p.Prime] (i j : ℕ) : Table p p :=
  fun k => if k = (red p i, red p j) then 1 else 0

def reduceTable (a : Table p n) : Table p p :=
  ∑ i, a i • term p i.1.val i.2.val

def conv (a b : Table p p) : Table p p :=
  ∑ i, ∑ j, (a i * b j) • term p (i.1.val + j.1.val) (i.2.val + j.2.val)

def powers (a : Table p p) : ℕ → Table p p
  | 0 => term p 0 0
  | k+1 => conv (powers a k) a

def substCoeffs (a b : Table p n) (c : Table p p) : Table p p :=
  ∑ i, c i • conv (powers (reduceTable a) i.1.val) (powers (reduceTable b) i.2.val)

theorem main : ∀ (p d : ℕ) [Fact p.Prime] (a b : Table p (d+1)),
    let F := fun x : Point p => (ev a x, ev b x)
    let T := substCoeffs a b
    let regular := ∀ c, T c = 0 → c = 0
    (Function.Bijective F ↔ regular) ∧
    ((Function.Bijective F ∧ Function.minimalPeriod F (0,0) = p^2) ↔
      regular ∧ ∀ c, T c = c → ∃ k : ZMod p, c = k • term p 0 0) := by sorry

end OMA.S_mo_177426_c2
