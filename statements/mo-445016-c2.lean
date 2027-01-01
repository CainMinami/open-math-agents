-- corrects: mo-445016
import Mathlib

/-!
MathOverflow 445016. Lapointe, Lascoux and Morse, Theorem 1, equations (2)–(4).
Partitions are padded to N parts. Equality of multiplicities implements sorting.
The two indices in (4) refer to the transfer before sorting.
-/

namespace OMA.S_mo_445016_c2

open Finset
variable {N : ℕ}
abbrev ExpVec (N : ℕ) := Fin N → ℕ

def mult (p : ExpVec N) (a : ℕ) : ℕ := ∑ i, if p i = a then 1 else 0

def transfer (p : ExpVec N) (i j : Fin N) (t : ℕ) : ExpVec N :=
  fun r => if r = i then p i - t else if r = j then p j + t else p r

def Raises (p q : ExpVec N) (i j : Fin N) (t : ℕ) : Prop :=
  i < j ∧ 0 < t ∧ 2*t ≤ p i - p j ∧ mult (transfer p i j t) = mult q

def ways (q : ExpVec N) (u v : ℕ) : ℕ :=
  if u = v then (mult q u).choose 2 else mult q u * mult q v

def printedC (p q : ExpVec N) (i j : Fin N) : ℕ :=
  (p i - p j) * ways q (q i) (q j)

def correctedC (p q : ExpVec N) (i j : Fin N) (t : ℕ) : ℕ :=
  (p i - p j) * ways q (p i - t) (p j + t)

noncomputable section
open Classical in

/-- The coefficient of x^b in the monomial symmetric polynomial m_p. -/
def monomialCoeff (p b : ExpVec N) : ℚ := if mult b = mult p then 1 else 0

/-- Diagonal of (2), with zero-based indexing. -/
def diagonal (α : ℚ) (q : ExpVec N) : ℚ :=
  ∑ i, (α / 2 * (q i : ℚ)^2 + ((N : ℚ) - 1 - 2 * i.val) / 2 * q i)

/-- Equation (2) in coefficient form. Expand (x_r+x_s)/(2(x_r-x_s))
as 1/2 + ∑_{k≥1} (x_s/x_r)^k for r<s. The constant terms and the
squared Euler derivatives give the diagonal. For each positive k the Euler
difference acts on the input exponent, obtained by undoing the shift.
Only k ≤ q_s can contribute. -/
def hCoeff (α : ℚ) (p q : ExpVec N) : ℚ :=
  diagonal α q * monomialCoeff p q +
  ∑ r, ∑ s, if r < s then
    ∑ k ∈ Icc 1 (q s),
      ((↑(q r + k) : ℚ) - ↑(q s - k)) * monomialCoeff p (transfer q s r k)
    else 0

def p22 : ExpVec 5 := ![2,2,0,0,0]
def q211 : ExpVec 5 := ![2,1,1,0,0]

theorem main :
    (Antitone p22 ∧ Antitone q211 ∧ Raises p22 q211 0 2 1 ∧ Raises p22 q211 1 2 1 ∧
      printedC p22 q211 0 2 = 4 ∧ printedC p22 q211 1 2 = 2 ∧
      correctedC p22 q211 0 2 1 = 2 ∧ correctedC p22 q211 1 2 1 = 2 ∧
      ∀ α, hCoeff α p22 q211 = 2) ∧
    (∀ (n : ℕ) (p q : ExpVec n), Antitone p → Antitone q → ∀ α : ℚ,
      (∀ i j t, Raises p q i j t → hCoeff α p q = correctedC p q i j t) ∧
      ((¬ ∃ i j t, Raises p q i j t) →
        hCoeff α p q = diagonal α q * monomialCoeff p q)) := by sorry

end
end OMA.S_mo_445016_c2
