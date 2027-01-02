-- corrects: mo-371880
import Mathlib

/-!
# The two Kuznetsov components of a Gushel-Mukai threefold agree numerically

Source: https://mathoverflow.net/questions/371880
Credit: @pankajarm; the equivalence was pointed out in a comment by Sasha, citing Kuznetsov and
Perry, Derived categories of Gushel-Mukai varieties, Compositio Math. 154 (2018), section 2.8.

The question asks whether Ku(X) (from the decomposition with E, O) and A_X (from the decomposition
with O and the dual bundle of E) are equivalent. Numerical model: a class is its Chern character
r + h H + l L + p P, with H^2 = 10 L, H L = P, the pairing chi(a, b) is Hirzebruch-Riemann-Roch
applied to the dual of a times b, ch O = 1, ch O(H) = 1 + H + 5 L + 5/3 P, ch E = 2 - H + L + 1/3 P.
Ku is the set of classes v with chi(E, v) = chi(O, v) = 0, and A is the set with chi(O, v) = 0 and
chi(dual of E, v) = 0. The map Phi is twisting by O(H) followed by left mutation through O.
`main` proves: Phi maps Ku into A and is a bijection from Ku onto A that preserves chi; chi is
symmetric on Ku; and Ku is not equal to A (some class lies in Ku but not in A).
This is a partial answer: it is the numerical shadow of the equivalence of categories, which
itself is not proved here. The earlier statement records mutation identities and Euler
characteristics on X; the question asks how Ku(X) and A_X compare.
-/

namespace OMA.S_mo_371880_c2

/-- A Chern character `r + h H + l L + p P` on the threefold. -/
structure Ch where
  r : ℚ
  h : ℚ
  l : ℚ
  p : ℚ

/-- Cup product, with `H ^ 2 = 10 L` and `H L = P`. -/
def mul (a b : Ch) : Ch :=
  ⟨a.r * b.r, a.r * b.h + a.h * b.r, a.r * b.l + 10 * a.h * b.h + a.l * b.r,
    a.r * b.p + a.h * b.l + a.l * b.h + a.p * b.r⟩

/-- The Chern character of the dual. -/
def dual (a : Ch) : Ch := ⟨a.r, -a.h, a.l, -a.p⟩

/-- Degree of the product with the Todd class `1 + H / 2 + 17 / 6 L + P`. -/
def hrr (a : Ch) : ℚ := a.r + 17 / 6 * a.h + a.l / 2 + a.p

/-- The Euler pairing `chi(a, b)`. -/
def chi (a b : Ch) : ℚ := hrr (mul (dual a) b)

/-- The structure sheaf. -/
def chO : Ch := ⟨1, 0, 0, 0⟩

/-- The line bundle `O(H)`. -/
def chH : Ch := ⟨1, 1, 5, 5 / 3⟩

/-- The rank two bundle `E`. -/
def chE : Ch := ⟨2, -1, 1, 1 / 3⟩

/-- Numerical classes of `Ku(X)`, the right orthogonal of `E` and `O`. -/
def Ku (v : Ch) : Prop := chi chE v = 0 ∧ chi chO v = 0

/-- Numerical classes of `A_X`, the right orthogonal of `O` and the dual of `E`. -/
def Ax (v : Ch) : Prop := chi chO v = 0 ∧ chi (dual chE) v = 0

/-- Twist by `O(H)`, then left mutation through `O`. -/
def Phi (v : Ch) : Ch :=
  ⟨(mul v chH).r - chi chO (mul v chH), (mul v chH).h, (mul v chH).l, (mul v chH).p⟩

theorem main :
    (∀ v : Ch, Ku v → Ax (Phi v)) ∧
    (∀ w : Ch, Ax w → ∃! v : Ch, Ku v ∧ Phi v = w) ∧
    (∀ v w : Ch, Ku v → Ku w → chi (Phi v) (Phi w) = chi v w) ∧
    (∀ v w : Ch, Ku v → Ku w → chi v w = chi w v) ∧
    (∃ v : Ch, Ku v ∧ ¬ Ax v) := by sorry

end OMA.S_mo_371880_c2
