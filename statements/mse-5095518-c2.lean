-- corrects: mse-5095518
import Mathlib

/-!
What makes one p-adic isometry be rational preserving, and another not?
https://math.stackexchange.com/questions/5095518
Credit: @Harry-Jing

The source attaches to 2-adic units `a, b, c, d` an isometry `T` of the 2-adic units for which
`f(x) = (a x + b) / (c T(x) + d)` is a unit for all unit inputs, and asks why `T` should be rational-preserving
for `(3x+1)/(T(x)+1)` but not for `(5x+1)/(T(x)+1)`. As the asker explains in the comments, the intended `T` is the
(negated) 3x+1 conjugacy map `Q` of Lagarias and Bernstein-Lagarias, `T` rational-preserving is Lagarias'
periodicity conjecture (open), and only the inverse of `T` is known to be rational-preserving.

This edition is a PARTIAL answer: it states everything the source presents as settled about this `T`, for all
coefficients, and it does not decide the open question. Write `S a b` for the map `x/2` on even, `(a x + b)/2` on odd
2-adic integers.

1. For all units `a, b, c, d` there is exactly one parity-preserving `T` on the 2-adic integers conjugating `S a b` to
   `S c d`; it is a bijective isometry, it restricts to an isometry of the units, and `f` is then unit-valued.
2. For `c = d = 1` (the case of both examples of the source): `T x` is rational exactly when the `a x + b` orbit of
   `x` is eventually periodic. If moreover `a, b` are rational (for instance `3, 1` or `5, 1`), then the inverse of
   `T` is rational-preserving, and `T` is rational-preserving on the units if and only if every rational 2-adic integer
   has an eventually periodic `a x + b` orbit (for `a = 3, b = 1` this is Lagarias' periodicity conjecture).
3. The defining property written in the question does not single out `T`: for all units `a, b, c, d` there are
   infinitely many isometries of the units making `f` unit-valued, not just a trivial one and one more. This is why
   `T` is defined here by the conjugacy.

Whose result: for 3x+1, parts 1 and 2 are known facts about the 3x+1 conjugacy map, going back to Lagarias (The 3x+1
problem and its generalizations, 1985); see Bernstein and Lagarias, The 3x+1 conjugacy map, 1996, which the asker cites
in the comments. The same argument is written here for all coefficients. Part 3 is an elementary observation of this
edition; it sharpens the remark of the commenter CPCH that trivial choices of `T` exist.

NOT covered: whether `T` is rational-preserving for `3x+1` (open), or fails to be for `5x+1` (open), and the
suggested link with rigid analytic geometry.

The earlier statement only said that `x = -b/a` makes the numerator of `f` zero.

Conventions: rational-preserving means that rational 2-adic integers go to rational ones (for 2-adic integers,
rational is the same as having eventually periodic digits, as the thread also notes). `T` is defined on all 2-adic
integers, with `T 0 = 0` as the asker prescribes, and is then restricted to units. At the one unit `x = -b/a` the
quotient `f` reads `0/0`, and this input is excluded.
-/

namespace OMA.S_mse_5095518_c2

/-- Half of an even 2-adic integer (the value `0` on odd inputs is never used below). -/
noncomputable def half (x : ℤ_[2]) : ℤ_[2] :=
  if h : ‖(x : ℚ_[2]) / 2‖ ≤ 1 then ⟨(x : ℚ_[2]) / 2, h⟩ else 0

open Classical in
/-- The `a x + b` map on the 2-adic integers: `x ↦ (a x + b) / 2` for odd `x` (that is, for units `x`) and
`x ↦ x / 2` for even `x`. For `a = 3`, `b = 1` it is the Collatz map. -/
noncomputable def S (a b : ℤ_[2]ˣ) (x : ℤ_[2]) : ℤ_[2] :=
  if IsUnit x then half (a * x + b) else half x

/-- `T` preserves parity and conjugates the `a x + b` map to the `c x + d` map. -/
def IsConj (a b c d : ℤ_[2]ˣ) (T : ℤ_[2] → ℤ_[2]) : Prop :=
  (∀ x, IsUnit (T x) ↔ IsUnit x) ∧ ∀ x, T (S a b x) = S c d (T x)

/-- The property written in the question: `g` is an isometry of the 2-adic units, and the quotient
`(a x + b) / (c g(x) + d)` is a 2-adic unit for every unit `x` with `a x + b ≠ 0`. -/
def IsUnitQuotientIsometry (a b c d : ℤ_[2]ˣ) (g : ℤ_[2]ˣ → ℤ_[2]ˣ) : Prop :=
  (∀ x y : ℤ_[2]ˣ, ‖(g x : ℤ_[2]) - (g y : ℤ_[2])‖ = ‖(x : ℤ_[2]) - (y : ℤ_[2])‖) ∧
  ∀ x : ℤ_[2]ˣ, (a * x + b : ℤ_[2]) ≠ 0 →
    ‖((a * x + b : ℤ_[2]) : ℚ_[2]) / ((c * g x + d : ℤ_[2]) : ℚ_[2])‖ = 1

/-- The 2-adic integer `x` is a rational number. -/
def IsRat (x : ℤ_[2]) : Prop := ∃ q : ℚ, (q : ℚ_[2]) = (x : ℚ_[2])

/-- The orbit of `x` under the `a x + b` map is eventually periodic. -/
def EventuallyPeriodic (a b : ℤ_[2]ˣ) (x : ℤ_[2]) : Prop :=
  ∃ m p : ℕ, 0 < p ∧ (S a b)^[m + p] x = (S a b)^[m] x

/-- Existence, uniqueness and isometry of the conjugacy `T`; rationality of `T x` in terms of orbits; the inverse of `T`
is rational-preserving; `T` is rational-preserving exactly when all rational orbits are eventually periodic; and the
condition written in the question has infinitely many solutions. -/
theorem main :
    (∀ a b c d : ℤ_[2]ˣ, ∃ T : ℤ_[2] ≃ᵢ ℤ_[2],
      IsConj a b c d T ∧ (∀ T' : ℤ_[2] → ℤ_[2], IsConj a b c d T' → T' = T) ∧ T 0 = 0 ∧
      ∃ g : ℤ_[2]ˣ → ℤ_[2]ˣ, (∀ x : ℤ_[2]ˣ, (g x : ℤ_[2]) = T x) ∧ IsUnitQuotientIsometry a b c d g) ∧
    (∀ (a b : ℤ_[2]ˣ) (T : ℤ_[2] ≃ᵢ ℤ_[2]), IsConj a b 1 1 T →
      (∀ x : ℤ_[2], IsRat (T x) ↔ EventuallyPeriodic a b x) ∧
      (IsRat a → IsRat b →
        (∀ y : ℤ_[2], IsRat y → IsRat (T.symm y)) ∧
        ((∀ x : ℤ_[2], IsUnit x → IsRat x → IsRat (T x)) ↔
          ∀ x : ℤ_[2], IsRat x → EventuallyPeriodic a b x))) ∧
    (∀ a b c d : ℤ_[2]ˣ, {g : ℤ_[2]ˣ → ℤ_[2]ˣ | IsUnitQuotientIsometry a b c d g}.Infinite) := by sorry

end OMA.S_mse_5095518_c2
