-- corrects: mo-327079
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Logic.ExistsUnique

/-!
Formal calculus of Laurent series in characteristic zero, https://mathoverflow.net/questions/327079
Credit: @pankajarm
The earlier statement treats local compactness. The question asks about calculus.
Represent Laurent series by coefficients with support bounded below. Termwise
differentiation preserves this class. A series has a unique formal primitive with
any prescribed constant coefficient exactly when its residue vanishes. This partial
answer addresses formal integration only. It omits analytic integration, maximum
modulus, critical radii and references.
-/

namespace OMA.S_mo_327079_c2

def Laurent {K : Type} [Zero K] (a : ℤ → K) : Prop :=
  ∃ N : ℤ, ∀ n : ℤ, n < N → a n = 0

def derivative {K : Type} [Field K] (a : ℤ → K) (n : ℤ) : K :=
  ((n + 1 : ℤ) : K) * a (n + 1)

theorem main : ∀ (K : Type) [Field K] [CharZero K] (a : ℤ → K), Laurent a →
    Laurent (derivative a) ∧ ∀ z : K, a (-1) = 0 ↔
      ∃! b : ℤ → K, Laurent b ∧ b 0 = z ∧ derivative b = a := by sorry

end OMA.S_mo_327079_c2
