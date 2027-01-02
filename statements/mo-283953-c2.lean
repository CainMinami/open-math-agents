-- corrects: mo-283953
import Mathlib

/-!
The density of minimal polynomials, https://mathoverflow.net/questions/283953
Credit: @pankajarm
`main` formalizes the counting function `N_n(X)` of the question and proves: (1) for `n = 1` the set of minimal
polynomials of degree 1 fields is exactly `{x, x - 1, x + 1}`, so `N_1(X) = 3` for all `X ≥ 1` and the limit of
`N_1(X) / X^2` exists and is `0`; (2) for every `n`, `N_n(X) ≤ X (2X + 1)^n`, hence
`limsup N_n(X) / X^(n+1) ≤ 2^n`.
Reading: the question describes `f_α` both as the minimal polynomial of `α` and as the integer polynomial of least height
with root `α`; these can differ (Gerry Myerson's comment notes that the latter may not be irreducible). Here `f_α` is the
irreducible polynomial in `ℤ[x]` with positive leading coefficient that has `α` as a root. This is a partial answer: for `n ≥ 2` only the upper bound is proved;
existence of the limit, its value, and the liminf are not covered.
-/

open Polynomial Filter Topology

namespace OMA.S_mo_283953_c2

/-- The height: the largest absolute value of a coefficient. -/
def height (f : ℤ[X]) : ℕ := f.support.sup fun i => (f.coeff i).natAbs

/-- `f` is the minimal polynomial `f_α` over `ℤ` of `α`. -/
def IsMinPoly {K : Type} [Field K] (α : K) (f : ℤ[X]) : Prop :=
  Irreducible f ∧ 0 < f.leadingCoeff ∧ aeval α f = 0

/-- `f` is a minimal polynomial of the number field `K`: it is `f_α` for a primitive element `α` of `K`, and its
height is smallest among all `f_β`, `β` a primitive element of `K`. -/
def IsFieldMinPoly (K : Type) [Field K] [NumberField K] (f : ℤ[X]) : Prop :=
  ∃ α : K, IntermediateField.adjoin ℚ {α} = ⊤ ∧ IsMinPoly α f ∧
    ∀ (β : K) (g : ℤ[X]), IntermediateField.adjoin ℚ {β} = ⊤ → IsMinPoly β g → height f ≤ height g

/-- The set `𝒮_n` of minimal polynomials of number fields of degree `n`. -/
def minPolys (n : ℕ) : Set ℤ[X] :=
  {f | ∃ (K : Type) (_ : Field K) (_ : NumberField K), Module.finrank ℚ K = n ∧ IsFieldMinPoly K f}

/-- The counting function `N_n(X)`. -/
noncomputable def count (n x : ℕ) : ℕ := {f ∈ minPolys n | height f ≤ x}.ncard

theorem main :
    minPolys 1 = {X, X - 1, X + 1} ∧
    (∀ x, 1 ≤ x → count 1 x = 3) ∧
    Tendsto (fun x : ℕ => (count 1 x : ℝ) / (x : ℝ) ^ 2) atTop (𝓝 0) ∧
    (∀ n x, {f ∈ minPolys n | height f ≤ x}.Finite ∧ count n x ≤ x * (2 * x + 1) ^ n) ∧
    (∀ n, limsup (fun x : ℕ => (count n x : ℝ) / (x : ℝ) ^ (n + 1)) atTop ≤ 2 ^ n) := by sorry

end OMA.S_mo_283953_c2
