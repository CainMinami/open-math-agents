-- corrects: mo-464528
import Mathlib

/-!
# Bézout bounds for p-adic analytic graphs
https://mathoverflow.net/questions/464528

We answer the proposed bound in terms of the two max-degrees negatively.
Polynomial graphs y = F(x) are everywhere convergent analytic plane curves.
On such a graph x is a local parameter, so the intersection multiplicity
with y = G(x) at (a,F(a)) is the order of F-G at a. Thus the multiset
of roots of F-G records intersections over the integral disc with multiplicity.
-/

namespace OMA.S_mo_464528_c2

open Polynomial

variable {p : ℕ} [Fact p.Prime]

/-- Weierstrass degree on the closed unit disc for a polynomial.
Remove a common scalar so the reduction is nonzero, then take its degree,
i.e. the last index attaining the maximal coefficient norm.
The zero polynomial has no finite degree (degree minus infinity). -/
def HasWDeg (h : ℤ_[p][X]) (d : ℕ) : Prop :=
  ∃ (c : ℤ_[p]) (q : ℤ_[p][X]), c ≠ 0 ∧ h = C c * q ∧
    q.map PadicInt.toZMod ≠ 0 ∧ (q.map PadicInt.toZMod).natDegree = d

/-- All finite degrees of restrictions of y - F(x) to y = ax+b or x = ay+b. -/
def lineDegrees (F : ℤ_[p][X]) : Set ℕ :=
  {d | ∃ a b : ℤ_[p], HasWDeg (C a * X + C b - F) d ∨
    HasWDeg (X - F.comp (C a * X + C b)) d}

/-- Even with both max-degrees exactly two, finite intersections
counted with multiplicity are unbounded. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime], ∀ N : ℕ,
    ∃ F G : ℤ_[p][X], IsGreatest (lineDegrees F) 2 ∧
      IsGreatest (lineDegrees G) 2 ∧ F - G ≠ 0 ∧
      N < (F - G).roots.card := by sorry

end OMA.S_mo_464528_c2
