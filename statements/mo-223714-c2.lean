-- corrects: mo-223714
import Mathlib

/-!
Does Mochizuki's proof of the abc conjecture give an upper bound for the quality of a triple?,
https://mathoverflow.net/questions/223714
Credit: @pankajarm
`Triple a b c`: coprime positive integers with `a + b = c`; `quality a b c = log c / log rad(abc)`. Proved:
(1) an explicit abc inequality gives an explicit quality bound: if `c ≤ K * rad(abc)^A` for all triples, with `K ≥ 1`,
then `quality ≤ A + log K / log 2` for all triples; (2) hence the abc conjecture implies that the quality is bounded
(stated in the question without proof); (3) the quality is bounded iff `c ≤ K * rad(abc)^A` holds for some constants
`K`, `A`; (4) there are triples with `quality > 1` and `c` arbitrarily large (the standard family `1 + (9^n - 1) = 9^n`).
Background result: no bound is proved unconditionally, and whether Mochizuki's argument yields explicit constants
(a comment by Felipe Voloch reports that it does not) is not covered.
-/

namespace OMA.S_mo_223714_c2

/-- The radical: the product of the distinct prime factors. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

def Triple (a b c : ℕ) : Prop := 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ a + b = c

noncomputable def quality (a b c : ℕ) : ℝ := Real.log c / Real.log (rad (a * b * c))

/-- `c ≤ K * rad(abc)^A` for all triples. -/
def Bound (K A : ℝ) : Prop := ∀ a b c, Triple a b c → (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ A

/-- The abc conjecture. -/
def ABC : Prop := ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, Bound K (1 + ε)

theorem main :
    (∀ K A : ℝ, 1 ≤ K → Bound K A → ∀ a b c, Triple a b c → quality a b c ≤ A + Real.log K / Real.log 2) ∧
    (ABC → ∃ Q : ℝ, ∀ a b c, Triple a b c → quality a b c ≤ Q) ∧
    ((∃ Q : ℝ, ∀ a b c, Triple a b c → quality a b c ≤ Q) ↔ ∃ K A : ℝ, Bound K A) ∧
    (∀ N : ℕ, ∃ a b c, Triple a b c ∧ N < c ∧ 1 < quality a b c) := by sorry

end OMA.S_mo_223714_c2
