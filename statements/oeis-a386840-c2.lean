-- corrects: oeis-a386840
import Mathlib

/-!
OEIS A386840 (https://oeis.org/A386840), finiteness of each term.
We use the ML degree one parametrization of Améndola, Nguyen and Oldekop
(https://mathrepo.mis.mpg.de/FundamentalModels/). States are indexed by
distinct nonconstant monomials, so their ordering is immaterial.
Coefficients are extended by zero off the support.
-/

namespace OMA.S_oeis_a386840_c2

abbrev Model := Finset (ℕ × ℕ) × ((ℕ × ℕ) → ℝ)

def normalized (s : Finset (ℕ × ℕ)) (c : (ℕ × ℕ) → ℝ) : Prop :=
  (∀ e ∈ s, 0 < c e) ∧ (∀ e ∉ s, c e = 0) ∧
  ∀ t ∈ Set.Icc (0 : ℝ) 1, (∑ e ∈ s, c e * t ^ e.1 * (1 - t) ^ e.2) = 1

def fundamental (m : Model) : Prop :=
  (0, 0) ∉ m.1 ∧ normalized m.1 m.2 ∧
  ∀ c, normalized m.1 c → c = m.2

def degreeExactly (s : Finset (ℕ × ℕ)) (d : ℕ) : Prop :=
  (∀ e ∈ s, e.1 + e.2 ≤ d) ∧ ∃ e ∈ s, e.1 + e.2 = d

theorem main : ∀ n : ℕ, 1 ≤ n →
    {m : Model | m.1.card = n ∧ degreeExactly m.1 (2 * n - 6) ∧ fundamental m}.Finite := by
  sorry

end OMA.S_oeis_a386840_c2
