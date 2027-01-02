-- corrects: mo-223639
import Mathlib

/-!
https://mathoverflow.net/questions/223639
Work in translated and scaled coordinates, with the unit cube as reference.
Each entry encodes a monomial by its coefficient and list of variable indices.
Use collected terms (one entry per exponent vector) to measure input degree.
For even k the absolute powers in the output are ordinary kth powers.
-/
namespace OMA.S_mo_223639_c2

abbrev Terms (n : ℕ) := List (ℝ × List (Fin n))

noncomputable def eval {n} (p : Terms n) (x : Fin n → ℝ) : ℝ :=
  (p.map fun t => t.1 * (t.2.map x).prod).sum

noncomputable def mass {n} (p : Terms n) : ℝ :=
  (p.map fun t => |t.1|).sum

noncomputable def approx {n} (k : ℕ) (lo hi : Terms n) (x : Fin n → ℝ) : ℝ :=
  eval lo x + (1 + mass lo + mass hi) * ∑ i, x i ^ k

noncomputable def errorBound {n} (k : ℕ) (lo hi : Terms n) (r : ℝ) : ℝ :=
  ((1 + mass lo + mass hi) * n + mass hi) * r ^ k

theorem main : ∀ (n k : ℕ) (lo hi : Terms n), 0 < k → Even k →
    (∀ t ∈ lo, t.2.length < k) → (∀ t ∈ hi, k ≤ t.2.length) →
    (∃ t ∈ hi, k < t.2.length ∧ t.1 ≠ 0) →
    {x | approx k lo hi x ≤ 0} ⊆ {x | eval (lo ++ hi) x ≤ 0} ∧
    ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      (∀ x, ‖x‖ ≤ r → 0 ≤ approx k lo hi x - eval (lo ++ hi) x ∧
        approx k lo hi x - eval (lo ++ hi) x ≤ errorBound k lo hi r) ∧
      {x | ‖x‖ ≤ r ∧ eval (lo ++ hi) x ≤ -errorBound k lo hi r} ⊆
        {x | approx k lo hi x ≤ 0} := by sorry

end OMA.S_mo_223639_c2
