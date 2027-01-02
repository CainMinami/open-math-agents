-- corrects: mo-506822
import Mathlib

/-!
Reverse Mathematics and a weak version of Cousin's lemma, https://mathoverflow.net/questions/506822
Credit: @pankajarm
Background result: Cousin's lemma and Vitali's principle both fail when only rational points are available. There is a
gauge Ψ : ℚ → ℚ, Ψ > 0 (Ψ(q) = 2^-(code(q)+3) for an enumeration of ℚ), such that for every finite set of rational
centres the union of the open balls B(q, Ψ q) has Lebesgue measure at most 1/2 (so Vitali's principle fails for every
ε < 1/2), and some rational r ∈ (0,1) lies outside every closed ball. So both principles have content that a countable
set of points cannot supply. The questions of what ACA₀ proves for effectively Baire 2 or arithmetical-graph Ψ are not
covered (no subsystem of second-order arithmetic is formalized).
-/

namespace OMA.S_mo_506822_c2
open MeasureTheory

theorem main :
    ∃ Ψ : ℚ → ℚ, (∀ q, 0 < Ψ q) ∧ ∀ t : Finset ℚ,
      volume (⋃ q ∈ t, Metric.ball (q : ℝ) (Ψ q)) ≤ ENNReal.ofReal (1 / 2) ∧
      ∃ r : ℚ, 0 < r ∧ r < 1 ∧ ∀ q ∈ t, ((Ψ q : ℚ) : ℝ) < |(r : ℝ) - q| := by sorry

end OMA.S_mo_506822_c2
