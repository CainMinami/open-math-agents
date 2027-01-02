-- corrects: arxiv-2410.18269
import Mathlib

/-!
# The diameter of random spanning trees between the uniform and the minimum spanning tree

Source: Ágnes Kúsz, *The diameter of random spanning trees interpolating between the UST and the MST
of the complete graph*, arXiv:2410.18269v2, abstract: "For β_n = n^α with 1 < α < 4/3, the behavior
of the typical diameter is a more delicate open question, but we conjecture that its exponent
strictly between 1/2 and 1/3." Section 1.2, after Theorem 1.6: "it is conjectured that the diameter
of WST^{β_n}_n grows like n^a for an a ∈ (1/3, 1/2)". Also Problem 1 and Remark 3.19.

**What was wrong.** The earlier statement was the lemma of Section 3.6 that compares the
conductances exp(U^(−γ)) and exp(−n^α U), two inequalities between explicit functions, which the
paper proves. Random trees and diameters did not appear.

**What changed.** `main` is now the conjecture on the diameter.

Notes.
* Model (Section 1.2): the edges of the complete graph on n vertices get independent labels U_e,
  uniform on [0,1]. Given the labels, a spanning tree T is drawn with probability proportional to
  ∏_{e ∈ T} exp(−β_n U_e).
* Labels are given to all unordered pairs of vertices, the pairs {v,v} included; no tree uses those.
* `diamProb n β lo hi` is the probability, over labels and tree, that lo ≤ diameter ≤ hi.
* "Grows like n^a" is read as in the abstract, for the exponent: for every ε > 0 the diameter is
  between n^{a−ε} and n^{a+ε} with probability tending to 1. Problem 1 of the source even expects
  Θ(n^a); this is not asked here.
* The exponent a may depend on α. The source gives no formula for it.
* Known: a = 1/3 for β_n much larger than n^{4/3} log n (Theorem 1.6), and a = 1/2 for β_n much
  smaller than n / log n (Theorem 1.7). So the open range of α is exactly 1 < α < 4/3.
-/

namespace OMA.S_arxiv_2410_18269_c2

open MeasureTheory Filter Topology

/-- The weight `∏_{e ∈ T} exp(-β U_e)` of a graph `T` with labels `U`. -/
noncomputable def weight {n : ℕ} (β : ℝ) (U : Sym2 (Fin n) → unitInterval)
    (T : SimpleGraph (Fin n)) : ℝ :=
  ∏ᶠ e ∈ T.edgeSet, Real.exp (-β * (U e : ℝ))

/-- For given labels `U`: the probability that the random tree has diameter in `[lo, hi]`. -/
noncomputable def condProb (n : ℕ) (β lo hi : ℝ) (U : Sym2 (Fin n) → unitInterval) : ℝ :=
  (∑ᶠ T ∈ {T : SimpleGraph (Fin n) | T.IsTree ∧ lo ≤ (T.diam : ℝ) ∧ (T.diam : ℝ) ≤ hi},
      weight β U T) /
    ∑ᶠ T ∈ {T : SimpleGraph (Fin n) | T.IsTree}, weight β U T

/-- The probability, over independent uniform labels and the tree, of a diameter in `[lo, hi]`. -/
noncomputable def diamProb (n : ℕ) (β lo hi : ℝ) : ℝ :=
  ∫ U : Sym2 (Fin n) → unitInterval, condProb n β lo hi U

/-- The conjecture of arXiv:2410.18269 for `β_n = n^α`, `1 < α < 4/3`. -/
theorem main :
    ∀ α : ℝ, 1 < α → α < 4 / 3 →
      ∃ a : ℝ, 1 / 3 < a ∧ a < 1 / 2 ∧
        ∀ ε : ℝ, 0 < ε →
          Tendsto (fun n : ℕ =>
            diamProb n ((n : ℝ) ^ α) ((n : ℝ) ^ (a - ε)) ((n : ℝ) ^ (a + ε))) atTop (𝓝 1) := by
  sorry

end OMA.S_arxiv_2410_18269_c2
