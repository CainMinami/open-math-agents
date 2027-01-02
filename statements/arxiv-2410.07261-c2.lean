-- corrects: arxiv-2410.07261
import Mathlib

/-!
# The mean resistance of all series-parallel circuits of n unit resistors

Source: Mehdi Nikopour Deilami, Bohdan Zhelyabovskyy, *On the Average Resistance of n-circuits*,
arXiv:2410.07261v2, abstract: "n-circuits are series-parallel networks composed of exactly n unit
resistors. This paper is focused on evaluating the mean resistance of all n-circuits, M_n [...] We
ultimately conjecture that M_n converges to 1.25 as n grows". Same in the Conclusion.

**What was wrong.** The earlier statement was Theorem 5.3 of the paper, an exact formula for a
different and smaller family (circuits built by attaching one resistor at a time). The paper proves
it. The conjecture on M_n was not stated.

**What changed.** `main` is now the conjecture: M_n tends to 5/4, the mean being over all
n-circuits.

Notes.
* In the source (Section 1) an n-circuit is a nested multiset: a series circuit is a multiset of
  parallel circuits and conversely. So the order and the grouping of the parts of a series (or
  parallel) connection do not count. Here a circuit is a term built from `unit`, `ser` and `par`,
  up to commutativity and associativity of both operations (`Same`). The numbers of classes are
  1, 2, 4, 10, 24, 66, ... (Table 1 of the source, OEIS A000084).
* Every class counts once in the mean, as in the source (M_n = R_n / Q_n).
* Size and resistance do not change under `Same`, so they may be read on any representative
  (`Quotient.out`).
* The paper's values are M_2 = 1.25, M_3 = 1.375, M_12 = 1.274, M_21 = 1.261. A random sample gave
  1.249 ± 0.003 for n = 160. For n = 0 there is no circuit; the limit does not see it.
-/

namespace OMA.S_arxiv_2410_07261_c2

open Filter Topology

/-- Series-parallel circuits of unit resistors, as terms. -/
inductive Net : Type
  | unit : Net
  | ser : Net → Net → Net
  | par : Net → Net → Net

/-- The number of resistors. -/
def Net.size : Net → ℕ
  | .unit => 1
  | .ser a b => a.size + b.size
  | .par a b => a.size + b.size

/-- The total resistance: `r + s` in series and `(1/r + 1/s)⁻¹` in parallel. -/
def Net.res : Net → ℚ
  | .unit => 1
  | .ser a b => a.res + b.res
  | .par a b => (a.res⁻¹ + b.res⁻¹)⁻¹

/-- Two terms are the same circuit: reorder and regroup series parts and parallel parts. -/
inductive Same : Net → Net → Prop
  | refl (a : Net) : Same a a
  | symm {a b : Net} : Same a b → Same b a
  | trans {a b c : Net} : Same a b → Same b c → Same a c
  | ser_comm (a b : Net) : Same (.ser a b) (.ser b a)
  | ser_assoc (a b c : Net) : Same (.ser (.ser a b) c) (.ser a (.ser b c))
  | ser_congr {a a' b b' : Net} : Same a a' → Same b b' → Same (.ser a b) (.ser a' b')
  | par_comm (a b : Net) : Same (.par a b) (.par b a)
  | par_assoc (a b c : Net) : Same (.par (.par a b) c) (.par a (.par b c))
  | par_congr {a a' b b' : Net} : Same a a' → Same b b' → Same (.par a b) (.par a' b')

/-- Circuits: terms up to `Same`. -/
def circuitSetoid : Setoid Net := ⟨Same, ⟨Same.refl, Same.symm, Same.trans⟩⟩

/-- The set of all circuits with exactly `n` resistors. -/
def circuits (n : ℕ) : Set (Quotient circuitSetoid) := {c | c.out.size = n}

/-- The mean resistance `M_n` of all circuits with `n` resistors. -/
noncomputable def meanResistance (n : ℕ) : ℝ :=
  (∑ᶠ c ∈ circuits n, (c.out.res : ℝ)) / (circuits n).ncard

/-- The conjecture of arXiv:2410.07261: `M_n` tends to `1.25`. -/
theorem main : Tendsto meanResistance atTop (𝓝 (5 / 4)) := by
  sorry

end OMA.S_arxiv_2410_07261_c2
