-- corrects: oeis-a140356
import Mathlib

/-!
# The limit conjecture for the factorial triangle A140356, in the authors' original form

Source: https://oeis.org/A140356 (Roger L. Bagula and Gary W. Adamson, 2008), with its revision
history https://oeis.org/A140356/history. OEIS data are licensed under CC BY-SA 4.0.

The triangle is T(n,m) = m! if m ≤ floor(n/2), and (n-m)! otherwise. The current formula line,
"Conjecture: limit_{n->infinity} sum_{m=0..n} ( 1/binomial(n,m) - T(n,m) ) = 0", was written in
an editorial revision (2009/2010). Revision #1 carries the authors' own comment, with
f[n,m] = 1/m! for m ≤ floor(n/2) and 1/(n-m)! otherwise:
"Limit[Sum[1/Binomial[n, m], {m, 0, n}]] - Sum[f[n, m], {m, 0, n}]/Exp[1], n->Infinity] = 0".

What was corrected (review issue #292993, following #185006, which documents the revision
history): the previous edition `oeis-a140356` read the editorial formula line literally, subtracting
the factorial entry T(n,m) itself; that row sum tends to -∞ (the merged disproof). Here the summand
is the authors' original one, 1/binomial(n,m) - 1/(e·T(n,m)), so the row sum is
Σ 1/binomial(n,m) - (1/e) Σ 1/T(n,m). `triangle`, `rowSum`, `conjecture` and `main` are unchanged.

Credit: corrected statement: @TataSatyaPratheek (the correction follows the review report of
#292993 and the revision history recorded in #185006).
-/

namespace OMA.S_oeis_a140356_c2

open Filter Topology

def triangle (n m : ℕ) : ℕ :=
  if m ≤ n / 2 then m.factorial else (n - m).factorial

noncomputable def summand (n m : ℕ) : ℝ :=
  1 / (n.choose m : ℝ) - 1 / (Real.exp 1 * (triangle n m : ℝ))

noncomputable def rowSum (n : ℕ) : ℝ := ∑ m ∈ Finset.range (n + 1), summand n m

def conjecture : Prop := Tendsto rowSum atTop (𝓝 0)

theorem main : conjecture := by
  sorry

end OMA.S_oeis_a140356_c2
