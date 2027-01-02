-- corrects: mse-4906692
import Mathlib

/-!
The convergence of the Flint Hills series vs the convergence of its general term,
https://math.stackexchange.com/questions/4906692
Credit: @pankajarm

How the two open problems are related. Write `term n = 1 / (n^3 sin(n)^2)`. Proved here:
(1) if the series converges then the limit of `term` exists and is `0`;
(2) if `term` converges to any number at all, that number is `0`;
(3) if `term n = O(n^(-ε))` for some `ε > 0`, however small, then the series converges.
So the two problems differ only by an arbitrarily small power of `n` in the rate at which `term` tends to `0`.
Part (3) uses that `1, ..., N` are well separated modulo `π`, not just a termwise comparison.
This explains the relation asked about; whether the series or the limit actually exists is not settled and stays open.
-/

namespace OMA.S_mse_4906692_c2

open Filter Asymptotics

/-- The general term of the Flint Hills series. -/
noncomputable def term (n : ℕ) : ℝ := 1 / ((n : ℝ) ^ 3 * Real.sin n ^ 2)

theorem main :
    (Summable term → Tendsto term atTop (nhds 0)) ∧
    (∀ L : ℝ, Tendsto term atTop (nhds L) → L = 0) ∧
    (∀ ε : ℝ, 0 < ε → term =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-ε)) → Summable term) := by sorry

end OMA.S_mse_4906692_c2
