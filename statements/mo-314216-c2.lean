-- corrects: mo-314216
import Mathlib

/-!
Witten zeta function vs. Riemann zeta function, https://mathoverflow.net/questions/314216
Credit: @pankajarm
This is a partial answer: it evaluates in closed form both SU(2) sums of the question for every genus g ≥ 2, and checks
A Stasinski's remark on U(1). With k = g - 1 and V = (-1)^(k+1) 2^(2k-1) π^(2k) B_(2k) / (2k)! (so V = ζ(2g - 2)):
∑_{n ≥ 1} 1 / n^(2g-2) = V and ∑_{n ≥ 1} (-1)^(n+1) / n^(2g-2) = (1 - 2 / 2^(2g-2)) V; for g = 2 these are π²/6 and
π²/12. The irreducible representations of U(1), indexed by ℤ and all of dimension 1, give a divergent sum
∑_R 1/(dim R)^(2g-2). The torsion and Verlinde-asymptotics questions and SU(N) for N ≥ 3 are not covered.
-/

namespace OMA.S_mo_314216_c2

open scoped Nat

/-- `ζ(2k)` by Euler's formula. -/
noncomputable def zetaEven (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) * bernoulli (2 * k) / (2 * k)!

theorem main :
    (∀ g : ℕ, 2 ≤ g →
      HasSum (fun n : ℕ => 1 / (n : ℝ) ^ (2 * g - 2)) (zetaEven (g - 1)) ∧
      HasSum (fun n : ℕ => (-1 : ℝ) ^ (n + 1) / (n : ℝ) ^ (2 * g - 2))
        ((1 - 2 / (2 : ℝ) ^ (2 * g - 2)) * zetaEven (g - 1))) ∧
    HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) ∧
    HasSum (fun n : ℕ => (-1 : ℝ) ^ (n + 1) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 12) ∧
    ∀ g : ℕ, ¬ Summable (fun _ : ℤ => 1 / ((1 : ℝ) ^ (2 * g - 2))) := by sorry

end OMA.S_mo_314216_c2
