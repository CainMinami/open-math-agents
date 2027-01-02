-- corrects: mo-281036
import Mathlib

/-!
What is known about the following series?, https://mathoverflow.net/questions/281036
Credit: @pankajarm
Background result: Stopple's regrouping from the comments, with the convergence the earlier edition stated. For
Re s > 0 the series D(s) = ∑_{k ∈ ℤ², k ≠ 0} (|k| / gcd(k₁, k₂)) e^{-s|k|} converges absolutely, and it equals the
absolutely convergent sum over primitive vectors (gcd(k₁, k₂) = 1) of |k| / (e^{s|k|} - 1). Here |k| is the euclidean
norm and gcd is Int.gcd (non-negative). Analytic continuation, a functional equation, poles and zeros are not covered.
-/

namespace OMA.S_mo_281036_c2

/-- The euclidean norm `|k| = √(k₁² + k₂²)`. -/
noncomputable def absK (k : ℤ × ℤ) : ℝ := Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)

/-- The general term `(|k| / gcd(k₁, k₂)) e^{-s|k|}`. -/
noncomputable def term (s : ℂ) (k : ℤ × ℤ) : ℂ :=
  ((absK k / (Int.gcd k.1 k.2 : ℝ) : ℝ) : ℂ) * Complex.exp (-s * (absK k : ℂ))

/-- The regrouped term `|p| / (e^{s|p|} - 1)`. -/
noncomputable def primTerm (s : ℂ) (p : ℤ × ℤ) : ℂ :=
  (absK p : ℂ) / (Complex.exp (s * (absK p : ℂ)) - 1)

theorem main : ∀ s : ℂ, 0 < s.re →
    Summable (fun k : {k : ℤ × ℤ // k ≠ 0} => ‖term s k.1‖) ∧
    Summable (fun p : {p : ℤ × ℤ // Int.gcd p.1 p.2 = 1} => ‖primTerm s p.1‖) ∧
    ∑' k : {k : ℤ × ℤ // k ≠ 0}, term s k.1 = ∑' p : {p : ℤ × ℤ // Int.gcd p.1 p.2 = 1}, primTerm s p.1 := by
  sorry

end OMA.S_mo_281036_c2
