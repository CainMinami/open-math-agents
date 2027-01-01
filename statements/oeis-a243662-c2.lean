-- corrects: oeis-a243662
import Mathlib

/-!
OEIS A243662 (https://oeis.org/A243662). The outer variable is x,
and polynomial coefficients use y. We revert x / ((1+x+xy)(1+x)^2).
-/
namespace OMA.S_oeis_a243662_c2
open PowerSeries
noncomputable section

def phi : PowerSeries (Polynomial ℚ) :=
  (1 + X + X * C Polynomial.X) * (1 + X)^2

def g : PowerSeries (Polynomial ℚ) := X * invOfUnit phi 1

def F := substInvOfIsUnit g (by
  unfold g
  rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, constantCoeff_invOfUnit]
  simp)

def T (n k : ℕ) : ℚ := (coeff n F).coeff (k - 1)

/-- A001764(n) = binomial(3*n,n)/(2*n+1). -/
def A001764 (n : ℕ) : ℚ := ((3 * n).choose n : ℚ) / (2 * n + 1)

/-- Narayana numbers A001263(n,k) = C(n-1,k-1)*C(n,k-1)/k. -/
def A001263 (n k : ℕ) : ℚ := ((n - 1).choose (k - 1) : ℚ) * (n.choose (k - 1) : ℚ) / k

/-- The conjectured formula, both equalities, for 1 ≤ k ≤ n. -/
theorem main : ∀ n k : ℕ, 1 ≤ k → k ≤ n →
    T n k = ((3 * n + 1).choose n : ℚ) * (n.choose (k - 1) : ℚ) * ((n - 1).choose (k - 1) : ℚ)
        / (((3 * n).choose (k - 1) : ℚ) * (3 * n + 1)) ∧
      ((3 * n + 1).choose n : ℚ) * (n.choose (k - 1) : ℚ) * ((n - 1).choose (k - 1) : ℚ)
          / (((3 * n).choose (k - 1) : ℚ) * (3 * n + 1))
        = A001764 n * A001263 n k * k / ((3 * n).choose (k - 1) : ℚ) := by
  sorry

end
end OMA.S_oeis_a243662_c2
