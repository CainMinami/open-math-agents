-- corrects: mo-401426
import Mathlib

/-!
MathOverflow 401426. The product kernel averaged over uniform subsets is a
U-statistic. Newton's recursion uses raw empirical moments with replacement.
Real-rootedness here is unconditional. The adjacent test instead measures
dispersion of the order index on a window of three consecutive coefficients,
after removing alternating signs. The weights may be signed for general data.
For nonnegative weights of positive total this is a probability law on 0,1,2.
The comparison variance is that of two independent Bernoulli trials with
success probability equal to half the mean. The identity also covers equality.
-/

namespace OMA.S_mo_401426_c2
open Polynomial
noncomputable section

def deletedProductSum {n : ℕ} (x : Fin n → ℝ) : ℝ[X] :=
  ∑ i : Fin n, ∏ j ∈ Finset.univ.erase i, (X - C (x j))

def productMean {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  (∑ s ∈ Finset.univ.powersetCard k, ∏ j ∈ s, x j) / n.choose k

def moment {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  (∑ j, x j ^ k) / n

def mass {n : ℕ} (x : Fin n → ℝ) (i : ℕ) : ℝ :=
  (i + 1 : ℝ) * (n.choose (n - (i+1)) * productMean x (n - (i+1)))

def windowMean (a b c : ℝ) := (b + 2*c) / (a+b+c)

def windowVar (a b c : ℝ) :=
  let m := windowMean a b c
  (a * (0-m)^2 + b * (1-m)^2 + c * (2-m)^2) / (a+b+c)

theorem main : ∀ (n : ℕ) (x : Fin n → ℝ), 0 < n →
    let P := deletedProductSum x
    let u := fun k => (n.choose k : ℝ) * productMean x k
    P.natDegree = n - 1 ∧ P.Splits ∧
    (∀ i : ℕ, i < n → P.coeff i = (-1)^ (n - (i+1)) * mass x i) ∧
    (∀ k : ℕ, 0 < k → k ≤ n →
      (k : ℝ) * u k = (-1 : ℝ)^(k+1) *
        ∑ a ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun a => a.1 < k),
          (-1 : ℝ)^a.1 * u a.1 * (n * moment x a.2)) ∧
    (∀ i : ℕ, i + 2 < n →
      let a := mass x i
      let b := mass x (i+1)
      let c := mass x (i+2)
      let t := a+b+c
      let m := windowMean a b c
      let v := windowVar a b c
      let d := P.coeff (i+1)^2 - 4 * P.coeff i * P.coeff (i+2)
      d = b^2 - 4*a*c ∧
      ((∀ j, 0 ≤ x j) → 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) ∧
      (t ≠ 0 → d = 2*t^2 * (m*(1-m/2) - v) ∧
        (0 ≤ d ↔ v ≤ m*(1-m/2)) ∧ (d = 0 ↔ v = m*(1-m/2)))) := by
  sorry

end
end OMA.S_mo_401426_c2
