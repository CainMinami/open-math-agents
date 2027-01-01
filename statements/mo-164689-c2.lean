-- corrects: mo-164689
import Mathlib

/-!
# Why believe Elliott–Halberstam?
Following the answer at https://mathoverflow.net/questions/164689, formalize
the implication from modified Montgomery to Elliott–Halberstam (theta version).
In the character expansion, averaging φ(q) fluctuations of size √x with
random phases suggests √(x/φ(q)), rather than the triangle bound √x.
Montgomery models this square-root cancellation up to small powers.
Uniformity over all selectors a(q) takes the worst reduced class separately
for each modulus. The cutoff N can in particular be the floor of x^(1-ε).
-/

namespace OMA.S_mo_164689_c2

noncomputable def err (x : ℝ) (q a : ℕ) : ℝ :=
  |(∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter
    (fun p => p.Prime ∧ p % q = a % q), Real.log p) - x / Nat.totient q|

def Montgomery : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
    ∀ (x : ℝ) (q a : ℕ), 0 < q → Nat.Coprime a q → (q : ℝ) ^ (1 + δ) < x →
      err x q a ≤ C * x ^ (1/2 + δ) * (q : ℝ) ^ (-1/2 + δ)

theorem main : Montgomery →
    ∀ ε A : ℝ, 0 < ε → ε < 1 → 0 < A →
    ∀ᶠ x : ℝ in Filter.atTop, ∀ N : ℕ, (N : ℝ) ≤ x ^ (1 - ε) →
      ∀ a : ℕ → ℕ, (∀ q ∈ Finset.Icc 1 N, Nat.Coprime (a q) q) →
        (∑ q ∈ Finset.Icc 1 N, err x q (a q)) ≤ x / (Real.log x) ^ A := by
  sorry

end OMA.S_mo_164689_c2
