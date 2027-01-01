-- corrects: mo-286473
import Mathlib

/-!
# Characterizing n-exceptions in every degree at least four

Source https://mathoverflow.net/questions/286473

For a symmetric polynomial the coefficient of an individual monomial is the
monomial symmetric basis coefficient indexed by its sorted exponent vector.
The test uses only these input coefficients. Only exponents of weight d-1
can contribute. For n ≥ 3 it requires variation across the raised coefficients,
at least one nonzero pair (S,T), and vanishing of all two-row minors of (S,T).
The numerical form also covers one and two variables.
-/

namespace OMA.S_mo_286473_c2

open MvPolynomial

variable {n : ℕ}

noncomputable def E (f : MvPolynomial (Fin n) ℝ) :=
  ∑ j, X j * pderiv j (pderiv j f)

def A (f : MvPolynomial (Fin n) ℝ) :=
  Set.range (fun i => pderiv i f) ∪ {E f}

noncomputable def raised (f : MvPolynomial (Fin n) ℝ) (i : Fin n) (m : Fin n →₀ ℕ) : ℝ :=
  coeff (m + Finsupp.single i 1) f * ((m i : ℝ) + 1)

noncomputable def S (f : MvPolynomial (Fin n) ℝ) (m : Fin n →₀ ℕ) : ℝ :=
  ∑ i, raised f i m

noncomputable def T (f : MvPolynomial (Fin n) ℝ) (m : Fin n →₀ ℕ) : ℝ :=
  ∑ i, raised f i m * (m i : ℝ)

open Classical in
noncomputable def score (f : MvPolynomial (Fin n) ℝ) : ℕ :=
  (if ∃ i j m, raised f i m ≠ raised f j m then n - 1 else 0) +
  (if (∀ m, S f m = 0) ∧ (∀ m, T f m = 0) then 0
   else if ∀ m k, S f m * T f k = S f k * T f m then 1 else 2)

theorem main : ∀ (n d : ℕ), 0 < n → 4 ≤ d → ∀ f : MvPolynomial (Fin n) ℝ,
    f.IsHomogeneous d → f.IsSymmetric →
    (Module.finrank ℝ (Submodule.span ℝ (A f)) = n ↔ score f = n) := by
  sorry

end OMA.S_mo_286473_c2
