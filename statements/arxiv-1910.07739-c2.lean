-- corrects: arxiv-1910.07739
import Mathlib

/-!
# Structural properties of the λ-invariant formula for p-power order characters over ℚ

Source: https://arxiv.org/abs/1910.07739
Rob de Jeu and Xavier-François Roblot, *Conjectures, consequences, and numerical experiments
for p-adic Artin L-functions*, Section 7 (Numerical study of λ-invariants).
Credit: @pankajarm, @yhay81

The parent statement `arxiv-1910.07739` only evaluated `lambdaFormula` at three concrete
conductors (`3247`, `2917`, `3855`). This corrected edition states general structural
identities for `lambdaFormula p f` over all primes `p` and conductors `f`:
1. coprime additivity: for positive coprime `f₁, f₂`,
   `lambdaFormula p (f₁ * f₂) + 1 = (lambdaFormula p f₁ + 1) + (lambdaFormula p f₂ + 1)`;
2. prime-power invariance: for any prime `l` and `k ≥ 1`,
   `lambdaFormula p (l ^ k) = lambdaFormula p l`;
3. exact odd-prime conductor formula: for any odd prime `p` and prime `l ≡ 1 (mod p)`,
   `lambdaFormula p l = (p : ℤ) ^ (padicValNat p (l - 1) - 1) - 1`;
4. Fermat-prime formula for `p = 2`: for any `m ≥ 1` with `l = 2 ^ (2 ^ m) + 1` prime,
   `lambdaFormula 2 l = (2 : ℤ) ^ (2 ^ m - 2) - 1`.

Not covered: the Iwasawa-theoretic proof of Sinnott's Riemann-Hurwitz formula itself and
numerical experiments for general base fields `k ≠ ℚ`.
-/

namespace OMA.S_arxiv_1910_07739_c2

/-- The projection `x ↦ ⟨x⟩` onto `1 + q ℤ_p`, for an integer `x ≡ 1 (mod p)`. -/
def angle (p : ℕ) (x : ℤ) : ℤ := if p = 2 ∧ x % 4 ≠ 1 then -x else x

/-- `q = p` for odd `p`, `q = 4` for `p = 2`. -/
def qOf (p : ℕ) : ℤ := if p = 2 then 4 else p

/-- The exponent `a_l = v_p((⟨l⟩ - 1) / q)`. -/
def aExp (p l : ℕ) : ℕ := padicValInt p ((angle p l - 1) / qOf p)

/-- Right-hand side of the Section 7 λ-invariant formula for `k = ℚ`, with `λ(1_ℚ) = -1`. -/
def lambdaFormula (p f : ℕ) : ℤ :=
  -1 + ∑ l ∈ f.primeFactors.filter (fun l => l % p = 1), (p : ℤ) ^ aExp p l

theorem main :
    (∀ p f₁ f₂ : ℕ, 0 < f₁ → 0 < f₂ → Nat.Coprime f₁ f₂ →
      lambdaFormula p (f₁ * f₂) + 1 = (lambdaFormula p f₁ + 1) + (lambdaFormula p f₂ + 1)) ∧
    (∀ p l k : ℕ, l.Prime → 1 ≤ k →
      lambdaFormula p (l ^ k) = lambdaFormula p l) ∧
    (∀ p l : ℕ, p.Prime → p ≠ 2 → l.Prime → l % p = 1 →
      lambdaFormula p l = (p : ℤ) ^ (padicValNat p (l - 1) - 1) - 1) ∧
    (∀ m : ℕ, 1 ≤ m → (2 ^ (2 ^ m) + 1).Prime →
      lambdaFormula 2 (2 ^ (2 ^ m) + 1) = (2 : ℤ) ^ (2 ^ m - 2) - 1) := by
  sorry

end OMA.S_arxiv_1910_07739_c2
