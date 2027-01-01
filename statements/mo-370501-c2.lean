-- corrects: mo-370501
import Mathlib

/-!
MathOverflow 370501. Formal reversion at the pole approached from s > 1.
With x = s - 1 and t = 1/(ζ(s) - γ₀), we have t = x/D(x),
where D(x) = 1 + x (regular(1+x) - γ₀). Thus the inverse shift Q
satisfies Q = t D(Q). The quadratic term in the proposed expansion
must vanish. The table computes [t^n] Q^k one row at a time.
-/

namespace OMA.S_mo_370501_c2
open PowerSeries
open scoped PowerSeries
noncomputable section

def regular (s : ℂ) : ℂ :=
  if s = 1 then Real.eulerMascheroniConstant else riemannZeta s - 1 / (s - 1)

def stieltjes (n : ℕ) : ℂ := (-1 : ℂ)^n * iteratedDeriv n regular 1

def weight : ℕ → MvPolynomial ℕ ℚ
  | 0 => 1
  | 1 => 0
  | n + 2 => MvPolynomial.C ((-1 : ℚ)^(n+1) / (n+1).factorial) * MvPolynomial.X (n+1)

def row : ℕ → ℕ → MvPolynomial ℕ ℚ
  | 0, k => if k = 0 then 1 else 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => ∑ j ∈ Finset.range (n+1), weight j * row n (j+k)

def f (n : ℕ) : MvPolynomial ℕ ℚ :=
  MvPolynomial.C ((-1 : ℚ)^n * n.factorial) * row (n+1) 1

def D : ℂ⟦X⟧ := PowerSeries.mk fun j => MvPolynomial.aeval stieltjes (weight j)

def reciprocal : ℂ⟦X⟧ := X * D⁻¹

theorem main : AnalyticAt ℂ regular 1 ∧
    (∀ n : ℕ, coeff (n+2) D = iteratedDeriv (n+1) regular 1 / (n+1).factorial) ∧
    ∃ Q : ℂ⟦X⟧, reciprocal.subst Q = X ∧ Q.subst reciprocal = X ∧
      coeff 0 Q = 0 ∧
      (∀ n k : ℕ, coeff n (Q^k) = MvPolynomial.aeval stieltjes (row n k)) ∧
      ∀ n : ℕ, coeff (n+1) Q =
        (-1 : ℂ)^n * MvPolynomial.aeval stieltjes (f n) / n.factorial := by sorry

end
end OMA.S_mo_370501_c2
