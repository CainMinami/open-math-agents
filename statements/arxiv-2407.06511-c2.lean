-- corrects: arxiv-2407.06511
import Mathlib

/-!
Harmonics and graded Ehrhart theory, https://arxiv.org/abs/2407.06511, Victor Reiner, Brendon Rhoades
The question (Conjecture 1.1): for a lattice polytope `P ⊂ ℝⁿ`, the `q`-Ehrhart series `E_P(t,q) = ∑_m i_P(m;q) t^m`, with
`i_P(m;q)` the Hilbert series of the orbit harmonics ring `R(ℤⁿ ∩ mP)`, is a rational function with denominator a product of
factors `1 - q^a t^b`.
Partial answer: for the standard simplex `P = conv(0, e₁, ..., eₙ)`, every `n`: `i_P(m;q) = ∑_(d ≤ m) C(n+d-1, d) q^d`, and
`E_P(t,q) · (1 - t)(1 - q t)ⁿ = 1`, that is `E_P(t,q) = 1 / ((1 - t)(1 - q t)ⁿ)`.
This is a special case of Corollary 3.17 of the paper (antiblocking polytopes). The conjecture for general lattice polytopes, the
series of interior points and the reciprocity law are not covered.
Model: the degree `d` part of `R(Z)`, `Z` finite, is measured by its dimension `h(d) - h(d-1)`, where `h(d)` is the dimension of the
space of functions on `Z` given by real polynomials of degree at most `d` (a standard fact, used here as definition); series are formal
power series in `t` over `ℤ⟦q⟧`.
The parent statement only treated products of harmonics of point sets.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2407_06511_c2

open scoped Pointwise
open MvPolynomial

/-- The lattice points of the dilate `m P`. -/
def latticePoints {n : ℕ} (P : Set (Fin n → ℝ)) (m : ℕ) : Set (Fin n → ℝ) := {x | x ∈ (m : ℝ) • P ∧ ∀ i, ∃ k : ℤ, x i = k}

/-- Restriction of polynomials to functions on `Z`. -/
noncomputable def res {n : ℕ} (Z : Set (Fin n → ℝ)) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] (Z → ℝ) :=
  LinearMap.pi fun z => (aeval z.1 : MvPolynomial (Fin n) ℝ →ₐ[ℝ] ℝ).toLinearMap

/-- The dimension of the space of functions on `Z` given by polynomials of degree at most `d`. -/
noncomputable def h {n : ℕ} (Z : Set (Fin n → ℝ)) (d : ℕ) : ℕ :=
  Module.finrank ℝ ((restrictTotalDegree (Fin n) ℝ d).map (res Z))

/-- The Hilbert function of the orbit harmonics ring `R(Z)`. -/
noncomputable def hilb {n : ℕ} (Z : Set (Fin n → ℝ)) : ℕ → ℤ
  | 0 => h Z 0
  | d + 1 => h Z (d + 1) - h Z d

/-- The `q`-Ehrhart series; the inner variable is `q`, the outer one is `t`. -/
noncomputable def qEhrhart {n : ℕ} (P : Set (Fin n → ℝ)) : PowerSeries (PowerSeries ℤ) :=
  PowerSeries.mk fun m => PowerSeries.mk fun d => hilb (latticePoints P m) d

/-- The standard simplex with vertices `0, e₁, ..., eₙ`. -/
def simplex (n : ℕ) : Set (Fin n → ℝ) := convexHull ℝ (insert 0 (Set.range fun i => Pi.single i 1))

theorem main : ∀ n : ℕ,
    (∀ m d : ℕ, hilb (latticePoints (simplex n) m) d = if d ≤ m then ((n + d - 1).choose d : ℤ) else 0) ∧
    qEhrhart (simplex n) * ((1 - PowerSeries.X) * (1 - PowerSeries.C PowerSeries.X * PowerSeries.X) ^ n) = 1 := by sorry

end OMA.S_arxiv_2407_06511_c2
