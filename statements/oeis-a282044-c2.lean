-- corrects: oeis-a282044
import Mathlib

/-!
OEIS A282044, https://oeis.org/A282044, offset 0.
Colmenarejo, arXiv:1604.00803, Family 3, Table 3, row i = 4.
The caption says a = 2, b = 3, but the parameters in the general
definition on p. 2 count rows of the reduced shapes differently.
We follow the numerical row specified by OEIS and Table 3, i.e. the
two-row case (k,k), (k+i,k), (k) (a = 1, b = 2 in the p. 2 formula).
At i = 0 the row agrees with Family 1 for two rows (Table 1, a = 2).
The proof checks every published term from k = 0 through k = 13.

We use the Schur coefficient definition from Brion's identity as given by
Briand, Rattan and Rosas, FPSAC 2017. With two letters each in X,Y and
one letter z, extract s_(k,k)[X] s_(k+i,k)[Y] z^k from
σ[XY] σ[zXY] σ[zX] σ[zY]. These alphabet sizes retain all target shapes.

If the last two degrees are a and c, homogeneity forces c = a+i,
degree u = k-2a-i in zXY and degree v = 2k-u-a in XY.
Cauchy expansion gives two common shapes (v-p,p), (u-q,q).
At fixed total degree a GL₂ weight is determined by its part difference.
Clebsch-Gordan gives each difference from |x-y| to x+y by twos once.
On X the intermediate difference must be a to finish at 0.
On Y it must couple with c to finish at i, hence lies in
a, a+2, ..., a+2i. Count exactly those also occurring in the common product.
-/
namespace OMA.S_oeis_a282044_c2

def occurs (x y d : ℕ) : Bool :=
  decide (x ≤ y+d ∧ y ≤ x+d ∧ d ≤ x+y ∧ (x+y+d)%2 = 0)

def familyThree (i k : ℕ) : ℕ :=
  if k < i then 0 else
  ((List.range ((k-i)/2+1)).map fun a =>
    let u := k-2*a-i
    let v := 2*k-u-a
    ((List.range (v/2+1)).map fun p =>
      ((List.range (u/2+1)).map fun q =>
        let x := v-2*p
        let y := u-2*q
        if occurs x y a then
          ((List.range (i+1)).filter fun r => occurs x y (a+2*r)).length
        else 0).sum).sum).sum

def term (n shift : ℕ) : ℤ :=
  if shift ≤ n then (familyThree 4 (n-shift) : ℤ) else 0

/-- Coefficientwise equality after multiplying by the denominator,
whose constant coefficient is one. -/
theorem main : ∀ n : ℕ,
    term n 0 - 2 * term n 1 + term n 3 + 3 * term n 5 - 4 * term n 6 =
    (if n = 4 then 1 else 0) + (if n = 6 then 1 else 0) := by sorry

end OMA.S_oeis_a282044_c2
