-- corrects: mo-303514
import Mathlib

/-!
A q-difference analogue of Zhi-Wei Sun's identity, MathOverflow 303514.

Write X for the independent parameter [x]q. At X = [n]q the series P with
coefficients G is the finite product of (1 + q^j t) for 0 ≤ j < n,
so G is the Gaussian binomial times q^(k choose 2). The coefficient F
adjoins r ordinary factors (1+t). The ballot recurrence D weights each
step out of height zero by [2]q. The two sums extract coefficients of
P(t)/(1+[2]q t) and P(qt)/((1+[2]q t)(1+q[2]q t)), respectively.
Newton expansion extends the two integer shifts to arbitrary complex arguments.
The last conjuncts recover the classical generalized binomials at q = 1.
-/
namespace OMA.S_mo_303514_c2

noncomputable def bracket (q : ℂ) (n : ℕ) : ℂ := ∑ j ∈ Finset.range n, q ^ j

noncomputable def G (q X : ℂ) : ℕ → ℂ
  | 0 => 1
  | k+1 => (X - bracket q k) * G q X k / bracket q (k+1)

noncomputable def F (q X : ℂ) : ℕ → ℕ → ℂ
  | 0, k => G q X k
  | _+1, 0 => 1
  | r+1, k+1 => F q X r (k+1) + F q X r k

noncomputable def D (q : ℂ) : ℕ → ℕ → ℂ
  | 0, _ => 1
  | i+1, y => (1+q) * D q i 1 + ∑ j ∈ Finset.range y, D q i (j+2)

noncomputable def B (q X : ℂ) (m : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (m+1), (-((1+q)^2))^i * q^(m-i) * F q X i (m-i)

open Polynomial

noncomputable def binPoly : ℕ → Polynomial ℂ
  | 0 => 1
  | k+1 => (Polynomial.X - C (k : ℂ)) * binPoly k * C (((k : ℂ)+1)⁻¹)

noncomputable def newton (a : ℕ → ℂ) (k : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (k+1), binPoly j * C (a j)

noncomputable def FP (q X : ℂ) (k : ℕ) : Polynomial ℂ :=
  newton (fun j => G q X (k-j)) k

noncomputable def DP (q : ℂ) (i : ℕ) : Polynomial ℂ :=
  newton (fun j => D q (i-j) (2*j)) i

noncomputable def sunSum (q X Y : ℂ) (m : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (m+1), (-1 : ℂ)^i * (DP q i).eval Y *
    (FP q X (m-i)).eval (Y+i)

theorem main :
    (∀ q X : ℂ, (∀ k : ℕ, bracket q (k+1) ≠ 0) → ∀ (Y : ℂ) (m : ℕ),
      (X + q * bracket q m + q^(m+1)) * sunSum q X Y m - q * B q X m =
        (X - bracket q m) * G q X m) ∧
    (∀ k, bracket 1 k = (k : ℂ)) ∧
    (∀ x k : ℕ, G 1 x k = (x.choose k : ℂ)) ∧
    (∀ (x : ℂ) (r k : ℕ), F 1 x r k = G 1 (x+r) k) ∧
    (∀ (x r : ℂ) (k : ℕ), (FP 1 x k).eval r = G 1 (x+r) k) ∧
    (∀ (i : ℕ) (y : ℂ), (DP 1 i).eval y = G 1 (y+2*i) i) := by sorry

end OMA.S_mo_303514_c2
