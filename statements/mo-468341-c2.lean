-- corrects: mo-468341
import Mathlib

/-!
# General rank U(n) × U(m) two-particle exterior character decomposition

Source: https://mathoverflow.net/questions/468341
Credit: @Kay0k1, @yhay81

The parent statement `mo-468341` only stated the 4-variable `n = m = 2` special case
`(au)(av) + ... + (bu)(bv) = (a^2 + ab + b^2)(uv) + (ab)(u^2 + uv + v^2)`, proved in
2 lines by `ring`.

This corrected edition states the general `U(n) × U(m)` degree-2 dual Cauchy identity
over any commutative ring `R` and arbitrary ranks `n, m : ℕ`:
1. `e_2(x ⊗ y) = h_2(x) * e_2(y) + e_2(x) * h_2(y)`, decomposing `Λ^2(V_n ⊗ W_m)` as
   `Sym^2(V_n) ⊗ Λ^2(W_m) ⊕ Λ^2(V_n) ⊗ Sym^2(W_m)`;
2. the corresponding dimension identity
   `Nat.choose (n * m) 2 = Nat.choose (n + 1) 2 * Nat.choose m 2 + Nat.choose n 2 * Nat.choose (m + 1) 2`.

Not covered: the affine level-rank duality / Kac-Moody branching rules for higher degrees.
-/

namespace OMA.S_mo_468341_c2

/-- Second elementary symmetric polynomial `e_2(x) = ∑_{i < j} x_i x_j`. -/
def e2 {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) : R :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then x i * x j else 0

/-- Second complete homogeneous symmetric polynomial `h_2(x) = ∑_{i ≤ j} x_i x_j`. -/
def h2 {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) : R :=
  ∑ i : Fin n, ∑ j : Fin n, if i ≤ j then x i * x j else 0

/-- Second elementary symmetric polynomial in the `n * m` tensor-product weights `x_i y_j`. -/
def e2Prod {R : Type*} [CommRing R] {n m : ℕ} (x : Fin n → R) (y : Fin m → R) : R :=
  ∑ p : Fin n × Fin m, ∑ q : Fin n × Fin m,
    if p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) then (x p.1 * y p.2) * (x q.1 * y q.2) else 0

theorem main :
    (∀ (R : Type*) [CommRing R] (n m : ℕ) (x : Fin n → R) (y : Fin m → R),
      e2Prod x y = h2 x * e2 y + e2 x * h2 y) ∧
    (∀ n m : ℕ,
      (n * m).choose 2 = (n + 1).choose 2 * m.choose 2 + n.choose 2 * (m + 1).choose 2) := by
  sorry

end OMA.S_mo_468341_c2
