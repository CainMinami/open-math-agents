-- corrects: mo-44410
import Mathlib

/-!
Reverse mathematics strength of identically zero polynomials are the zero polynomial,
https://mathoverflow.net/questions/44410
Credit: @pankajarm
Background result: the content of izizp in ordinary mathematics, made sharp. For a field F:
(1) every polynomial of degree at most n that vanishes on all of F is zero exactly when F has more than n elements;
(2) izizp holds for F exactly when F is infinite, and exactly when every nonzero polynomial over F has only
finitely many roots and F is infinite;
(3) the coefficients can be computed: for n + 1 distinct points x_i there are field elements w(m,i), depending only
on the points, with c_m = sum_i w(m,i) p(x_i) for every polynomial p = sum c_m x^m of degree at most n. This is
the purely computational argument from darij grinberg's comments (Vandermonde, Lagrange interpolation);
(4) if F is finite with q elements, the polynomials vanishing on F are exactly the multiples of X^q - X.
The reverse mathematics questions themselves, provability in RCA0* and equivalence with RCA0, are not covered.
-/

namespace OMA.S_mo_44410_c2

open Polynomial

theorem main : ∀ (F : Type) [Field F],
    (∀ n : ℕ, (∀ p : F[X], p.natDegree ≤ n → (∀ x, p.eval x = 0) → p = 0) ↔
      (n : Cardinal) < Cardinal.mk F) ∧
    ((∀ p : F[X], (∀ x, p.eval x = 0) → p = 0) ↔ Infinite F) ∧
    ((∀ p : F[X], (∀ x, p.eval x = 0) → p = 0) ↔
      Infinite F ∧ ∀ p : F[X], p ≠ 0 → {x | p.eval x = 0}.Finite) ∧
    (∀ (n : ℕ) (x : Fin (n + 1) → F), Function.Injective x →
      ∃ w : Fin (n + 1) → Fin (n + 1) → F, ∀ c : Fin (n + 1) → F, ∀ m,
        c m = ∑ i, w m i * ∑ k, c k * x i ^ (k : ℕ)) ∧
    (∀ [Fintype F] (p : F[X]),
      (∀ x, p.eval x = 0) ↔ X ^ Fintype.card F - X ∣ p) := by sorry

end OMA.S_mo_44410_c2
