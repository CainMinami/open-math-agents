-- corrects: mo-403787
import Mathlib

/-!
# Degree and polynomial parametrization of SO(n)
https://mathoverflow.net/questions/403787

For the warm-up we use the explicit lattice-path formula of Brandt, Bruce,
Brysiewicz, Krone and Robeva, The Degree of SO(n,C), Theorem 4.2, as the
expression for the complex affine degree. The geometric formula itself is
external. We bound its growth by 2^Θ(n²).

Reflect the horizontal coordinate so paths go left and up from (r,0) to
(0,r). The two halves, read inwards from their respective endpoints, have
vertices (r-s+h,h) and (h,r-s+h) at step s, where h is the corresponding
height. The halves meet on the diagonal. On a fixed diagonal x-y = ±d,
the outer path must have strictly larger height. This is exactly disjointness
since paths cannot reverse their order without meeting.
-/
namespace OMA.S_mo_403787_c2

def radius (n : ℕ) (i : Fin (n / 2)) := n - 2 * (i.val + 1)

abbrev Heights (n : ℕ) := Fin (n / 2) → Bool → ℕ → ℕ

def Paths (n : ℕ) := {h : Heights n //
  (∀ i b, h i b 0 = 0) ∧
  (∀ i b s, h i b (s+1) = h i b s ∨ h i b (s+1) = h i b s + 1) ∧
  (∀ i b s, radius n i ≤ s → h i b s = h i b (radius n i)) ∧
  (∀ i, h i false (radius n i) = h i true (radius n i)) ∧
  (∀ i j, i < j → ∀ b d, d ≤ radius n j →
    h j b (radius n j - d) < h i b (radius n i - d))}

noncomputable def soDegree (n : ℕ) := 2^(n-1) * Nat.card (Paths n)

/-- Coordinate degree at most D, with surjectivity on geometric points.
The defining equations on K-points are polynomial identities since K is infinite. -/
def CanParametrize (K : Type) [Field K] [CharZero K] (n D : ℕ) : Prop :=
  ∃ (m : ℕ) (p : Matrix (Fin n) (Fin n) (MvPolynomial (Fin m) K)),
    (∀ i j, (p i j).totalDegree ≤ D) ∧
    (∀ x : Fin m → K, let A := p.map (MvPolynomial.eval x)
                      A.transpose * A = 1 ∧ A.det = 1) ∧
    (∀ A : Matrix (Fin n) (Fin n) (AlgebraicClosure K),
      A.transpose * A = 1 → A.det = 1 →
      ∃ x : Fin m → AlgebraicClosure K,
        p.map (MvPolynomial.eval₂ (algebraMap K (AlgebraicClosure K)) x) = A)

/-- Explicit quadratic bounds on log₂ degree. In the generality of the
question even a finite parametrization degree cannot be guaranteed over
a fixed characteristic-zero field, in any matrix size at least two. -/
theorem main :
    (∀ n : ℕ, 2^(n-1 + (n/4)*(n/8)) ≤ soDegree n ∧
      soDegree n ≤ 2^(n-1 + (n/2)*2*n)) ∧
    (∃ (K : Type) (_ : Field K) (_ : CharZero K),
      ∀ n : ℕ, 2 ≤ n → ∀ D : ℕ, ¬ CanParametrize K n D) := by
  sorry

end OMA.S_mo_403787_c2
