-- corrects: oeis-a132089
import Mathlib

/-!
A132089, https://oeis.org/A132089. We retain both conjectures and
strengthen the column identity to a recurrence for all row polynomials.
The leading block through row n suffices for every power since the
triangle is lower triangular. A005418 is indexed from 1, with the
two powers combined over a common denominator to include row zero.
-/
namespace OMA.S_oeis_a132089_c2

/-- Losanitsch's triangle, using the binomial formula of A034851. -/
def L (n k : ℕ) : ℚ :=
  ((n.choose k : ℚ) + ((n % 2).choose (k % 2) : ℚ) * (n / 2).choose (k / 2)) / 2

def block (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℚ :=
  Matrix.of fun i j => L i.val j.val

def row (m n : ℕ) (x : ℚ) : ℚ :=
  ∑ j : Fin (n+1), (block n ^ m) (Fin.last n) j * x ^ j.val

def A005418 (r : ℕ) : ℚ := (2^(r-1) + 2^(r/2)) / 2

theorem main :
    (∀ n, (block n ^ 2) (Fin.last n) 0 = ∑ k ∈ Finset.range (n+1), L n k) ∧
    (∀ n, ∑ k ∈ Finset.range (n+1), L n k = A005418 (n+1)) ∧
    (∀ m n : ℕ, (block n ^ (m+1)) (Fin.last n) 0 =
      ∑ j : Fin (n+1), (block n ^ m) (Fin.last n) j) ∧
    (∀ (m n : ℕ) (x : ℚ), row (m+1) n x =
      ∑ j : Fin (n+1), (block n ^ m) (Fin.last n) j *
        (((x+1)^j.val + (x^2+1)^(j.val/2) * (x+1)^(j.val%2)) / 2)) := by sorry

end OMA.S_oeis_a132089_c2
