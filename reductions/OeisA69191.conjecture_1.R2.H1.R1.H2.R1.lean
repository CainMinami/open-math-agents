import OMAReductions.R_OeisA69191_conjecture_1_R2_H1_R1
import Mathlib

/-!
# Removing the forced root in odd dimension

Deleting the loop at the first vertex gives a bipartite matrix of odd order.
Its characteristic polynomial vanishes at zero. Splitting off this factor
leaves a nonsingularity test for the principal minor and a coprimality test
for two polynomials of even degree. A nonzero resultant then works for
every sufficiently large prime.
-/
namespace OMA.R_OeisA69191_conjecture_1_R2_H1_R1_H2_R1

open Matrix Polynomial OeisA69191

def H1 : Prop :=
  ∀ m : ℕ,
    let A := primeMatrix ℚ (2*m+1)
    let B := A - Matrix.single 0 0 1
    let T := A.submatrix Fin.succ Fin.succ
    A.charpoly = B.charpoly - T.charpoly ∧
      (-A).charpoly = B.charpoly + T.charpoly ∧ B.charpoly.coeff 0 = 0

def H2 : Prop :=
  ∀ n : ℕ, IsCoprime (primeMatrix ℚ n).charpoly (-(primeMatrix ℚ n)).charpoly →
    ∃ N : ℕ, ∀ p : ℕ, N < p → p.Prime →
      IsCoprime (primeMatrix (ZMod p) n).charpoly (-(primeMatrix (ZMod p) n)).charpoly

def H3 : Prop :=
  ∀ m : ℕ, 24 ≤ 2*m+1 →
    let A := primeMatrix ℚ (2*m+1)
    let B := A - Matrix.single 0 0 1
    let T := A.submatrix Fin.succ Fin.succ
    T.charpoly.coeff 0 ≠ 0 ∧ IsCoprime B.charpoly.divX T.charpoly

theorem main : H1 → H2 → H3 → OMA.R_OeisA69191_conjecture_1_R2_H1_R1.H2 := by
  intro h₁ h₂ h₃ m hm
  let A := primeMatrix ℚ (2*m+1)
  let B := A - Matrix.single 0 0 1
  let T := A.submatrix Fin.succ Fin.succ
  obtain ⟨ha,hb,h0⟩ := h₁ m
  obtain ⟨ht,hq⟩ := h₃ m hm
  have hx : IsCoprime (X : ℚ[X]) T.charpoly := by
    let t := T.charpoly.coeff 0
    have ht' : t ≠ 0 := ht
    refine ⟨-C t⁻¹ * T.charpoly.divX, C t⁻¹, ?_⟩
    calc
      _ = C t⁻¹ * (T.charpoly - (T.charpoly.divX * X)) := by ring
      _ = C t⁻¹ * C t := by
        congr 1
        exact sub_eq_iff_eq_add'.mpr (divX_mul_X_add T.charpoly).symm
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ ht', map_one]
  have hc : IsCoprime B.charpoly T.charpoly := by
    have he := X_mul_divX_add B.charpoly
    rw [show B.charpoly.coeff 0 = 0 from h0, map_zero, add_zero] at he
    rw [← he]
    exact hx.mul_left hq
  have hp : IsCoprime A.charpoly (-A).charpoly := by
    obtain ⟨u,v,hu⟩ := hc
    change A.charpoly = B.charpoly - T.charpoly at ha
    change (-A).charpoly = B.charpoly + T.charpoly at hb
    rw [ha,hb]
    refine ⟨C (1/2) * (u-v), C (1/2) * (u+v), ?_⟩
    have hhalf : (2 : ℚ[X]) * C (1/2) = 1 := by
      rw [← map_ofNat C 2, ← map_mul]
      norm_num
    calc
      _ = 2 * C (1/2) * (u * B.charpoly + v * T.charpoly) := by ring
      _ = 1 := by rw [hhalf,hu,one_mul]
  obtain ⟨N,hN⟩ := h₂ (2*m+1) hp
  obtain ⟨p,hp',hpr⟩ := Nat.exists_infinite_primes (N+2*m+2)
  refine ⟨p,by omega,hpr,?_⟩
  change IsCoprime (primeMatrix (ZMod p) (2*m+1)).charpoly
    ((primeMatrix (ZMod p) (2*m+1)).charpoly.comp (-X))
  rw [OMA.R_OeisA69191_conjecture_1_R2_H1_R1.reflected_charpoly,
    pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]
  obtain ⟨u,v,h⟩ := hN p (by omega) hpr
  exact ⟨u,-v, by rw [neg_mul_neg]; exact h⟩

end OMA.R_OeisA69191_conjecture_1_R2_H1_R1_H2_R1
