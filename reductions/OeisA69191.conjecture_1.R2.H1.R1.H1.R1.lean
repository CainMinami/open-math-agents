import OMAReductions.R_OeisA69191_conjecture_1_R2_H1_R1
import Mathlib

/-!
# A principal minor criterion for the even prime matrix

Alternating signs turn negation into a change of the first diagonal
entry. Expanding along that row gives a characteristic polynomial
identity over the rationals. Once the full and deleted matrices have
coprime characteristic polynomials, a prime larger than the absolute
resultant provides a modular certificate.
-/
namespace OMA.R_OeisA69191_conjecture_1_R2_H1_R1_H1_R1

open Matrix Polynomial OeisA69191

def H1 : Prop :=
  ∀ n : ℕ,
    let A := primeMatrix ℚ (n+1)
    (-A).charpoly = A.charpoly + 2 * (A.submatrix Fin.succ Fin.succ).charpoly

def H2 : Prop :=
  ∀ n : ℕ, IsCoprime (primeMatrix ℚ n).charpoly (-(primeMatrix ℚ n)).charpoly →
    ∃ p : ℕ, n < p ∧ p.Prime ∧
      IsCoprime (primeMatrix (ZMod p) n).charpoly (-(primeMatrix (ZMod p) n)).charpoly

def H3 : Prop :=
  ∀ n : ℕ, 24 ≤ n+1 → Even (n+1) →
    let A := primeMatrix ℚ (n+1)
    IsCoprime A.charpoly (A.submatrix Fin.succ Fin.succ).charpoly

theorem main : H1 → H2 → H3 → OMA.R_OeisA69191_conjecture_1_R2_H1_R1.H1 := by
  intro h₁ h₂ h₃ m hm
  unfold H1 at h₁
  have aux (n : ℕ) (hn : 24 ≤ n) (he : Even n) :
      IsCoprime (primeMatrix ℚ n).charpoly (-(primeMatrix ℚ n)).charpoly := by
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨u,v,h⟩ := h₃ n hn he
      rw [h₁ n]
      refine ⟨u - C (1/2) * v, C (1/2) * v, ?_⟩
      have hhalf : (2 : ℚ[X]) * C (1/2) = 1 := by
        rw [← map_ofNat C 2, ← map_mul]
        norm_num
      calc
        _ = u * (primeMatrix ℚ (n+1)).charpoly +
            (2 * C (1/2)) * v * ((primeMatrix ℚ (n+1)).submatrix Fin.succ Fin.succ).charpoly := by ring
        _ = 1 := by rw [hhalf, one_mul]; exact h
  obtain ⟨p,hp,hpr,hc⟩ := h₂ (2*m) (aux (2*m) hm ⟨m, by omega⟩)
  refine ⟨p,hp,hpr,?_⟩
  change IsCoprime (primeMatrix (ZMod p) (2*m)).charpoly
    ((primeMatrix (ZMod p) (2*m)).charpoly.comp (-X))
  rw [OMA.R_OeisA69191_conjecture_1_R2_H1_R1.reflected_charpoly,
    pow_mul, neg_one_sq, one_pow, one_mul]
  exact hc

end OMA.R_OeisA69191_conjecture_1_R2_H1_R1_H1_R1
