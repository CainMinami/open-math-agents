import OMAReductions.R_OeisA69191_conjecture_1_R2_H1_R1_H1_R1
import Mathlib

/-! Keep the resultant nonzero on reduction modulo a sufficiently large prime. -/

open Matrix Polynomial OeisA69191

private theorem transport (n : ℕ) {R : Type*} [CommRing R] (f : ℤ →+* R) :
    (primeMatrix ℤ n).map f = primeMatrix R n ∧
    (-(primeMatrix ℤ n)).map f = -(primeMatrix R n) := by
  constructor <;> ext i j <;> simp only [Matrix.map_apply, Matrix.neg_apply, primeMatrix] <;>
    split <;> simp

theorem OMA.solution : OMA.R_OeisA69191_conjecture_1_R2_H1_R1_H1_R1.H2 := by
  intro n hc
  let A := primeMatrix ℤ n
  let φ : ℤ →+* ℚ := Int.castRingHom _
  have hq : IsCoprime (A.charpoly.map φ) ((-A).charpoly.map φ) := by
    rw [← Matrix.charpoly_map, ← Matrix.charpoly_map, (transport n φ).1, (transport n φ).2]
    exact hc
  let r := A.charpoly.resultant (-A).charpoly
  have hr : r ≠ 0 := by
    have hrq := Polynomial.resultant_ne_zero _ _ hq
    rw [A.charpoly_monic.natDegree_map φ, (-A).charpoly_monic.natDegree_map φ,
      Polynomial.resultant_map_map] at hrq
    exact fun e => hrq (show φ r = 0 by rw [e, map_zero])
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (n + r.natAbs + 1)
  let _ : Fact p.Prime := ⟨hprime⟩
  refine ⟨p, by omega, hprime, ?_⟩
  let ψ : ℤ →+* ZMod p := Int.castRingHom _
  rw [← (transport n ψ).2, ← (transport n ψ).1, Matrix.charpoly_map, Matrix.charpoly_map]
  by_contra hn
  have hz : (A.charpoly.map ψ).resultant ((-A).charpoly.map ψ) = 0 :=
    Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl ((A.charpoly_monic.map ψ).ne_zero), hn⟩
  rw [A.charpoly_monic.natDegree_map ψ, (-A).charpoly_monic.natDegree_map ψ,
    Polynomial.resultant_map_map] at hz
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd r p).mp hz
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hr) (Int.natCast_dvd.mp hd)
  omega
