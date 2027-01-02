import OMAStatements.S_mo_287560_c2
import Mathlib

namespace W3fMo287560

open Polynomial Matrix OMA.S_mo_287560_c2

variable {K : Type} [CommRing K]

noncomputable def Mt (a : K) : Matrix (Fin 2) (Fin 2) K[X] := !![X, X ^ 2 + C a; 1, X]

theorem Mt_sq (a : K) : Mt a ^ 2 = (2 * X : K[X]) • Mt a + C a • (1 : Matrix (Fin 2) (Fin 2) K[X]) := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [Mt, pow_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem Mt_rec (a : K) (n : ℕ) :
    Mt a ^ (n + 2) = (2 * X : K[X]) • Mt a ^ (n + 1) + C a • Mt a ^ n := by
  rw [pow_add, Mt_sq, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, ← pow_succ]

theorem Mt_entry (a : ℤ) (n : ℕ) :
    (Mt (a : K) ^ n) 0 0 = (P a n).map (Int.castRingHom K) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [P]
    | 1, _ => simp [P, Mt]
    | (n + 2), ih =>
      rw [Mt_rec, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, ih (n + 1) (by omega),
        ih n (by omega)]
      simp [P, Polynomial.map_add, Polynomial.map_mul]

theorem frob (a : ℤ) (p : ℕ) [hp : Fact p.Prime] (h2 : p ≠ 2) :
    (Mt (a : ZMod p) ^ p) 0 0 = X ^ p := by
  set D : (ZMod p)[X] := X ^ 2 + C (a : ZMod p)
  set S : Matrix (Fin 2) (Fin 2) (ZMod p)[X] := !![0, D; 1, 0]
  have hM : Mt (a : ZMod p) = (X : (ZMod p)[X]) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)[X]) + S := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [Mt, S, D]
  have hc : Commute ((X : (ZMod p)[X]) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)[X])) S :=
    (Commute.one_left S).smul_left _
  have hS2 : S ^ 2 = D • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)[X]) := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [S, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := by
    rcases hp.out.eq_two_or_odd' with h | ⟨k, hk⟩
    · exact absurd h h2
    · exact ⟨k, hk⟩
  have hSp : S ^ p = D ^ k • S := by
    rw [show S ^ p = S ^ (2 * k + 1) by rw [← hk], pow_succ, pow_mul, hS2, _root_.smul_pow, one_pow, Matrix.smul_mul, Matrix.one_mul]
  rw [hM, add_pow_char_of_commute p hc, _root_.smul_pow, one_pow, hSp]
  simp [S]

end W3fMo287560

open W3fMo287560 in
theorem OMA.solution : type_of% @OMA.S_mo_287560_c2.main := by
  intro a p hp h2
  have := Fact.mk hp
  have h : (OMA.S_mo_287560_c2.P a p).map (Int.castRingHom (ZMod p)) = Polynomial.X ^ p := by
    rw [← Mt_entry, frob a p h2]
  exact ⟨h, fun r => by rw [h, sub_self]; exact dvd_zero _⟩
