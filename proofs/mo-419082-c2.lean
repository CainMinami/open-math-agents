import OMAStatements.S_mo_419082_c2
import Mathlib

namespace W419082

open Matrix

theorem attack {R : Type*} [Monoid R] (M₀ X_A Z P_B : R) (N_A N_B : ℕ) (hX : IsUnit X_A)
    (hc : (P_B * Z) * M₀ = M₀ * (P_B * Z))
    (hs : P_B * Z * (M₀ ^ N_A * X_A) = M₀ ^ N_B * (M₀ ^ N_A * X_A)) :
    M₀ ^ N_A * P_B * Z = M₀ ^ N_A * M₀ ^ N_B := by
  have hcomm : Commute (P_B * Z) (M₀ ^ N_A) := (show Commute (P_B * Z) M₀ from hc).pow_right N_A
  have h1 : P_B * Z * M₀ ^ N_A = M₀ ^ N_B * M₀ ^ N_A := by
    apply hX.mul_left_injective
    simpa [mul_assoc] using hs
  calc M₀ ^ N_A * P_B * Z = M₀ ^ N_A * (P_B * Z) := by rw [mul_assoc]
    _ = P_B * Z * M₀ ^ N_A := hcomm.eq.symm
    _ = M₀ ^ N_B * M₀ ^ N_A := h1
    _ = M₀ ^ N_A * M₀ ^ N_B := ((Commute.refl M₀).pow_pow N_B N_A).eq

theorem idem_pow {R : Type*} [Monoid R] {e : R} (he : e * e = e) {N : ℕ} (hN : 1 ≤ N) :
    e ^ N = e := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k _ ih => rw [pow_succ, ih, he]

variable {K : Type*} [Field K] {n : ℕ}

theorem part2 (i j : Fin n) (hij : i ≠ j) (N_A N_B : ℕ) (hA : 1 ≤ N_A) (hB : 1 ≤ N_B) :
    ∃ M₀ X_A X_B M₀' X_A' X_B' : Matrix (Fin n) (Fin n) K,
        ¬IsUnit M₀ ∧ ¬IsUnit M₀' ∧ IsUnit X_A ∧ IsUnit X_B ∧ IsUnit X_A' ∧ IsUnit X_B' ∧
        M₀ ^ N_A * X_A = M₀' ^ N_A * X_A' ∧
        M₀ ^ N_B * X_B = M₀' ^ N_B * X_B' ∧
        M₀ ^ N_A * (M₀ ^ N_B * X_B) = M₀' ^ N_A * (M₀' ^ N_B * X_B') ∧
        M₀ ^ N_B * (M₀ ^ N_A * X_A) = M₀' ^ N_B * (M₀' ^ N_A * X_A') ∧
        M₀ ^ N_A * M₀ ^ N_B ≠ M₀' ^ N_A * M₀' ^ N_B := by
  have hji : j ≠ i := hij.symm
  set E : Matrix (Fin n) (Fin n) K := Matrix.single i i 1 with hE
  set T : Matrix (Fin n) (Fin n) K := Matrix.single i j 1 with hT
  set F : Matrix (Fin n) (Fin n) K := Matrix.single j j 1 with hF
  have EE : E * E = E := by simp [hE]
  have ET : E * T = T := by simp [hE, hT]
  have TE : T * E = 0 := by simp [hE, hT, hji]
  have TT : T * T = 0 := by simp [hT, hji]
  have FE : F * E = 0 := by simp [hE, hF, hji]
  have FT : F * T = 0 := by simp [hF, hT, hji]
  have F0 : F ≠ 0 := by
    intro h
    have := congrFun (congrFun h j) j
    simp [hF] at this
  have E'E' : (E + T) * (E + T) = E + T := by
    rw [add_mul, mul_add, mul_add, EE, ET, TE, TT]; simp
  have E'X : (E + T) * (1 - T) = E := by
    rw [mul_sub, mul_one, add_mul, ET, TT]; simp
  have hX : IsUnit (1 - T) := by
    refine IsUnit.of_mul_eq_one (1 + T) ?_
    rw [sub_mul, one_mul, mul_add, mul_one, TT]; simp
  have nE : ¬IsUnit E := by
    intro h
    exact F0 ((h.mul_left_eq_zero).mp FE)
  have nE' : ¬IsUnit (E + T) := by
    intro h
    have : F * (E + T) = 0 := by rw [mul_add, FE, FT, add_zero]
    exact F0 ((h.mul_left_eq_zero).mp this)
  have pEA := idem_pow EE hA
  have pEB := idem_pow EE hB
  have pE'A := idem_pow E'E' hA
  have pE'B := idem_pow E'E' hB
  refine ⟨E, 1, 1, E + T, 1 - T, 1 - T, nE, nE', isUnit_one, isUnit_one, hX, hX, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pEA, pE'A, E'X, mul_one]
  · rw [pEB, pE'B, E'X, mul_one]
  · rw [pEA, pEB, pE'A, pE'B, E'X, mul_one, EE, add_mul, EE, TE, add_zero]
  · rw [pEA, pEB, pE'A, pE'B, E'X, mul_one, EE, add_mul, EE, TE, add_zero]
  · rw [pEA, pEB, pE'A, pE'B, EE, E'E']
    intro h
    have := congrFun (congrFun h i) j
    simp [hE, hT, hij] at this

end W419082

theorem OMA.solution : type_of% @OMA.S_mo_419082_c2.main := by
  refine ⟨?_, ?_⟩
  · intro K _ n M₀ M_A M_B X_A X_B P_A P_B S_A S_B N_A N_B hMA hMB hXA hXB hPA hPB hSA hSB
    subst hMA hMB hSA hSB
    refine ⟨?_, ?_⟩
    · obtain ⟨u, rfl⟩ := hXB
      have h : M₀ ^ N_B * (u : Matrix (Fin n) (Fin n) K) *
          ((u⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) = M₀ ^ N_B := by
        rw [mul_assoc, Units.mul_inv, mul_one]
      refine ⟨((u⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K), ?_, ?_⟩
      · rw [hPB, h]
        exact ((Commute.refl M₀).pow_left N_B).eq
      · rw [hPB, h]
    · intro Z hc hs
      rw [hPA] at hs
      exact W419082.attack M₀ X_A Z P_B N_A N_B hXA hc hs
  · intro K _ n hn N_A N_B hA hB
    exact W419082.part2 (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ (by simp [Fin.ext_iff]) N_A N_B hA hB
