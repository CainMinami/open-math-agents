import OMAStatements.S_mo_344466_c2

namespace OMA.S_mo_344466_c2

open Polynomial

private noncomputable def H : ℕ → ℂ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => X * H (n + 1) + C ((n + 1 : ℕ) : ℂ) * H n

private lemma H_deriv : ∀ n : ℕ, (H (n + 1)).derivative = C ((n + 1 : ℕ) : ℂ) * H n
  | 0 => by simp [H]
  | n + 1 => by
    have ih := H_deriv n
    rw [H, derivative_add, derivative_mul, derivative_X, one_mul,
      derivative_C_mul, ih]
    cases n with
    | zero =>
      simp only [H, derivative_X, derivative_one, mul_one, mul_zero, add_zero, Nat.cast_add,
        Nat.cast_one, Nat.cast_zero, zero_add, map_add, map_one]
      ring
    | succ m =>
      have ih2 := H_deriv m
      rw [ih2]
      have hrec : H (m + 2) = X * H (m + 1) + C ((m + 1 : ℕ) : ℂ) * H m := rfl
      rw [hrec]
      simp only [Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]
      ring

private lemma H_ode (n : ℕ) :
    (H n).derivative.derivative + X * (H n).derivative + C (-(n : ℂ)) * H n = 0 := by
  cases n with
  | zero => simp [H]
  | succ m =>
    cases m with
    | zero =>
      simp only [H, derivative_X, derivative_one, zero_add, mul_one, Nat.cast_one, map_neg, map_one]
      ring
    | succ k =>
      rw [H_deriv (k + 1), derivative_C_mul, H_deriv k]
      have hrec : H (k + 2) = X * H (k + 1) + C ((k + 1 : ℕ) : ℂ) * H k := rfl
      rw [hrec]
      simp only [Nat.cast_add, Nat.cast_one, map_neg, map_add, map_natCast, map_one]
      ring

private lemma H_natDegree_and_monic : ∀ n : ℕ, (H n).natDegree = n ∧ (H n).Monic
  | 0 => ⟨by simp [H], by simp [H]⟩
  | 1 => ⟨by simp [H], by simp [H]⟩
  | n + 2 => by
    have ⟨hd1, hm1⟩ := H_natDegree_and_monic (n + 1)
    have ⟨hd0, _⟩ := H_natDegree_and_monic n
    rw [H]
    have hX : (X * H (n + 1)).Monic := monic_X.mul hm1
    have hdegX : (X * H (n + 1)).natDegree = n + 2 := by
      rw [natDegree_X_mul hm1.ne_zero, hd1]
    have hlt : (C ((n + 1 : ℕ) : ℂ) * H n).natDegree < (X * H (n + 1)).natDegree := by
      have h1 := natDegree_C_mul_le ((n + 1 : ℕ) : ℂ) (H n)
      omega
    refine ⟨?_, hX.add_of_left (degree_lt_degree hlt)⟩
    rw [natDegree_add_eq_left_of_natDegree_lt hlt, hdegX]

private lemma H_ne_zero (n : ℕ) : H n ≠ 0 :=
  (H_natDegree_and_monic n).2.ne_zero

private lemma aux (a : ℂ) :
    (∃ P : ℂ[X], P ≠ 0 ∧ P.derivative.derivative + X * P.derivative + C a * P = 0) ↔
      ∃ n : ℕ, a = -(n : ℂ) := by
  constructor
  · rintro ⟨P, hP, hode⟩
    refine ⟨P.natDegree, ?_⟩
    have hc := congrArg (coeff · P.natDegree) hode
    simp only [coeff_add, coeff_C_mul, coeff_zero] at hc
    have hdd : P.derivative.derivative.coeff P.natDegree = 0 := by
      rw [coeff_derivative, coeff_derivative,
        coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < P.natDegree + 1 + 1)]
      simp
    have hxd : (X * P.derivative).coeff P.natDegree = (P.natDegree : ℂ) * P.leadingCoeff := by
      cases hdeg : P.natDegree with
      | zero =>
        simp [coeff_X_mul_zero]
      | succ k =>
        rw [coeff_X_mul, coeff_derivative, ← hdeg, leadingCoeff]
        simp [hdeg]
        ring
    rw [hdd, hxd, zero_add] at hc
    have hlc : P.coeff P.natDegree = P.leadingCoeff := rfl
    rw [hlc] at hc
    have hfac : ((P.natDegree : ℂ) + a) * P.leadingCoeff = 0 := by linear_combination hc
    have hne : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
    have hsum : (P.natDegree : ℂ) + a = 0 := (mul_eq_zero.mp hfac).resolve_right hne
    linear_combination hsum
  · rintro ⟨n, rfl⟩
    exact ⟨H n, H_ne_zero n, H_ode n⟩

end OMA.S_mo_344466_c2

theorem OMA.solution : type_of% @OMA.S_mo_344466_c2.main :=
  OMA.S_mo_344466_c2.aux
