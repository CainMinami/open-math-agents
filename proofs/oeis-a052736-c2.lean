import OMAStatements.S_oeis_a052736_c2
import Mathlib

namespace OMA.OEISA052736C2

open OMA.S_oeis_a052736_c2

open OMA.S_oeis_a052736_c2

open Finset PowerSeries

noncomputable def S : ℚ⟦X⟧ := PowerSeries.mk fun n => (largeSchroeder n : ℚ)

theorem cS (n : ℕ) : coeff n S = (largeSchroeder n : ℚ) := coeff_mk _ _

theorem ls_succ (n : ℕ) : largeSchroeder (n + 1) =
    largeSchroeder n + ∑ i ∈ Finset.range (n + 1), largeSchroeder i * largeSchroeder (n - i) := by
  rw [largeSchroeder,
    Fin.sum_univ_eq_sum_range (fun i => largeSchroeder i * largeSchroeder (n - i)) (n + 1)]

theorem hS : S = 1 + X * S + X * (S * S) := by
  ext n
  cases n with
  | zero =>
    simp only [map_add, coeff_zero_X_mul, add_zero, coeff_zero_one, cS]
    rw [largeSchroeder, Nat.cast_one]
  | succ m =>
    have h1 : coeff (m + 1) (1 : ℚ⟦X⟧) = 0 := by
      rw [coeff_one, if_neg (Nat.succ_ne_zero m)]
    have h2 : coeff m (S * S) = ∑ i ∈ Finset.range (m + 1),
        (largeSchroeder i : ℚ) * (largeSchroeder (m - i) : ℚ) := by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i S * coeff j S) m]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [cS, cS]
    rw [map_add, map_add, h1, coeff_succ_X_mul, coeff_succ_X_mul, h2, cS, cS, ls_succ]
    push_cast
    ring

theorem main' : 
    ∃ root : PowerSeries ℚ,
    constantCoeff root = 1 ∧ root ^ 2 = 1 - C 6 * X + X ^ 2 ∧
      ∀ n : ℕ, 2 ≤ n → coeff n (C 2 * X * royalSeries) =
        coeff n (1 - C 3 * X - root - X * (1 - X - root))
    := by
  have hr : royalSeries = (1 - X) * S := rfl
  have h := hS
  refine ⟨1 - X - C 2 * X * S, ?_, ?_, ?_⟩
  · simp
  · simp only [map_ofNat]
    linear_combination (-4 * X) * h
  · intro n hn
    have key : C 2 * X * royalSeries =
        (1 - C 3 * X - (1 - X - C 2 * X * S) - X * (1 - X - (1 - X - C 2 * X * S)))
          + C 2 * X := by
      rw [hr]
      simp only [map_ofNat]
      ring
    have z : coeff n (C (2 : ℚ) * X : ℚ⟦X⟧) = 0 := by
      rw [coeff_C_mul, coeff_X, if_neg (by omega), mul_zero]
    rw [key, map_add, z, add_zero]

end OMA.OEISA052736C2

theorem OMA.solution : type_of% @OMA.S_oeis_a052736_c2.main := by
  exact OMA.OEISA052736C2.main'
