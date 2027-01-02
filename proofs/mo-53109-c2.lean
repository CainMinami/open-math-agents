import OMAStatements.S_mo_53109_c2
-- Problem: mo-53109-c2
-- Upstream: open-math-agents statements/mo-53109-c2.lean (declaration OMA.S_mo_53109_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Existence: with `t = X/6`, `(t+1)³ + (t-1)³ + (-t)³ + (-t)³ = 6t = X`. Non-existence over `ℤ`: reduce modulo 3; in `(ZMod 3)[X]` every cube is `f³ = expand 3 f` (`ZMod.expand_card`), whose coefficient of `X¹` is `0` (`coeff_expand`, `3 ∤ 1`), while `X` has coefficient `1`.
-/

namespace OMA.P531
open Polynomial

theorem sol_aux :
    (∃ a : Fin 4 → ℚ[X], (X : ℚ[X]) = ∑ i, a i ^ 3) ∧
    (∀ (m : ℕ) (a : Fin m → ℤ[X]), (X : ℤ[X]) ≠ ∑ i, a i ^ 3) := by
  constructor
  · set t : ℚ[X] := C (1 / 6 : ℚ) * X
    refine ⟨![t + 1, t - 1, -t, -t], ?_⟩
    have h6 : (6 : ℚ[X]) * C (1 / 6 : ℚ) = 1 := by
      rw [show (6 : ℚ[X]) = C 6 from (map_ofNat C 6).symm, ← C_mul]; norm_num
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination (-X) * h6
  · intro m a h
    have h2 := congrArg (Polynomial.map (Int.castRingHom (ZMod 3))) h
    simp only [Polynomial.map_X, Polynomial.map_sum, Polynomial.map_pow] at h2
    have h3 := congrArg (fun f : (ZMod 3)[X] => f.coeff 1) h2
    simp only [coeff_X_one, finsetSum_coeff] at h3
    have h0 : ∀ i, (((a i).map (Int.castRingHom (ZMod 3))) ^ 3).coeff 1 = 0 := by
      intro i
      rw [← ZMod.expand_card, coeff_expand (by norm_num)]
      simp
    simp only [h0, Finset.sum_const_zero] at h3
    exact one_ne_zero h3

end OMA.P531

theorem OMA.solution : type_of% @OMA.S_mo_53109_c2.main := OMA.P531.sol_aux
