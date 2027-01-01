import OMAReductions.R_oeis_a087792_R1_H1_R1
import Mathlib

open OMA.S_oeis_a087792

theorem OMA.solution : OMA.R_oeis_a087792_R1_H1_R1.H1 := by
  let f := fun a : ℕ => (4*a+2)/3
  have aux (k : ℕ) : ⌈S^[k] 1⌉ = (f^[k] 1 : ℕ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' f, S, ih]
      let a := f^[k] 1
      change ⌈(4/3:ℚ) * (↑(a : ℤ) : ℚ)⌉ = (f a : ℤ)
      apply Int.ceil_eq_iff.mpr
      push_cast
      have hlo : 3 * (f a : ℚ) < 4 * (a:ℚ) + 3 := by
        exact_mod_cast (show 3 * f a < 4*a+3 by dsimp [f]; omega)
      have hhi : 4 * (a : ℚ) ≤ 3 * (f a : ℚ) := by
        exact_mod_cast (show 4*a ≤ 3*f a by dsimp [f]; omega)
      constructor <;> linarith
  intro k
  rw [P, Function.iterate_succ_apply', S, aux]
  let a := f^[k] 1
  change ((4/3:ℚ) * (↑(a : ℤ) : ℚ)).den = 1 ↔ a % 3 = 0
  push_cast
  constructor
  · intro h
    obtain ⟨z, hz⟩ : ∃ z : ℤ, (z:ℚ) = (4/3:ℚ)*a := ⟨_, (Rat.den_eq_one_iff _).mp h⟩
    have hmul : 3*z = 4*(a:ℤ) := by
      exact_mod_cast (show 3*(z:ℚ) = 4*(a:ℚ) by linarith)
    omega
  · intro h
    have he : (4/3:ℚ) * a = ((4*(a/3) : ℕ) : ℚ) := by
      have ha : (a:ℚ) = 3 * ((a/3:ℕ) : ℚ) := by
        exact_mod_cast (show a = 3*(a/3) by omega)
      push_cast
      linarith
    rw [he]
    exact Rat.den_natCast _
