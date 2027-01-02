import OMAStatements.S_oeis_a341920_c2
import Mathlib.Init

open OMA.S_oeis_a341920_c2

private theorem posFac (k : Nat) : 0 < fac k := by
  induction k with
  | zero => decide
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos _) ih

private theorem posQ (k : Nat) : 0 < q k := by
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (by omega) (by omega)) (by omega)) (posFac _)) (posFac _)

private theorem posB (k : Nat) : 0 < bot k := by
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) (by omega)

private theorem stepIdentity (k : Nat) :
    p (k+1) * (bot k*q k) = p k * (top k*q (k+1)) := by
  have h₁ : fac (3*(k+1)+3) = (3*k+6)*((3*k+5)*((3*k+4)*fac (3*k+3))) := by
    rw [show 3*(k+1)+3 = 3*k+6 by omega]
    rfl
  have h₂ : fac (2*(k+1)+2) = (2*k+4)*((2*k+3)*fac (2*k+2)) := by
    rw [show 2*(k+1)+2 = 2*k+4 by omega]
    rfl
  have h₃ : fac (k+1+1) = (k+2)*fac (k+1) := rfl
  unfold p q top bot
  rw [h₁,h₂,h₃]
  grind

private theorem nextEq (k x y : Nat) (hx : x*q k = p k) :
    y*q (k+1) = p (k+1) ↔ y*bot k = x*top k := by
  have h := stepIdentity k
  rw [← hx] at h
  constructor
  · intro hy
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (posQ (k+1)) (posQ k))
    rw [← hy] at h
    grind
  · intro hxy
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (posB k) (posQ k))
    rw [h]
    grind

theorem OMA.solution : type_of% @OMA.S_oeis_a341920_c2.main := by
  intro a
  constructor
  · intro h
    have h₀ := h 0
    change a 0 * 60 = 60 at h₀
    exact ⟨by omega, fun k => (nextEq k _ _ (h k)).mp (h (k+1))⟩
  · rintro ⟨h₀,h⟩ k
    induction k with
    | zero => rw [h₀]; decide
    | succ k ih => exact (nextEq k _ _ ih).mpr (h k)
