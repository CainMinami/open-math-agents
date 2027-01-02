import OMAStatements.S_oeis_a213687_c2
-- Problem: oeis-a213687-c2
-- Upstream: open-math-agents statements/oeis-a213687-c2.lean (declaration OMA.S_oeis_a213687_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
With `a = 1 + k`, `s = 2t + 1`: `x = 2pa`, `y = as`, `z = xs`. Positivity and `y < x` follow from `s < 2p`; `x ≤ z` and `x = z ↔ s = 1 ↔ t = 0` by cancelling `x > 0`. The Erdős–Straus identity reduces to `8as = 1 + 2p + s`, verified by polynomial normalization (`grind`), as is the Pythagorean identity. Coprimality: `2t(t+1) = t + t(2t+1)`, so `gcd(2t+1, 2t(t+1)) = gcd(2t+1, t) = gcd(1, t) = 1` (core `Nat.gcd_add_mul_*`).
-/

namespace OMA.PA213687
open OMA.S_oeis_a213687_c2

theorem sol_aux : ∀ k t : Nat,
    0 < p k t ∧ 0 < y k t ∧ y k t < x k t ∧ x k t ≤ z k t ∧
    (x k t = z k t ↔ t = 0) ∧
    4*x k t*y k t*z k t =
      p k t * (x k t*y k t + x k t*z k t + y k t*z k t) ∧
    (2*t*(t+1))^2 + (2*t+1)^2 = (2*t*(t+1)+1)^2 ∧
    Nat.Coprime (2*t*(t+1)) (2*t+1) := by
  intro k t
  have hp : 0 < p k t := by simp only [p]; omega
  have hx : x k t = 2 * p k t * (1 + k) := rfl
  have hz : z k t = x k t * (2 * t + 1) := by simp only [x, z]; grind
  have hxpos : 0 < x k t := by rw [hx]; exact Nat.mul_pos (Nat.mul_pos (by omega) hp) (by omega)
  have hy : y k t = (1 + k) * (2 * t + 1) := rfl
  refine ⟨hp, by rw [hy]; exact Nat.mul_pos (by omega) (by omega), ?_, ?_, ?_, ?_, by grind, ?_⟩
  · rw [hy, hx]
    have h1 : 2 * t + 1 < 2 * p k t := by simp only [p]; omega
    rw [Nat.mul_comm (2 * p k t)]
    exact Nat.mul_lt_mul_of_pos_left h1 (by omega)
  · rw [hz]; exact Nat.le_mul_of_pos_right _ (by omega)
  · rw [hz]; constructor
    · intro h
      have : x k t * 1 = x k t * (2 * t + 1) := by rw [Nat.mul_one]; exact h
      have := Nat.eq_of_mul_eq_mul_left hxpos this
      omega
    · intro h; subst h; simp
  · simp only [x, y, z, p]; grind
  · have e : 2 * t * (t + 1) = t + t * (2 * t + 1) := by grind
    show Nat.gcd _ _ = 1
    rw [e, Nat.gcd_comm, Nat.gcd_add_mul_right_right]
    have e2 : 2 * t + 1 = 1 + t * 2 := by omega
    rw [e2, Nat.gcd_add_mul_left_left]
    exact Nat.gcd_one_left t

end OMA.PA213687

theorem OMA.solution : type_of% @OMA.S_oeis_a213687_c2.main := OMA.PA213687.sol_aux
