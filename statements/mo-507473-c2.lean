-- corrects: mo-507473
import Mathlib

/-!
The homotopy type of the unit ball of tuples of self-adjoint complex matrices (minus constant matrices) modulo unitary
conjugation, https://mathoverflow.net/questions/507473
Credit: @pankajarm
This is a partial answer. `main` proves for all `n, k ≥ 1` that `A(n, k) / U(n)` is homotopy equivalent to
`T(n, k) / U(n)`, where `T(n, k)` is the sphere of self-adjoint `k`-tuples with `max ‖x_j‖ = 1` and `∑ tr x_j = 0`, so
the punctured ball is replaced by a compact sphere modulo `U(n)`; and that `A(n, k) / U(n)` is path-connected as soon as
`n ≥ 2`, which settles the asker's remark about disconnected small cases for `n ≥ 2`. The homotopy groups of these
quotients and how they depend on `k` are not covered. Norms are spectral norms, and quotients carry the quotient topology.
-/

namespace OMA.S_mo_507473_c2

open scoped Matrix.Norms.L2Operator ContinuousMap

/-- `k`-tuples of complex `n × n` matrices, normed by the largest spectral norm of an entry. -/
abbrev Tup (n k : ℕ) := Fin k → Matrix (Fin n) (Fin n) ℂ

/-- The space `A(n, k)`: self-adjoint tuples in the unit ball, without the segment `[-1, 1] · (I, …, I)`. -/
def A (n k : ℕ) : Set (Tup n k) :=
  {x | (∀ j, (x j).IsHermitian) ∧ ‖x‖ ≤ 1 ∧ ¬ ∃ r ∈ Set.Icc (-1 : ℝ) 1, x = fun _ => (r : ℂ) • 1}

/-- The sphere `T(n, k)`: self-adjoint tuples with largest spectral norm `1` and total trace `0`. -/
def T (n k : ℕ) : Set (Tup n k) :=
  {x | (∀ j, (x j).IsHermitian) ∧ ‖x‖ = 1 ∧ ∑ j, (x j).trace = 0}

/-- Simultaneous unitary conjugation as an equivalence relation on a set `S` of tuples. -/
def conj {n k : ℕ} (S : Set (Tup n k)) : Setoid S where
  r x y := ∃ u : Matrix.unitaryGroup (Fin n) ℂ, ∀ j, y.1 j = u.1 * x.1 j * star u.1
  iseqv := by
    refine ⟨fun x => ⟨1, by simp⟩, ?_, ?_⟩
    · rintro x y ⟨u, h⟩
      refine ⟨star u, fun j => ?_⟩
      have hu : star u.1 * u.1 = 1 := Unitary.coe_star_mul_self u
      simp only [h, Unitary.coe_star, star_star]
      rw [show star u.1 * (u.1 * x.1 j * star u.1) * u.1 = star u.1 * u.1 * x.1 j * (star u.1 * u.1) by
        simp only [mul_assoc], hu, one_mul, mul_one]
    · rintro x y z ⟨u, h⟩ ⟨v, h'⟩
      exact ⟨v * u, fun j => by simp [h, h', mul_assoc]⟩

theorem main : ∀ n k : ℕ, 0 < n → 0 < k →
    Nonempty (Quotient (conj (A n k)) ≃ₕ Quotient (conj (T n k))) ∧
    (2 ≤ n → PathConnectedSpace (Quotient (conj (A n k)))) := by sorry

end OMA.S_mo_507473_c2
