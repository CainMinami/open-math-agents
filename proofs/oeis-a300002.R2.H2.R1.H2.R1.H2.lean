import OMAReductions.R_oeis_a300002_R2_H2_R1_H2_R1
import Mathlib

open Finset

namespace SecantB

lemma chord (a : ℕ → ℕ) (i j n y : ℕ) (hi : i < j) (hj : j < n) (ha : y < a j)
    (hit : (Lagrange.interpolate {i,j} (fun t => (t:ℚ))
      (fun t => (a t:ℚ))).eval (n:ℚ) = (y:ℚ)) :
    a j < a i ∧ (j-i)*(a j-y) = (a i-a j)*(n-j) := by
  let P := Lagrange.interpolate {i,j} (fun t => (t:ℚ)) (fun t => (a t:ℚ))
  have inj : Set.InjOn (fun t : ℕ => (t:ℚ)) ↑({i,j}:Finset ℕ) :=
    (Nat.cast_injective (R:=ℚ)).injOn
  have first : P.eval (i:ℚ) = a i := Lagrange.eval_interpolate_at_node
    (fun t => (a t:ℚ)) inj (by simp)
  have second : P.eval (j:ℚ) = a j := Lagrange.eval_interpolate_at_node
    (fun t => (a t:ℚ)) inj (by simp)
  have deg : P.natDegree < 2 := by
    have ht : P.degree < (({i,j}:Finset ℕ).card:WithBot ℕ) :=
      Lagrange.degree_interpolate_lt (fun t => (a t:ℚ)) inj
    rw [card_pair hi.ne] at ht
    by_cases hz : P = 0
    · simp [hz]
    exact (Polynomial.natDegree_lt_iff_degree_lt hz).mpr ht
  have line (x : ℚ) : P.eval x = P.coeff 0 + P.coeff 1 * x := by
    have ep : P = Polynomial.C (P.coeff 0) + Polynomial.C (P.coeff 1) * Polynomial.X := by
      simpa only [sum_range_succ, sum_range_zero,zero_add,pow_zero,mul_one,pow_one]
        using P.as_sum_range_C_mul_X_pow' deg
    conv => lhs; rw [ep]
    simp
  change P.eval (n:ℚ) = _ at hit
  have eq : ((j:ℚ)-i)*(a j-y:ℚ) = ((a i:ℚ)-a j)*(n-j:ℚ) := by
    rw [← first, ← second, ← hit, line, line, line]
    ring
  have gt : (a j:ℚ) < a i := by
    have s : 0 < (a i:ℚ)-a j := pos_of_mul_pos_left
      (eq ▸ mul_pos (sub_pos.mpr (Nat.cast_lt.mpr hi)) (sub_pos.mpr (Nat.cast_lt.mpr ha)))
      (sub_nonneg.mpr (Nat.cast_le.mpr hj.le))
    exact sub_pos.mp s
  have ge := Nat.cast_lt.mp gt
  refine ⟨ge,?_⟩
  apply Nat.cast_injective (R:=ℚ)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hi.le,Nat.cast_sub ha.le,
    Nat.cast_sub ge.le,Nat.cast_sub hj.le]
  exact eq

end SecantB

theorem OMA.solution : OMA.R_oeis_a300002_R2_H2_R1_H2_R1.H2 :=
  fun a y i j n => SecantB.chord a i j n y
