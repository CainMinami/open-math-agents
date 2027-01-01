import OMAReductions.R_p_vs_np_cap_conp_R1
import Mathlib

open OMA.S_p_vs_np_cap_conp

private def decodePairAux : List Bool → Option (List Bool × List Bool)
  | true :: b :: rest =>
      match decodePairAux rest with
      | some (x, w) => some (b :: x, w)
      | none => none
  | false :: false :: w => some ([], w)
  | _ => none

private theorem decodePairAux_encodePair (x w : List Bool) :
    decodePairAux (encodePair x w) = some (x, w) := by
  induction x with
  | nil =>
    simp [encodePair, decodePairAux]
  | cons b x ih =>
    simp only [encodePair, List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
    rw [decodePairAux]
    simp only [encodePair, List.append_assoc, List.cons_append, List.nil_append] at ih
    rw [ih]

private theorem encodePair_inj (x₁ w₁ x₂ w₂ : List Bool)
    (h : encodePair x₁ w₁ = encodePair x₂ w₂) : x₁ = x₂ ∧ w₁ = w₂ := by
  have hd := congrArg decodePairAux h
  rw [decodePairAux_encodePair, decodePairAux_encodePair] at hd
  exact Prod.mk.inj (Option.some.inj hd)

private theorem encodePair_length (x w : List Bool) :
    (encodePair x w).length = 2 * x.length + 2 + w.length := by
  induction x with
  | nil => simp [encodePair]; omega
  | cons b x ih =>
    simp only [encodePair, List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append,
      List.length_cons] at ih ⊢
    omega

private theorem poly_le_polyBound (p : Polynomial ℕ) :
    ∃ c k : ℕ, ∀ n : ℕ, p.eval n ≤ c * (n + 1) ^ k := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i, p.natDegree, fun n => ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hle : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact Nat.mul_le_mul_left (p.coeff i)
    ((Nat.pow_le_pow_left (Nat.le_succ n) i).trans (Nat.pow_le_pow_right (Nat.succ_pos n) hle))

private theorem poly_max (p₁ p₂ : Polynomial ℕ) :
    ∃ p : Polynomial ℕ, ∀ n : ℕ, max (p₁.eval n) (p₂.eval n) ≤ p.eval n := by
  refine ⟨p₁ + p₂, fun n => ?_⟩
  rw [Polynomial.eval_add]
  exact max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)

theorem OMA.solution : OMA.R_p_vs_np_cap_conp_R1.H1 :=
  ⟨encodePair_inj, encodePair_length, poly_le_polyBound, poly_max⟩
