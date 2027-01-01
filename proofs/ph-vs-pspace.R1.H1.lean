import OMAReductions.R_ph_vs_pspace_R1
import Mathlib

open OMA.S_ph_vs_pspace
open OMA.R_ph_vs_pspace_R1

private theorem encodePair_inj : ∀ (x₁ w₁ x₂ w₂ : List Bool),
    encodePair x₁ w₁ = encodePair x₂ w₂ → x₁ = x₂ ∧ w₁ = w₂
  | [], w₁, [], w₂, h => by
    simp only [encodePair, List.flatMap_nil, List.nil_append, List.cons_append,
      List.cons.injEq, true_and] at h
    exact ⟨rfl, h⟩
  | [], _, _ :: _, _, h => by
    simp [encodePair, List.flatMap_cons, List.cons_append] at h
  | _ :: _, _, [], _, h => by
    simp [encodePair, List.flatMap_cons, List.cons_append] at h
  | b₁ :: x₁, w₁, b₂ :: x₂, w₂, h => by
    simp only [encodePair, List.flatMap_cons, List.cons_append, List.nil_append,
      List.cons.injEq, true_and] at h
    obtain ⟨rfl, hrest⟩ := h
    obtain ⟨hx, hw⟩ := encodePair_inj x₁ w₁ x₂ w₂ (by simpa [encodePair] using hrest)
    exact ⟨congrArg (List.cons b₁) hx, hw⟩

private theorem encodePair_length (x w : List Bool) :
    (encodePair x w).length = 2 * x.length + 2 + w.length := by
  induction x with
  | nil => simp [encodePair]; omega
  | cons b x ih =>
    simp only [encodePair, List.flatMap_cons, List.cons_append, List.nil_append,
      List.length_cons] at ih ⊢
    omega

private theorem poly_le_mul_pow (p : Polynomial ℕ) :
    ∃ c k : ℕ, ∀ n : ℕ, p.eval n ≤ c * (n + 1) ^ k := by
  refine ⟨∑ i ∈ p.support, p.coeff i, p.natDegree, fun n => ?_⟩
  rw [Polynomial.eval_eq_sum]
  calc ∑ i ∈ p.support, p.coeff i * n ^ i
      ≤ ∑ i ∈ p.support, p.coeff i * (n + 1) ^ p.natDegree := by
        refine Finset.sum_le_sum fun i hi => ?_
        apply Nat.mul_le_mul_left
        calc n ^ i ≤ (n + 1) ^ i := Nat.pow_le_pow_left (Nat.le_succ n) i
          _ ≤ (n + 1) ^ p.natDegree := Nat.pow_le_pow_right (by omega) (Polynomial.le_natDegree_of_mem_supp i hi)
    _ = (∑ i ∈ p.support, p.coeff i) * (n + 1) ^ p.natDegree := by
        rw [Finset.sum_mul]

theorem OMA.solution : OMA.R_ph_vs_pspace_R1.H1 :=
  ⟨encodePair_inj, encodePair_length, poly_le_mul_pow, fun _ hP => ⟨0, hP⟩⟩
