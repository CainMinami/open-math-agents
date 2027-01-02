import OMAReductions.R_Erdos86_erdos_86_R3_H2_R1
import Mathlib

/-!
# Finite certificates for missing pairs in the cube

The missing-pair count decreases under inclusion, so it suffices to
count on maximal square-free subgraphs. A bound in one dimension lifts
to all subsequent dimensions by averaging over opposite faces. A second
averaging argument produces a large direction. Starting the cumulative
bound at the certificate dimension costs a constant, absorbed at the end.
-/

open SimpleGraph Finset Filter
open OMA.R_Erdos86_erdos_86_R3_H2_R1 (rows_total degree_dirs deletion)
open scoped Classical

namespace OMA.R_Erdos86_erdos_86_R3_H2_R1_H2_R2

/-- Extend a lower bound from saturated graphs to arbitrary ones. -/
def H1 : Prop :=
  let P (n : ℕ) (G : SimpleGraph (Fin n → Bool)) :=
    ∑ v, ((n : ℝ) - G.degree v) * (n - G.degree v - 1 : ℝ)
  ∀ (n : ℕ) (B : ℝ),
    (∀ G : SimpleGraph (Fin n → Bool), G ≤ hypercube n → ¬ cycleGraph 4 ⊑ G →
      (∀ J : SimpleGraph (Fin n → Bool), G ≤ J → J ≤ hypercube n → ¬ cycleGraph 4 ⊑ J → J = G) →
      B ≤ P n G) →
    ∀ G : SimpleGraph (Fin n → Bool), G ≤ hypercube n → ¬ cycleGraph 4 ⊑ G → B ≤ P n G

/-- A single dimension supplies all increments after a fixed initial cost. -/
def H2 : Prop :=
  let P (n : ℕ) (G : SimpleGraph (Fin n → Bool)) :=
    ∑ v, ((n : ℝ) - G.degree v) * (n - G.degree v - 1 : ℝ)
  ∀ (d : ℕ), 2 ≤ d → ∀ b : ℝ,
    (∀ G : SimpleGraph (Fin d → Bool), G ≤ hypercube d → ¬ cycleGraph 4 ⊑ G →
      b * d * (d - 1 : ℝ) * 2^d ≤ P d G) →
    ∀ n : ℕ, d ≤ n → ∀ G : SimpleGraph (Fin (n+1) → Bool), G ≤ hypercube (n+1) →
      ¬ cycleGraph 4 ⊑ G → ∃ i : Fin (n+1),
        (2 * b * n) * 2^(n+1) ≤ 2 * (∑ v,
          if G.Adj v (Function.update v i (!v i)) then (0 : ℝ) else (n : ℝ) - G.degree v)

/-- Integer count of ordered pairs of distinct omitted edges meeting at a vertex. -/
def H3 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ d : ℕ, 2 ≤ d ∧
    ∀ G : SimpleGraph (Fin d → Bool), G ≤ hypercube d → ¬ cycleGraph 4 ⊑ G →
      (∀ J : SimpleGraph (Fin d → Bool), G ≤ J → J ≤ hypercube d → ¬ cycleGraph 4 ⊑ J → J = G) →
      (k - 1) * d * (d - 1) * 2^d ≤ 4 * k * ∑ v, (d - G.degree v) * (d - G.degree v - 1)

lemma cast_pairs (n : ℕ) (G : SimpleGraph (Fin n → Bool)) (hG : G ≤ hypercube n)
    (v : Fin n → Bool) :
    (↑((n - G.degree v) * (n - G.degree v - 1)) : ℝ) =
      ((n : ℝ) - G.degree v) * (n - G.degree v - 1 : ℝ) := by
  have h : (G.degree v : ℝ) ≤ n := by
    rw [degree_dirs G hG v]
    calc
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := sum_le_sum fun i _ => by split <;> norm_num
      _ = _ := by simp
  have hn : G.degree v ≤ n := by exact_mod_cast h
  rcases hn.eq_or_lt with he | hl
  · simp [he]
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n - G.degree v), Nat.cast_one,
    Nat.cast_sub hn]

theorem main : H1 → H2 → H3 → OMA.R_Erdos86_erdos_86_R3_H2_R1.H2 := by
  intro extend lift cert δ hδ
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (2 * δ))
  have hk' : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk1 : 1 ≤ k := by
    have : 0 < k := by exact_mod_cast hk'
    omega
  obtain ⟨d, hd, h⟩ := cert k hk1
  let b : ℝ := 1 / 4 - δ / 2
  let C : ℕ → ℝ := fun n => b * n * (n - 1 : ℝ)
  have base : ∀ G : SimpleGraph (Fin d → Bool), G ≤ hypercube d → ¬ cycleGraph 4 ⊑ G →
      C d * 2^d ≤ ∑ v, ((d : ℝ) - G.degree v) * (d - G.degree v - 1 : ℝ) := by
    apply extend
    intro G hG hf hm
    have t := Nat.cast_le (α := ℝ) |>.mpr (h G hG hf hm)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk1,
      Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_pow, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sum] at t
    simp only [Nat.cast_one, Nat.cast_ofNat, cast_pairs d G hG] at t
    have hcoef : 4 * (k : ℝ) * b ≤ k - 1 := by
      unfold b
      linarith only [(div_lt_iff₀ (by positivity : 0 < 2 * δ)).mp hk]
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have ht := mul_le_mul_of_nonneg_right hcoef
      (show (0 : ℝ) ≤ d * (d - 1 : ℝ) * 2^d by
        exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity))
    apply le_of_mul_le_mul_left _ (show 0 < 4 * (k : ℝ) by positivity)
    unfold C
    linarith only [ht, t]
  obtain ⟨N, hN⟩ := exists_nat_gt (C d / (δ / 2))
  let m := N + d
  have hdm : d ≤ m := by unfold m; omega
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast hd.trans hdm
  let a := fun n => if n < d then (0 : ℝ) else C n - C d
  refine ⟨m, hd.trans hdm, a, if_pos (by omega), ?_, ?_⟩
  · dsimp only [a]
    rw [if_neg (by omega)]
    have hp : C d ≤ m * (δ / 2) := by
      apply (div_le_iff₀ (by positivity : 0 < δ / 2)).mp
      exact hN.le.trans (by exact_mod_cast (show N ≤ m by unfold m; omega))
    have hq := mul_nonneg (show 0 ≤ m * (δ / 2) by positivity)
      (show 0 ≤ (m : ℝ) - 2 by linarith)
    unfold C at hp ⊢
    unfold b at hp ⊢
    linarith only [hp, hq]
  intro n _ G hG hf
  by_cases hnd : d ≤ n
  · obtain ⟨i, hi⟩ := lift d hd b base n hnd G hG hf
    refine ⟨i, ?_⟩
    have he : a (n+1) - a n = 2 * b * n := by
      unfold a C
      rw [if_neg (by omega), if_neg (by omega)]
      push_cast
      ring
    rw [he]
    exact hi
  have ha : a (n+1) - a n = 0 := by
    unfold a
    rw [if_pos (by omega : n < d)]
    by_cases hn : n + 1 < d
    · simp [hn]
    rw [show n + 1 = d by omega]
    simp
  rw [ha, zero_mul]
  refine ⟨0, mul_nonneg (by norm_num) (sum_nonneg fun v _ => ?_)⟩
  split
  · exact le_rfl
  next hmiss =>
    have hdeg := degree_dirs G hG v
    rw [hdeg, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    apply sub_nonneg.mpr
    apply Nat.cast_le.mpr
    have hl := card_lt_card (show (univ.filter fun i : Fin (n+1) =>
        G.Adj v (Function.update v i (!v i))) ⊂ univ from ⟨subset_univ _, fun hin => hmiss (mem_filter.mp (hin (mem_univ (0 : Fin (n+1))))).2⟩)
    simp only [card_univ, Fintype.card_fin] at hl
    omega

end OMA.R_Erdos86_erdos_86_R3_H2_R1_H2_R2
