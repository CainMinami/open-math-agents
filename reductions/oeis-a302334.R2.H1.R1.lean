import OMAReductions.R_oeis_a302334_R2
import Mathlib

namespace OMA.R_oeis_a302334_R2_H1_R1
open Real

private noncomputable def model (x : ℝ) := x * (log x + log (log x) - 3/4)

/-- Uniform tolerance for the whole family of initial lines. -/
private theorem small :
  ∀ a b : ℝ, a ∈ Set.Icc 0 140 → b ∈ Set.Icc 0 8 → ∀ k : ℕ, k < 19 →
    |(Nat.nth Nat.Prime k:ℝ) - (a - (19-(k:ℝ))*b)| ≤ 120*2^19*(1/2:ℝ)^k := by
  rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩ k hk
  have hc : Nat.count Nat.Prime 67 = 18 := by decide +kernel
  have hn := Nat.nth_count (by decide : Nat.Prime 67)
  rw [hc] at hn
  have hp : Nat.nth Nat.Prime k ≤ 67 :=
    (Nat.nth_monotone Nat.infinite_setOfPred_prime (show k ≤ 18 by omega)).trans_eq hn
  have hp' : (Nat.nth Nat.Prime k : ℝ) ≤ 67 := by exact_mod_cast hp
  have hl : (0:ℝ) ≤ Nat.nth Nat.Prime k := by positivity
  have hd : (k:ℝ) < 19 := by exact_mod_cast hk
  have hs := mul_nonneg (sub_nonneg.mpr hd.le) hb
  have ht := mul_le_mul_of_nonneg_right (show 19-(k:ℝ) ≤ 19 by simp) hb
  have hw : (1/2:ℝ)^18 ≤ (1/2:ℝ)^k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [abs_le]
  constructor <;> linarith

/-- Curvature and endpoint data for linear continuation by the first chord. -/
def H1 : Prop :=
  (∀ x : ℝ, 20 ≤ x → |model (x+2) - 2*model (x+1) + model x| ≤ 1/10) ∧
  model 20 ∈ Set.Icc 0 140 ∧ model 21 - model 20 ∈ Set.Icc 0 8

/-- Lower estimate for the one-based n-th prime. -/
def H2 : Prop := ∀ k : ℕ, 19 ≤ k →
  let n := (k:ℝ)+1
  n * (log n + log (log n) - 1) ≤ (Nat.nth Nat.Prime k:ℝ)

/-- Upper estimate for the one-based n-th prime. -/
def H3 : Prop := ∀ k : ℕ, 19 ≤ k →
  let n := (k:ℝ)+1
  (Nat.nth Nat.Prime k:ℝ) ≤ n * (log n + log (log n) - 1/2)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a302334_R2.H1 := by
  rintro ⟨curv, ha, hb⟩ lo hi
  let line (k : ℕ) := model 20 - (19-(k:ℝ))*(model 21 - model 20)
  let g (k : ℕ) := if k < 19 then line k else model ((k:ℝ)+1)
  refine ⟨g, ?_, ?_⟩
  · intro k
    by_cases h : k < 19
    · have eq (j : ℕ) (hj : j ≤ 20) : g j = line j := by
        by_cases h' : j < 19
        · exact if_pos h'
        have : j = 19 ∨ j = 20 := by omega
        rcases this with rfl | rfl <;> norm_num [g, line]
      rw [eq _ (by omega), eq (k+1) (by omega), eq k (by omega)]
      unfold line
      push_cast
      ring_nf
      norm_num
    · have ht : (19:ℝ) ≤ k := by exact_mod_cast Nat.le_of_not_gt h
      simp only [g, if_neg h, if_neg (show ¬ k+1 < 19 by omega),
        if_neg (show ¬ k+2 < 19 by omega), Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      rw [show (k:ℝ)+2+1 = (k:ℝ)+1+2 by ring]
      exact curv _ (by linarith)
  · intro k
    by_cases h : k < 19
    · simp only [g, if_pos h]
      exact (small _ _ ha hb k h).trans (le_add_of_nonneg_left (by positivity))
    · simp only [g, if_neg h, model]
      apply le_trans _ (le_add_of_nonneg_right (by positivity))
      have hl := lo k (by omega)
      have hu := hi k (by omega)
      dsimp only at hl hu
      rw [abs_le]
      constructor <;> linarith

end OMA.R_oeis_a302334_R2_H1_R1

