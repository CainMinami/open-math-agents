import OMAReductions.R_oeis_a317190_R1_H2_R1_H1_R1

/-!
Separate the row and column statistics from the even antidiagonals.
Adding a binary signal can erase at most two units of variation per hit,
since only the incident edges can change. Thus it suffices to estimate
the two axial families together and the diagonal family alone, without
any estimate of their correlations. The proposed bounds in H2 and H3
leave a margin of 1/30 per index.
-/

namespace OMA.R_oeis_a317190_R1_H2_R1_H1_R1_H3_R1

open Finset Filter OMA.S_oeis_a317190

/-- Deterministic stability of total variation under a binary perturbation. -/
def H1 : Prop :=
  ∀ (x : ℕ → ℝ) (C : ℕ → Prop) [DecidablePred C] (t : ℕ),
    let d := fun n => x n + (if C n then (1 : ℝ) else 0)
    (∑ n ∈ Ico 1 t, |x (n+1) - x n|) ≤
      (∑ n ∈ Ico 1 t, |d (n+1) - d n|) + 2 * (((Icc 1 t).filter C).card : ℝ)

/-- Variation of the count from earlier cells on the row and column alone. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ → ℕ, (∀ r c, IsLeast {v : ℕ | ¬ Forbidden a r c v} (a r c)) →
    ∀ v : ℕ,
      let x := fun n : ℕ => (if ∃ r < n, a r n = v then (1 : ℝ) else 0) +
        (if ∃ k < n, a n k = v then 1 else 0)
      ∀ᶠ t : ℕ in atTop, 8 * (t : ℝ) ≤ 15 * ∑ n ∈ Ico 1 t, |x (n+1) - x n|

/-- Upper density bound for hits below the diagonal on even antidiagonals. -/
def H3 : Prop :=
  ∀ a : ℕ → ℕ → ℕ, (∀ r c, IsLeast {v : ℕ | ¬ Forbidden a r c v} (a r c)) →
    ∀ v : ℕ, ∀ᶠ t : ℕ in atTop,
      4 * ((Icc 1 t).filter (fun n => ∃ k < n, a (2*n-k) k = v)).card ≤ t

theorem main : H1 → H2 → H3 → OMA.R_oeis_a317190_R1_H2_R1_H1_R1.H3 := by
  intro stab axial diagonal a _ ha v
  let x := fun n : ℕ => (if ∃ r < n, a r n = v then (1 : ℝ) else 0) +
    (if ∃ k < n, a n k = v then 1 else 0)
  let C := fun n : ℕ => ∃ k < n, a (2*n-k) k = v
  refine ⟨1/30, by norm_num, ?_⟩
  filter_upwards [axial a ha v, diagonal a ha v] with t hx hc
  have hc' : 4 * (((Icc 1 t).filter C).card : ℝ) ≤ (t : ℝ) := by exact_mod_cast hc
  have hs := stab x C t
  dsimp only [x, C] at hs hc' hx ⊢
  linarith only [hx, hs, hc']

end OMA.R_oeis_a317190_R1_H2_R1_H1_R1_H3_R1
