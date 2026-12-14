import FormalConjectures.ErdosProblems.«1035»

/-!
# Reduction for Erdős Problem 1035

We unconditionally prove that every simple graph `G` on `Fin (2 ^ n)` has vertex degrees
strictly below `2 ^ n`, which vacuously discharges all small dimensions `n ≤ 2` whenever
`c ≤ 1 / 4` (since `(1 - c) * 2 ^ n ≥ 2 ^ n - 1`).
We then split the open regime `n ≥ 3` by the parity of the dimension `n`:
* `H1`: even dimensions `n ≥ 4`,
* `H2`: odd dimensions `n ≥ 3`.
-/

namespace OMA.R_Erdos1035_erdos_1035_R4

private lemma vacuous_of_small_dim {c : ℝ} {n : ℕ}
    (hc : c * (2 : ℝ) ^ n ≤ 1)
    (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj]
    (hdeg : ∀ v, (G.degree v : ℝ) > (1 - c) * (2 : ℝ) ^ n) : False := by
  have hpos : 0 < 2 ^ n := Nat.pow_pos (by norm_num)
  let v0 : Fin (2 ^ n) := ⟨0, hpos⟩
  have hlt : G.degree v0 < 2 ^ n := by
    simpa [Fintype.card_fin] using G.degree_lt_card_verts v0
  have hle_nat : G.degree v0 + 1 ≤ 2 ^ n := hlt
  have hle_real : (G.degree v0 : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast hle_nat
  have hv := hdeg v0
  linarith

def H1 : Prop :=
  ∃ c > (0 : ℝ), ∀ n : ℕ, 3 ≤ n → Even n →
    ∀ (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj],
      (∀ v, (G.degree v : ℝ) > (1 - c) * (2 : ℝ) ^ n) →
        (SimpleGraph.hypercube n).IsContained G

def H2 : Prop :=
  ∃ c > (0 : ℝ), ∀ n : ℕ, 3 ≤ n → Odd n →
    ∀ (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj],
      (∀ v, (G.degree v : ℝ) > (1 - c) * (2 : ℝ) ^ n) →
        (SimpleGraph.hypercube n).IsContained G

theorem main : H1 → H2 → type_of% @Erdos1035.erdos_1035 := by
  rintro ⟨c1, hc1, h1⟩ ⟨c2, hc2, h2⟩
  refine ⟨min (1 / 4) (min c1 c2), by positivity, fun n G _ hdeg => ?_⟩
  set c : ℝ := min (1 / 4) (min c1 c2)
  have hc_le_quarter : c ≤ 1 / 4 := min_le_left _ _
  have hc_le_c1 : c ≤ c1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hc_le_c2 : c ≤ c2 := le_trans (min_le_right _ _) (min_le_right _ _)
  by_cases hn : n < 3
  · have hpow : (2 : ℝ) ^ n ≤ 4 := by
      have hnat : 2 ^ n ≤ 4 := by
        interval_cases n <;> decide
      exact_mod_cast hnat
    have hmul : c * (2 : ℝ) ^ n ≤ 1 := by
      calc c * (2 : ℝ) ^ n ≤ (1 / 4) * 4 := by
            have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
            nlinarith
        _ = 1 := by norm_num
    exact False.elim (vacuous_of_small_dim hmul G hdeg)
  · have hn3 : 3 ≤ n := by omega
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    rcases Nat.even_or_odd n with hev | hodd
    · apply h1 n hn3 hev G
      intro v
      have hv := hdeg v
      have hmono : (1 - c1) * (2 : ℝ) ^ n ≤ (1 - c) * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (by linarith) h2pos
      linarith
    · apply h2 n hn3 hodd G
      intro v
      have hv := hdeg v
      have hmono : (1 - c2) * (2 : ℝ) ^ n ≤ (1 - c) * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (by linarith) h2pos
      linarith

end OMA.R_Erdos1035_erdos_1035_R4
