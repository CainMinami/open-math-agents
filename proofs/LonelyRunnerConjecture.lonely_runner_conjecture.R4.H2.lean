import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R4

/-
# Sharp Lacunary Nested-Interval Theorem for the Lonely Runner Conjecture

Proves the lacunary speed regime (`H2`: `4 ≤ k`, `0 < v 0 < ... < v (k - 1)`,
`2 * k * v_i ≤ (k - 1) * v_{i+1}`) with gap `1 / (k + 1)`.

Proof: Inductively construct nested closed intervals `I_j = [a_j, b_j]` of length
`b_j - a_j = (k - 1) / ((k + 1) * v_j)` such that every `t ∈ I_j` satisfies
`dist ((t * v_i : ℝ) : UnitAddCircle) 0 ≥ 1 / (k + 1)` for all `i ≤ j`.
At step `j → j + 1`, the scaled interval `[a_j * v_{j+1}, b_j * v_{j+1}]` has length
`((k - 1) / (k + 1)) * (v_{j+1} / v_j) ≥ 2k / (k + 1) = 1 + (k - 1) / (k + 1)`, hence contains
a full good interval `[m + 1/(k+1), m + k/(k+1)]` with `m = ⌈a_j * v_{j+1} - 1/(k+1)⌉`.
-/

open LonelyRunnerConjecture
open OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R4

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R4.H2 := by
  intro k hk v hpos hmono hlac
  let δ : ℝ := 1 / ((k + 1 : ℕ) : ℝ)
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hlen_pos : 0 < 1 - 2 * δ := by
    dsimp only [δ]
    have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [h1]
    have : 2 * (1 / ((k : ℝ) + 1)) = 2 / ((k : ℝ) + 1) := by ring
    rw [this, sub_pos, div_lt_one (by linarith)]
    linarith
  -- Construct nested intervals I_j = [a_j, b_j] for all j < k
  have hnest : ∀ j : ℕ, ∀ (hj : j < k),
      ∃ a b : ℝ, 0 ≤ a ∧
        b - a = (1 - 2 * δ) / v ⟨j, hj⟩ ∧
        ∀ (i : Fin k), i.1 ≤ j → ∀ t : ℝ, a ≤ t → t ≤ b →
          dist ((t * v i : ℝ) : UnitAddCircle) 0 ≥ δ := by
    intro j
    induction j with
    | zero =>
      intro h0
      let v0 := v ⟨0, h0⟩
      have hv0 : 0 < v0 := hpos ⟨0, h0⟩
      let a : ℝ := δ / v0
      let b : ℝ := (1 - δ) / v0
      refine ⟨a, b, div_nonneg hδ_pos.le hv0.le, ?_, ?_⟩
      · dsimp only [a, b]; ring
      · intro i hi t hta htb
        have hi0 : i = ⟨0, h0⟩ := Fin.ext (by dsimp only; omega)
        subst hi0
        have hlo : ((0 : ℤ) : ℝ) + δ ≤ t * v0 := by
          push_cast
          have := mul_le_mul_of_nonneg_right hta hv0.le
          have ha_mul : a * v0 = δ := div_mul_cancel₀ δ hv0.ne'
          linarith
        have hhi : t * v0 ≤ ((0 : ℤ) : ℝ) + (1 - δ) := by
          push_cast
          have := mul_le_mul_of_nonneg_right htb hv0.le
          have hb_mul : b * v0 = 1 - δ := div_mul_cancel₀ (1 - δ) hv0.ne'
          linarith
        exact dist_coe_zero_ge_of_Icc_r4 0 hlo hhi
    | succ j ih =>
      intro hj1
      obtain ⟨a, b, ha0, hlen, hgood⟩ := ih (by omega)
      let vj := v ⟨j, by omega⟩
      let vj1 := v ⟨j + 1, hj1⟩
      have hvj : 0 < vj := hpos ⟨j, by omega⟩
      have hvj1 : 0 < vj1 := hpos ⟨j + 1, hj1⟩
      have hgap : 2 * (k : ℝ) * vj ≤ ((k : ℝ) - 1) * vj1 := hlac j hj1
      -- Show (b - a) * vj1 ≥ 2 - 2 * δ = 1 + (1 - 2 * δ)
      have hscaled_len : 2 - 2 * δ ≤ (b - a) * vj1 := by
        rw [hlen, show (1 - 2 * δ) / vj * vj1 = (1 - 2 * δ) * vj1 / vj by ring,
          le_div_iff₀ hvj]
        have h1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        have h1_ne : (k : ℝ) + 1 ≠ 0 := by
          have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        have h12 : 1 - 2 * δ = ((k : ℝ) - 1) / ((k : ℝ) + 1) := by
          dsimp only [δ]; rw [h1]; field_simp; ring
        have h22 : 2 - 2 * δ = 2 * (k : ℝ) / ((k : ℝ) + 1) := by
          dsimp only [δ]; rw [h1]; field_simp; ring
        rw [h12, h22]
        have hpos1 : (0 : ℝ) < (k : ℝ) + 1 := by
          have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hpos1]
        exact hgap
      -- Pick integer m = ⌈a * vj1 - δ⌉
      let m : ℤ := ⌈a * vj1 - δ⌉
      have hm_lo : a * vj1 - δ ≤ (m : ℝ) := Int.le_ceil _
      have hm_hi : (m : ℝ) < a * vj1 - δ + 1 := Int.ceil_lt_add_one _
      let a' : ℝ := ((m : ℝ) + δ) / vj1
      let b' : ℝ := ((m : ℝ) + (1 - δ)) / vj1
      have ha_le : a ≤ a' := by rw [le_div_iff₀ hvj1]; linarith
      have hb_le : b' ≤ b := by rw [div_le_iff₀ hvj1]; linarith
      refine ⟨a', b', le_trans ha0 ha_le, ?_, ?_⟩
      · dsimp only [a', b']; ring
      · intro i hi t hta' htb'
        by_cases hij : i.1 ≤ j
        · exact hgood i hij t (le_trans ha_le hta') (le_trans htb' hb_le)
        · have hi_eq : i = ⟨j + 1, hj1⟩ := Fin.ext (by dsimp only; omega)
          subst hi_eq
          have hlo : (m : ℝ) + δ ≤ t * vj1 := by
            have := mul_le_mul_of_nonneg_right hta' hvj1.le
            have ha'_mul : a' * vj1 = (m : ℝ) + δ := div_mul_cancel₀ _ hvj1.ne'
            linarith
          have hhi : t * vj1 ≤ (m : ℝ) + (1 - δ) := by
            have := mul_le_mul_of_nonneg_right htb' hvj1.le
            have hb'_mul : b' * vj1 = (m : ℝ) + (1 - δ) := div_mul_cancel₀ _ hvj1.ne'
            linarith
          exact dist_coe_zero_ge_of_Icc_r4 m hlo hhi
  obtain ⟨a, b, ha0, hlen, hgood⟩ := hnest (k - 1) (by omega)
  have hab : a ≤ b := by
    have hv_last : 0 < v ⟨k - 1, by omega⟩ := hpos ⟨k - 1, by omega⟩
    have hpos_div : 0 < (1 - 2 * δ) / v ⟨k - 1, by omega⟩ := div_pos hlen_pos hv_last
    linarith
  exact ⟨a, ha0, fun i => hgood i (by have := i.2; omega) a le_rfl hab⟩
