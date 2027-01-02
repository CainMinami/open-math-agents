import OMAReductions.R_oeis_a242433_R1
import Mathlib

/-!
The Landau-Ramanujan partial products increase. Each factor is at most
`n^2/(n^2-1)`, and these telescope, so the products stay below `2`.
-/

open Filter Topology

private lemma step_prod (c : ℕ → ℝ) (N : ℕ) :
    ∏ p ∈ (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧ p % 4 = 3), c p =
      (∏ p ∈ (Finset.range N).filter (fun p : ℕ => p.Prime ∧ p % 4 = 3), c p) *
        (if N.Prime ∧ N % 4 = 3 then c N else 1) := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.prod_insert (by simp), mul_comm]
  · rw [mul_one]

private lemma base_bounds (n : ℕ) (hn : 2 ≤ n) :
    0 < 1 - 1 / (n : ℝ) ^ 2 ∧ 1 - 1 / (n : ℝ) ^ 2 ≤ 1 := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hpos : 0 < 1 / (n : ℝ) ^ 2 := by positivity
  have hlt : 1 / (n : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  constructor <;> linarith

private lemma one_le_fac (n : ℕ) (hn : 2 ≤ n) :
    1 ≤ (1 - 1 / (n : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos (base_bounds n hn).1 (base_bounds n hn).2
    (by norm_num)

private lemma fac_le (n : ℕ) (hn : 2 ≤ n) :
    (1 - 1 / (n : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) ≤ (1 - 1 / (n : ℝ) ^ 2)⁻¹ := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_ge (base_bounds n hn).1 (base_bounds n hn).2
    (by norm_num)

private lemma prod_nonneg' (N : ℕ) :
    0 ≤ ∏ p ∈ (Finset.range N).filter (fun p : ℕ => p.Prime ∧ p % 4 = 3),
      (1 - 1 / (p : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) :=
  Finset.prod_nonneg fun p hp =>
    zero_le_one.trans (one_le_fac p (Finset.mem_filter.mp hp).2.1.two_le)

private lemma telescope (x : ℝ) (hx : 2 ≤ x) :
    2 * (x - 1) / x * (1 - 1 / x ^ 2)⁻¹ = 2 * (x + 1 - 1) / (x + 1) := by
  have h0 : x ≠ 0 := by positivity
  have h1 : x - 1 ≠ 0 := (by linarith : (0 : ℝ) < x - 1).ne'
  have h2 : x + 1 ≠ 0 := by positivity
  have e : 1 - 1 / x ^ 2 = (x - 1) * (x + 1) / x ^ 2 := by
    field_simp
    ring
  rw [e, inv_div]
  field_simp
  ring

private lemma prod_bound (N : ℕ) (hN : 2 ≤ N) :
    ∏ p ∈ (Finset.range N).filter (fun p : ℕ => p.Prime ∧ p % 4 = 3),
      (1 - 1 / (p : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) ≤ 2 * ((N : ℝ) - 1) / N := by
  induction N, hN using Nat.le_induction with
  | base =>
    rw [Finset.prod_eq_one]
    · norm_num
    · intro p hp
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
      have h2 := (Finset.mem_filter.mp hp).2.1.two_le
      exact absurd h2 (by omega)
  | succ N hN ih =>
    rw [step_prod]
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hinv : 1 ≤ (1 - 1 / (N : ℝ) ^ 2)⁻¹ :=
      (one_le_inv₀ (base_bounds N hN).1).mpr (base_bounds N hN).2
    have key := telescope (N : ℝ) hN'
    push_cast
    rw [← key]
    have hpos : 0 ≤ 2 * ((N : ℝ) - 1) / N := by
      apply div_nonneg <;> linarith
    split_ifs with h
    · exact mul_le_mul ih (fac_le N hN) (zero_le_one.trans (one_le_fac N hN)) hpos
    · rw [mul_one]
      exact ih.trans (le_mul_of_one_le_right hpos hinv)

theorem OMA.solution : OMA.R_oeis_a242433_R1.H2 := by
  have hmono : Monotone (fun N : ℕ => 1 / Real.sqrt 2 *
      ∏ p ∈ (Finset.range N).filter (fun p : ℕ => p.Prime ∧ p % 4 = 3),
        (1 - 1 / (p : ℝ) ^ 2) ^ (-(1 / 2 : ℝ))) := by
    apply monotone_nat_of_le_succ
    intro N
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [step_prod]
    split_ifs with h
    · exact le_mul_of_one_le_right (prod_nonneg' N) (one_le_fac N h.1.two_le)
    · rw [mul_one]
  have hbdd : BddAbove (Set.range (fun N : ℕ => 1 / Real.sqrt 2 *
      ∏ p ∈ (Finset.range N).filter (fun p : ℕ => p.Prime ∧ p % 4 = 3),
        (1 - 1 / (p : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)))) := by
    refine ⟨1 / Real.sqrt 2 * 2, ?_⟩
    rintro _ ⟨N, rfl⟩
    dsimp only
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases lt_or_ge N 2 with hN | hN
    · rw [Finset.prod_eq_one]
      · norm_num
      · intro p hp
        have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
        have h2 := (Finset.mem_filter.mp hp).2.1.two_le
        exact absurd h2 (by omega)
    · refine (prod_bound N hN).trans ?_
      have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
      rw [div_le_iff₀ (by positivity)]
      linarith
  exact ⟨_, tendsto_atTop_ciSup hmono hbdd⟩
