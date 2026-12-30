import OMAStatements.S_oeis_a140356_c2
import Mathlib

-- Credit: @TataSatyaPratheek
-- Proof (own). The row sum is Σ_m 1/C(n,m) - (1/e) Σ_m 1/T(n,m).
-- (1) For n = N + 4 the terms m = 0, n give 1, the terms m = 1, n - 1 give 1/n, and for
--     2 ≤ m ≤ n - 2 one has C(n,m) ≥ C(n,2) = n(n-1)/2 (unimodality), so the N + 1 middle terms
--     add up to at most 2/n. Hence 2 ≤ Σ_m 1/C(n,m) ≤ 2 + 4/n, and the sum tends to 2.
-- (2) Σ_m 1/T(n,m) = Σ_{k ≤ n/2} 1/k! + Σ_{k < n - n/2} 1/k! (reflect the second half), and both
--     partial sums of the exponential series tend to e. So the row sum tends to 2 - (e + e)/e = 0.

namespace W83a140356

open OMA.S_oeis_a140356_c2 Filter Topology Finset
open scoped Nat

/-! ### Part 1: the reciprocal binomial sum -/

theorem choose_two_le_aux (n : ℕ) : ∀ m, 2 ≤ m → m ≤ n / 2 → n.choose 2 ≤ n.choose m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ k hk ih =>
    intro hk1
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem choose_two_le (n m : ℕ) (h1 : 2 ≤ m) (h2 : m + 2 ≤ n) : n.choose 2 ≤ n.choose m := by
  by_cases hm : m ≤ n / 2
  · exact choose_two_le_aux n m h1 hm
  · rw [← Nat.choose_symm (by omega : m ≤ n)]
    exact choose_two_le_aux n (n - m) (by omega) (by omega)

noncomputable def S (n : ℕ) : ℝ := ∑ m ∈ range (n + 1), 1 / (n.choose m : ℝ)

theorem S_bounds (N : ℕ) : 2 ≤ S (N + 4) ∧ S (N + 4) ≤ 2 + 4 / ((N + 4 : ℕ) : ℝ) := by
  set n := N + 4 with hn
  have hsplit : S n = (∑ i ∈ range (N + 1), 1 / (n.choose (i + 2) : ℝ)) + 1 / (n.choose 1 : ℝ) +
      1 / (n.choose 0 : ℝ) + 1 / (n.choose (N + 3) : ℝ) + 1 / (n.choose (N + 4) : ℝ) := by
    unfold S
    rw [show n + 1 = N + 3 + 1 + 1 by omega, sum_range_succ, sum_range_succ, sum_range_succ',
      sum_range_succ']
  have c0 : n.choose 0 = 1 := Nat.choose_zero_right n
  have c1 : n.choose 1 = n := Nat.choose_one_right n
  have c3 : n.choose (N + 3) = n := by
    rw [hn, show N + 4 = (N + 3) + 1 by omega, Nat.choose_succ_self_right]
  have c4 : n.choose (N + 4) = 1 := by rw [hn]; exact Nat.choose_self _
  have hnpos : (0 : ℝ) < n := by rw [hn]; positivity
  -- the middle terms
  have hC2 : n.choose 2 * 2 = n * (N + 3) := by
    rw [Nat.choose_two_right, Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_pred_self n)),
      show n - 1 = N + 3 by omega]
  have hC2pos : (0 : ℝ) < (n.choose 2 : ℝ) := by
    have : 0 < n.choose 2 := Nat.choose_pos (by omega)
    exact_mod_cast this
  have hC2R : (n.choose 2 : ℝ) * 2 = (n : ℝ) * ((N : ℝ) + 3) := by exact_mod_cast hC2
  have hmid_le : ∑ i ∈ range (N + 1), 1 / (n.choose (i + 2) : ℝ) ≤ 2 / (n : ℝ) := by
    calc ∑ i ∈ range (N + 1), 1 / (n.choose (i + 2) : ℝ)
        ≤ ∑ _i ∈ range (N + 1), 1 / (n.choose 2 : ℝ) := by
          apply sum_le_sum
          intro i hi
          rw [mem_range] at hi
          apply one_div_le_one_div_of_le hC2pos
          exact_mod_cast choose_two_le n (i + 2) (by omega) (by omega)
      _ = ((N : ℝ) + 1) / (n.choose 2 : ℝ) := by
          rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 / (n : ℝ) := by
          rw [div_le_div_iff₀ hC2pos hnpos]
          have hnR : (n : ℝ) = (N : ℝ) + 4 := by rw [hn]; push_cast; ring
          nlinarith
  have hmid_nonneg : 0 ≤ ∑ i ∈ range (N + 1), 1 / (n.choose (i + 2) : ℝ) := by
    apply sum_nonneg; intro i _; positivity
  rw [hsplit, c0, c1, c3, c4]
  push_cast
  have h1n : 0 ≤ 1 / (n : ℝ) := by positivity
  constructor
  · linarith
  · have : 1 / (n : ℝ) + 1 / (n : ℝ) + 2 / (n : ℝ) = 4 / (n : ℝ) := by ring
    linarith

theorem tendsto_S : Tendsto S atTop (𝓝 2) := by
  have hup : Tendsto (fun n : ℕ => 2 + 4 / (n : ℝ)) atTop (𝓝 2) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · filter_upwards [eventually_ge_atTop 4] with n hn
    obtain ⟨N, rfl⟩ : ∃ N, n = N + 4 := ⟨n - 4, by omega⟩
    exact (S_bounds N).1
  · filter_upwards [eventually_ge_atTop 4] with n hn
    obtain ⟨N, rfl⟩ : ∃ N, n = N + 4 := ⟨n - 4, by omega⟩
    exact (S_bounds N).2

/-! ### Part 2: the reciprocal triangle sum -/

noncomputable def E (N : ℕ) : ℝ := ∑ k ∈ range N, 1 / (k ! : ℝ)

theorem tendsto_E : Tendsto E atTop (𝓝 (Real.exp 1)) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
  have he : NormedSpace.exp (1 : ℝ) = Real.exp 1 := (congrFun Real.exp_eq_exp_ℝ 1).symm
  rw [he] at h
  have h2 := h.tendsto_sum_nat
  show Tendsto (fun N => ∑ k ∈ range N, 1 / (k ! : ℝ)) atTop (𝓝 (Real.exp 1))
  simpa [one_pow] using h2

theorem sumT (n : ℕ) :
    ∑ m ∈ range (n + 1), 1 / (triangle n m : ℝ) = E (n / 2 + 1) + E (n - n / 2) := by
  rw [← sum_range_add_sum_Ico _ (show n / 2 + 1 ≤ n + 1 by omega)]
  congr 1
  · apply sum_congr rfl
    intro m hm
    rw [mem_range] at hm
    simp [triangle, show m ≤ n / 2 by omega]
  · rw [sum_Ico_eq_sum_range, show n + 1 - (n / 2 + 1) = n - n / 2 by omega, E,
      ← sum_range_reflect (fun j => 1 / (j ! : ℝ)) (n - n / 2)]
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    have e1 : ¬ (n / 2 + 1 + k ≤ n / 2) := by omega
    have e2 : n - (n / 2 + 1 + k) = n - n / 2 - 1 - k := by omega
    simp only [triangle, if_neg e1, e2]

/-! ### The limit -/

theorem rowSum_eq (n : ℕ) :
    rowSum n = S n - 1 / Real.exp 1 * (E (n / 2 + 1) + E (n - n / 2)) := by
  rw [← sumT, rowSum, S, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  rw [summand, one_div_mul_one_div]

theorem solution_main : conjecture := by
  have hne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have h1 : Tendsto (fun n : ℕ => E (n / 2 + 1)) atTop (𝓝 (Real.exp 1)) :=
    tendsto_E.comp (tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun n hn => by omega⟩)
  have h2 : Tendsto (fun n : ℕ => E (n - n / 2)) atTop (𝓝 (Real.exp 1)) :=
    tendsto_E.comp (tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun n hn => by omega⟩)
  have hlim := tendsto_S.sub ((h1.add h2).const_mul (1 / Real.exp 1))
  have hval : (2 : ℝ) - 1 / Real.exp 1 * (Real.exp 1 + Real.exp 1) = 0 := by
    rw [div_mul_eq_mul_div, one_mul, ← two_mul, mul_div_assoc, div_self hne, mul_one, sub_self]
  rw [hval] at hlim
  unfold conjecture
  refine hlim.congr' (Eventually.of_forall fun n => ?_)
  rw [rowSum_eq]

end W83a140356

theorem OMA.solution : type_of% @OMA.S_oeis_a140356_c2.main := W83a140356.solution_main
