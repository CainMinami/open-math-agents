import OMAReductions.R_oeis_a078506_R1

-- Credit: @sashaMSU
open Filter Topology
theorem OMA.solution : OMA.R_oeis_a078506_R1.H2 := by
  intro a ha
  let f (k : ℕ) := 1 / (a k : ℝ)
  let S (n : ℕ) := ∑ k ∈ Finset.range n, f k
  have pos (k : ℕ) : 0 ≤ f k := by unfold f; positivity
  have bound (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : n ≤ m) :
      S m + 24 / (m : ℝ) ≤ S n + 24 / (n : ℝ) := by
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      apply le_trans _ ih
      have ha' : ((m : ℝ) + 1)^2 ≤ 24 * a m := by exact_mod_cast ha m
      have hp : (0 : ℝ) < a m := by nlinarith [show (0 : ℝ) ≤ m by positivity]
      have h : 0 < m := by omega
      simp only [S, Finset.sum_range_succ, Nat.cast_succ, f, add_assoc]
      apply add_le_add_right
      field_simp
      nlinarith [show (0 : ℝ) ≤ m by positivity]
  have upper (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : n ≤ m) :
      S m ≤ S n + 24 / (n : ℝ) :=
    (le_add_of_nonneg_right (by positivity)).trans (bound n hn m hm)
  have sm : Summable f := by
    apply summable_of_sum_range_le (c := S 1 + 24 / (↑(1 : ℕ) : ℝ)) pos
    intro m
    by_cases h : 1 ≤ m
    · exact upper 1 le_rfl m h
    · have : m = 0 := by omega
      simp [this, S, f]
      positivity
  refine ⟨_, sm.hasSum, ?_⟩
  intro n hn
  have lo : S n ≤ ∑' k, f k := sm.sum_le_tsum _ (fun k _ => pos k)
  have hi : ∑' k, f k ≤ S n + 24 / (n : ℝ) :=
    le_of_tendsto sm.hasSum.tendsto_sum_nat (eventually_atTop.2 ⟨n, upper n hn⟩)
  change (n : ℝ) * |S n - ∑' k, f k| ≤ 24
  rw [abs_of_nonpos (sub_nonpos.mpr lo), mul_comm, ← le_div_iff₀ (by positivity : (0 : ℝ) < n)]
  linarith
