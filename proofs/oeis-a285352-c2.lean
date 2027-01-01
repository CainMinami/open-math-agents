import OMAStatements.S_oeis_a285352_c2

open Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285352_c2.main) := by
  rintro ⟨w, a, m, _, pos, ⟨_, upper⟩, lim, _⟩
  have lower : (1 : ℝ) ≤ m := by
    apply ge_of_tendsto lim
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    obtain ⟨ha, _, hc⟩ := pos n hn
    have h := Finset.card_filter_le (Finset.range (a n - 1)) (fun i => w i = 0)
    rw [hc, Finset.card_range] at h
    have hna : n ≤ a n := by omega
    change (1 : ℝ) ≤ (a n : ℝ) / n
    rw [le_div_iff₀ (show (0 : ℝ) < n by exact_mod_cast (show 0 < n by omega)), one_mul]
    exact_mod_cast hna
  linarith
