import OMAStatements.S_oeis_a285303_c2

open Filter Topology

private theorem position_limit {a : ℕ → ℕ} {m : ℝ}
    (ha : StrictMonoOn a (Set.Ici 1)) (hpos : 1 ≤ a 1)
    (ht : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m)) :
    1 ≤ m := by
  have lower (n : ℕ) (hn : 1 ≤ n) : n ≤ a n := by
    induction n, hn using Nat.le_induction with
    | base => exact hpos
    | succ k hk ih =>
      exact lt_of_le_of_lt ih (ha hk (Nat.le_succ_of_le hk) (Nat.lt_succ_self k))
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  exact (one_le_div hp).mpr (by exact_mod_cast lower n hn)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285303_c2.main) := by
  rintro ⟨a, m, ha, hr, ⟨_, hu⟩, ht, _⟩
  have hmem : a 1 ∈ OMA.S_oeis_a285303_c2.positions := by
    rw [← hr]
    exact ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩
  exact (not_lt_of_ge (position_limit ha hmem.1 ht)) (hu.trans (by norm_num))
