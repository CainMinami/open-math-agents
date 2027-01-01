import OMAReductions.R_Erdos681_erdos_681_R3

/-!
For odd `n ≥ 3` take `k = 1`: `n + 1 = 2 (m + 1)` is even and at least `4`, hence composite,
and every least prime factor `p` of `n + 1` is prime, so `p ≥ 2 > 1 = 1 ^ 2`.
-/

theorem OMA.solution : OMA.R_Erdos681_erdos_681_R3.H2 := by
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn hodd
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  have hn' : 3 ≤ 2 * m + 1 := hn
  refine ⟨1, by norm_num, ⟨by omega, ?_⟩, ?_⟩
  · intro hp
    have h2 : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
    rw [h2] at hp
    rcases hp.eq_two_or_odd with h | h <;> omega
  · intro p hp
    have := hp.1.two_le
    omega
