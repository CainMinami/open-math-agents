import OMAReductions.R_oeis_a375215_c2_R1_H2_R1

lemma h_pow (j : ℕ) (hj : 64 ≤ j) : 100 * j^4 ≤ 2^j := by
  revert hj
  induction j with
  | zero =>
    intro hj
    omega
  | succ k ih =>
    intro hj
    by_cases hk : 64 ≤ k
    · have ih' := ih hk
      have hk5 : 5 ≤ k := by omega
      have hk11 : 11 ≤ k := by omega
      have h_5k : 5 * k ≤ k * k := by nlinarith
      have h1 : 4 * k + 1 ≤ k * k := by omega
      have h_11k : 11 * (k * k) ≤ k * (k * k) := by nlinarith
      have h2 : 6 * (k * k) + (4 * k + 1) ≤ k * (k * k) := by omega
      have h_5k3 : 5 * (k * (k * k)) ≤ k * (k * (k * k)) := by nlinarith
      have h3 : 4 * (k * (k * k)) + (6 * (k * k) + 4 * k + 1) ≤ k * (k * (k * k)) := by omega
      have h_succ_le : (k + 1)^4 ≤ 2 * k^4 := by
        calc (k + 1)^4 = k * (k * (k * k)) + (4 * (k * (k * k)) + (6 * (k * k) + 4 * k + 1)) := by ring
          _ ≤ k * (k * (k * k)) + k * (k * (k * k)) := by omega
          _ = 2 * k^4 := by ring
      calc 100 * (k + 1)^4
        _ ≤ 100 * (2 * k^4) := by gcongr
        _ = 2 * (100 * k^4) := by ring
        _ ≤ 2 * 2^k := by gcongr
        _ = 2^(k + 1) := by rw [mul_comm, ← pow_succ]
    · have hk63 : k = 63 := by omega
      subst hk63
      decide

theorem OMA.solution : OMA.R_oeis_a375215_c2_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a375215_c2_R1_H2_R1.H2
  intro j N x hj hN hx
  have h_sq : (10 * j^2)^2 ≤ 2^j := by
    calc (10 * j^2)^2 = 100 * j^4 := by ring
      _ ≤ 2^j := h_pow j hj
  have h_eq : j + (N - j) = N := by omega
  have h_add : 2^j * 2^(N - j) = 2^N := by rw [← pow_add, h_eq]
  calc (10 * j^2 * 2^(N - j))^2 * x
    _ = (10 * j^2)^2 * (2^(N - j))^2 * x := by ring
    _ ≤ 2^j * (2^(N - j))^2 * x := by gcongr
    _ ≤ 2^j * (2^(N - j))^2 * 2^j := by gcongr
    _ = (2^j * 2^(N - j)) * (2^(N - j) * 2^j) := by ring
    _ = 2^N * 2^N := by rw [h_add, mul_comm (2^(N-j)) (2^j), h_add]
    _ = (2^N)^2 := by ring
