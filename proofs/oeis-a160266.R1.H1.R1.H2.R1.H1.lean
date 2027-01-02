import OMAReductions.R_oeis_a160266_R1_H1_R1_H2_R1

private def reaches (k n : ℕ) : Bool :=
  decide (Nat.iterate OMA.S_oeis_a160266.f k (2 * n + 1) = 1)

private def ws : List ℕ := [
  11, 47, 47, 8, 6, 35, 16, 52, 40, 11, 45, 21, 45, 6, 14,
  50, 4, 14, 21, 55, 9, 19, 19, 36, 4, 48, 12, 12, 48, 12,
  19, 53, 7, 7, 7, 14, 41, 17, 46, 22, 10, 29, 10, 7, 15,
  10, 15, 10, 5, 12, 20, 20, 10, 44, 44, 32, 8, 20, 5, 49,
  13, 8, 49, 32, 13, 10, 18, 18, 8, 54, 18, 18, 25, 42, 18
]

private def checkAt (i : ℕ) : Bool :=
  reaches (ws.getD i 0) (305 + 4 * i)

set_option maxHeartbeats 0 in
private theorem checkAll : (List.range 75).all checkAt = true := by
  decide +kernel

private theorem reaches_spec {k n : ℕ} (h : reaches k n = true) :
    Nat.iterate OMA.S_oeis_a160266.f k (2 * n + 1) = 1 := by
  simpa [reaches, decide_eq_true_eq] using h

theorem OMA.solution : OMA.R_oeis_a160266_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi hmod
  generalize hi : (n - 305) / 4 = i
  have hn : n = 305 + 4 * i := by omega
  have hck : checkAt i = true := by
    have hmem : i ∈ List.range 75 := List.mem_range.mpr (by omega)
    exact (List.all_eq_true.mp checkAll) i hmem
  have hreach : reaches (ws.getD i 0) (305 + 4 * i) = true := by
    simpa [checkAt] using hck
  have hk : Nat.iterate OMA.S_oeis_a160266.f (ws.getD i 0) (2 * n + 1) = 1 := by
    rw [hn]
    exact reaches_spec hreach
  exact ⟨ws.getD i 0, hk⟩
