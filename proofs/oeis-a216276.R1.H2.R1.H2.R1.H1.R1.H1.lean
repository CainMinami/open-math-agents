import OMAReductions.R_oeis_a216276_R1_H2_R1_H2_R1_H1_R1

-- Credit: @qwe75983 with OpenAI Codex
-- Source: https://oeis.org/A216276

-- A single base witnesses failure of the Carmichael congruence for
-- every composite in this interval, including the base-2 pseudoprime 341.
private theorem witness503 {a : ℕ} (lo : 300 < a) (hi : a ≤ 450) (hc : ¬ a.Prime) :
    Nat.Coprime 503 a ∧ ¬ Nat.ModEq a (503 ^ (a - 1)) 1 := by
  have table : ∀ i : Fin 150,
      let m := 301 + i.val
      m.Prime ∨ (Nat.Coprime 503 m ∧ ¬ Nat.ModEq m (503 ^ (m - 1)) 1) := by
    decide +kernel
  have cert := table ⟨a - 301, by omega⟩
  dsimp only at cert
  rw [show 301 + (a - 301) = a by omega] at cert
  exact cert.resolve_left hc

theorem OMA.solution : OMA.R_oeis_a216276_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro a lo hi ha
  obtain ⟨cop, bad⟩ := witness503 lo hi ha.2.1
  exact (bad (ha.2.2 503 cop)).elim
