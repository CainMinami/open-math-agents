import OMAReductions.R_oeis_a391205_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @sashaMSU
/-! The first seven powers suffice in this interval, including after any
decimal shift. None of the sparsity or separation hypotheses are needed. -/
open OMA.R_oeis_a391205_R2

namespace Seven

def hit (n : ℕ) : Bool :=
  n % 10 == 0 || (List.range 8).any fun k =>
    (List.range 20).any fun j => n^k / 10^j % 10 == 7

set_option maxRecDepth 4096 in
lemma verified : ((List.range 310).all fun i => hit (311+i)) = true := by decide +kernel

theorem shifted (m : ℕ) (lo : 310 < m) (hi : m ≤ 620) (h : m % 10 ≠ 0) :
    ∃ k ≤ 7, ∀ s : ℕ, 7 ∈ Nat.digits 10 ((10^s * m)^k) := by
  have e := List.all_eq_true.mp verified (m-311) (List.mem_range.mpr (by omega))
  change hit (311+(m-311)) = true at e
  rw [show 311+(m-311) = m by omega] at e
  simp only [hit, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range] at e
  obtain ⟨k, hk, j, _, hj⟩ := e.resolve_left h
  exact ⟨k, by omega, fun s => (shift m s k).mpr (seven_at hj)⟩

end Seven

theorem OMA.solution : OMA.R_oeis_a391205_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m lo hi h _ _ _ _ _ _
  obtain ⟨k, hk, he⟩ := Seven.shifted m lo hi h
  exact ⟨k, by omega, by simpa using he 0⟩
