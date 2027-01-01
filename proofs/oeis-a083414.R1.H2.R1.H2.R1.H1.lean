import OMAReductions.R_oeis_a083414_R1_H2_R1_H2_R1

/-!
# Step H1: the range `30 < n ≤ 60`

A finite check by the kernel: for every `n` in the range and every non-prime `k < n`
coprime to `n` there is `1 ≤ i < n` with `i * n + k` prime (the largest `i` needed is `20`).
Primality is decided with `Nat.decidablePrime'`, which the kernel evaluates quickly.
-/

namespace A083414Step

def isP (b : ℕ) : Bool := @decide b.Prime (Nat.decidablePrime' b)

theorem of_isP {b : ℕ} (h : isP b = true) : b.Prime := @of_decide_eq_true _ (Nat.decidablePrime' b) h

theorem isP_of {b : ℕ} (h : b.Prime) : isP b = true := @decide_eq_true _ (Nat.decidablePrime' b) h

def chk : Bool :=
  (List.range 61).all fun n => decide (n ≤ 30) ||
    (List.range n).all fun k => decide (k = 0) || isP k || decide (Nat.gcd k n ≠ 1) ||
      (List.range n).any fun i => decide (1 ≤ i) && isP (i * n + k)

set_option maxRecDepth 100000 in
theorem chk_eq : chk = true := by decide +kernel

end A083414Step

open A083414Step in
theorem OMA.solution : OMA.R_oeis_a083414_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a083414_R1_H2_R1_H2_R1.H1
  intro n h30 h60 k hk1 hkn hkp hcop
  have h := chk_eq
  simp only [chk, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true, Bool.and_eq_true] at h
  rcases h n (by omega) with h1 | h1
  · omega
  · rcases h1 k hkn with ((h2 | h2) | h2) | ⟨i, hi, hi1, hp⟩
    · omega
    · exact absurd (of_isP h2) hkp
    · exact absurd hcop h2
    · exact ⟨i, hi1, hi, of_isP hp⟩
