import OMAReductions.R_oeis_a187714_R1_H2_R1_H1_R1_H2_R1

-- Source: Arkadiusz Wesolowski's conjecture in https://oeis.org/A187714.
-- Credit: @gdyan2022 (statement), @loopstudioapp and @dreadloop
-- (reductions), @walterreade (interval splits).
-- For m = 303 + 12i take the first positive e with m * 2^e - 1 prime.
private def exponents : List ℕ :=
  [3,2,1,1,1,2,2,1,1,1,8,4,2,3,1,2,2,1,5,1,15,1,2,11,1]

private abbrev test (m e : ℕ) : Prop :=
  let p := m * 2 ^ e - 1
  1 ≤ e ∧ 2 ≤ p ∧ p.gcd (Nat.factorial p.sqrt) = 1

set_option maxRecDepth 8192 in
private theorem cert : (List.range 25).all
    (fun i => decide (test (303 + 12*i) (exponents.getD i 0))) = true := by
  decide +kernel

private theorem prime_of_test {m e : ℕ} (h : test m e) : (m * 2 ^ e - 1).Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨h.2.1, ?_⟩
  intro d hd hle hdvd
  have hm := Nat.dvd_gcd hdvd (Nat.dvd_factorial (by omega : 0 < d) hle)
  rw [h.2.2, Nat.dvd_one] at hm
  omega

theorem OMA.solution : OMA.R_oeis_a187714_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro m lo hi _ div3 rem4 riesel
  let i := (m - 303) / 12
  have hi' : i < 25 := by dsimp [i]; omega
  have h := of_decide_eq_true (List.all_eq_true.1 cert i (List.mem_range.2 hi'))
  rw [show 303 + 12*i = m by dsimp [i]; omega] at h
  exact (riesel.2 _ h.1).2 (prime_of_test h)
