import OMAReductions.R_oeis_a268507_R2_H2_R1_H1_R1_H2_R1

-- Source: https://oeis.org/A268507, first claim in (i).
-- Credit: @keiichisince1986-bot (statement), @perturbedmuffin and
-- @pRizz (reductions), @walterreade (interval splits).
-- For n = 1135 + 24*i take the largest eligible c for which 3*n - c²
-- is positive and has no prime divisor congruent to 3 modulo 4.
private def choices : List ℕ :=
  [58,58,59,58,59,58,61,62,62,58,64,64,64,65,64,65,67,68,67,68,68,70,70,
   71,70,71,70,73,70,74,74,71,74,76,74,76,77,76,77,73,77,79,80,80,80,79]

private def valid (n c : ℕ) : Bool :=
  decide (c^2 < 3*n ∧ 12*n ≤ 5*c^2) &&
    (3*n-c^2).primeFactorsList.all (fun q => decide (q % 4 ≠ 3))

set_option maxRecDepth 4096 in
private theorem cert :
    (List.range 46).all (fun i => valid (1135 + 24*i) (choices.getD i 0)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a268507_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro n lo hi _ residue
  let i := n / 24 - 47
  have hi' : i < 46 := by dsimp [i]; omega
  have h := List.all_eq_true.1 cert i (List.mem_range.2 hi')
  change valid (1135 + 24*i) (choices.getD i 0) = true at h
  rw [show 1135 + 24*i = n by dsimp [i]; omega] at h
  unfold valid at h
  obtain ⟨bounds, factors⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hlo, hhi⟩ := of_decide_eq_true bounds
  refine ⟨choices.getD i 0, hlo.le, hhi, ?_⟩
  intro q hq h3
  have mem := Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hq
  exact (of_decide_eq_true (List.all_eq_true.1 factors q mem) h3).elim
