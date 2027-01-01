import OMAReductions.R_oeis_a005809_R1_H3_R1_H2_R1_H2_R1

-- Parts of this file are adapted from the merged proof of oeis-a005809.R1.H3.R1.H2.R1.H1
-- by @parton69: https://github.com/lefttosolve2/open-math-agents/pull/407956
-- That proof itself names:
--   Credit: @parton69
--   Source: https://oeis.org/A005809 (Gary Detlefs, converse direction).

/-!
For odd n in (804, 1608], no composite survives: if n is not coprime to 40!
then a prime at most 40 divides it, and the factorial form of binomial(3n, n)
is 3 modulo n^3 only when n is prime.  Six blocks of 67 values are checked by
kernel computation; a surviving gcd forces primality because sqrt n < 41.
-/

private def passes (n : ℕ) : Bool :=
  decide (n.Coprime (Nat.factorial 40) ∨
    ¬ ((3*n).factorial / (n.factorial * (2*n).factorial) ≡ 3 [MOD n^3]))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem blk0 : ∀ i : Fin 67, passes (805 + 2*i.val) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem blk1 : ∀ i : Fin 67, passes (939 + 2*i.val) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem blk2 : ∀ i : Fin 67, passes (1073 + 2*i.val) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem blk3 : ∀ i : Fin 67, passes (1207 + 2*i.val) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem blk4 : ∀ i : Fin 67, passes (1341 + 2*i.val) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem blk5 : ∀ i : Fin 67, passes (1475 + 2*i.val) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem OMA.solution : OMA.R_oeis_a005809_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi odd _ hc
  have check : passes n = true := by
    by_cases h0 : n < 939
    · let i : Fin 67 := ⟨(n-805)/2, by omega⟩
      have e : n = 805 + 2*i.val := by simp only [i]; omega
      rw [e]
      exact blk0 i
    by_cases h1 : n < 1073
    · let i : Fin 67 := ⟨(n-939)/2, by omega⟩
      have e : n = 939 + 2*i.val := by simp only [i]; omega
      rw [e]
      exact blk1 i
    by_cases h2 : n < 1207
    · let i : Fin 67 := ⟨(n-1073)/2, by omega⟩
      have e : n = 1073 + 2*i.val := by simp only [i]; omega
      rw [e]
      exact blk2 i
    by_cases h3 : n < 1341
    · let i : Fin 67 := ⟨(n-1207)/2, by omega⟩
      have e : n = 1207 + 2*i.val := by simp only [i]; omega
      rw [e]
      exact blk3 i
    by_cases h4 : n < 1475
    · let i : Fin 67 := ⟨(n-1341)/2, by omega⟩
      have e : n = 1341 + 2*i.val := by simp only [i]; omega
      rw [e]
      exact blk4 i
    · let i : Fin 67 := ⟨(n-1475)/2, by omega⟩
      have e : n = 1475 + 2*i.val := by simp only [i]; omega
      rw [e]
      exact blk5 i
  simp only [passes, decide_eq_true_eq] at check
  rw [Nat.choose_eq_factorial_div_factorial (by omega : n ≤ 3*n),
      show 3*n - n = 2*n by omega] at hc
  have cop : n.Coprime (Nat.factorial 40) := check.resolve_right (fun h => h hc)
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
  intro d hd hs hdvd
  have bound : Nat.sqrt n < 41 := Nat.sqrt_lt.mpr (by omega)
  have dvd : d ∣ Nat.factorial 40 := Nat.dvd_factorial (by omega) (by omega)
  have := Nat.eq_one_of_dvd_coprimes cop hdvd dvd
  omega
