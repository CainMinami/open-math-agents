import OMAReductions.R_oeis_a230668_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Parts of this file are adapted from the merged proof of oeis-a230668.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1
-- by @parton69: https://github.com/lefttosolve2/open-math-agents/pull/405822
-- That proof itself names:
--   Credit: @parton69
--   Source: https://oeis.org/A230668 and https://lefttosolve.com/r/159623

open OMA.S_oeis_a230668

/-!
For `m = 83 mod 180`, the middle term `m + 4` is divisible by 3, hence composite
once it exceeds 3. It also fails the base-two Fermat test throughout the interval
`102080 < m ≤ 204160`, checked over the whole progression by kernel computation.
-/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem middle :
    ∀ j : Fin 567, 2 ^ (102147 + 180 * j.val - 1) % (102147 + 180 * j.val) ≠ 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a230668_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro m lo hi hm _ hall
  have hd := Nat.mod_add_div m 180
  let j : Fin 567 := ⟨m / 180 - 567, by omega⟩
  have eq : 102147 + 180 * j.val = m + 4 := by
    change 102147 + 180 * (m / 180 - 567) = m + 4
    omega
  have hmid : Good (m + 4) := hall 2 (by decide)
  rcases hmid with prime | ⟨_, test⟩
  · have dvd : 3 ∣ m + 4 := by omega
    exact Nat.not_prime_of_dvd_of_lt dvd (by decide) (by omega) prime
  · have nd := middle j
    rw [eq] at nd
    exact nd test
