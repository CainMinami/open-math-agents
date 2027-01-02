import OMAReductions.R_mo_432432_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Credit: @NotAnonymous33 for the reduction.
-- See also @qwe75983's factorial test in the preceding interval.
-- Source: https://mathoverflow.net/questions/432432
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9a04ff45544d3f2b38892fc82b22c9d5300d6236/proofs/mo-432432.R2.H1.R1.H1.R1.H2.R1.H2.R1.H1.lean

/-!
We show that the sixth cyclotomic value has a prime divisor at least 43
throughout this interval, without any condition on z+1. The bound is sharp:
at z = 2273 the value is 3 * 7² * 19 * 43².

Divide out the gcd with (42!)². Checking coprimality of the quotient
against 42! certifies the cutoff directly, without factoring the quotient.
-/

private def rough (n : ℕ) : ℕ :=
  n / Nat.gcd n (Nat.factorial 42 ^ 2)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem certificate : ∀ i : Fin 1200,
    let z := i.val + 1201
    let r := rough (z ^ 2 + 1 - z)
    67 ≤ r ∧ Nat.gcd r (Nat.factorial 42) = 1 := by
  decide +kernel

private theorem large_factor (z : ℕ) (lo : 1200 < z) (hi : z ≤ 2400) :
    ∃ q : ℕ, q.Prime ∧ 43 ≤ q ∧ q ∣ z ^ 2 + 1 - z := by
  have test := certificate ⟨z - 1201, by omega⟩
  dsimp only at test
  rw [Nat.sub_add_cancel (show 1201 ≤ z by omega)] at test
  let n := z ^ 2 + 1 - z
  have lb : 67 ≤ rough n := test.1
  obtain ⟨q, hq, hr⟩ := Nat.exists_prime_and_dvd (show rough n ≠ 1 by omega)
  refine ⟨q, hq, ?_, hr.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n _))⟩
  by_contra! small
  have hd := Nat.dvd_gcd hr (hq.dvd_factorial.mpr (show q ≤ 42 by omega))
  have cop : Nat.gcd (rough n) (Nat.factorial 42) = 1 := test.2
  rw [cop] at hd
  exact hq.not_dvd_one hd

theorem OMA.solution : OMA.R_mo_432432_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z d _ _ M lo hi _ hd _ _ _ _ he _ smooth
  obtain ⟨q, hq, large, hdiv⟩ := large_factor z lo hi
  rw [← he, Nat.add_sub_cancel] at hdiv
  have upper := Nat.pow_le_pow_left hi 2
  have lower := Nat.pow_le_pow_left large 5
  rcases hq.dvd_mul.mp hdiv with hm | h
  · have := smooth q hq hm
    rcases hd with rfl | rfl <;> omega
  · have := Nat.le_of_dvd (by omega : 0 < d) h
    omega
