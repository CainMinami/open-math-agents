import OMAReductions.R_oeis_a087717_R5_H1_R1_H2_R1_H2_R1

-- Step oeis-a087717.R5.H1.R1.H2.R1.H2.R1.H1
-- Credit: @huurou
-- The finite prime-triple test follows @seionwon's proof for p ≤ 300.
-- Source: https://lefttosolve.com/r/142790#proofs/oeis-a087717.R5.H1.R1.H1.lean

open OMA.S_oeis_a087717

-- 3項がすべて70より大きな素数なら、各項は70!と互いに素になる。
set_option maxRecDepth 4096 in
private lemma two_candidates :
    (List.range 150).all (fun i =>
      let p := 601 + 4 * i
      !(Nat.beq (Nat.gcd p (Nat.factorial 70)) 1 &&
        Nat.beq (Nat.gcd (2 * p - 1) (Nat.factorial 70)) 1 &&
        Nat.beq (Nat.gcd (4 * p - 3) (Nat.factorial 70)) 1) ||
      decide (p = 829 ∨ p = 1069)) = true := by
  decide +kernel

private lemma advance {x z j : ℕ} (y : ℕ) (h : step x = y)
    (hy : (step^[j]) y = z) : (step^[j+1]) x = z := by
  rw [Function.iterate_succ_apply, h, hy]

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a087717_R5_H1_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hhi hp h2p h4p hmod _ _
  obtain ⟨i, hi, heq⟩ : ∃ i : ℕ, i < 150 ∧ 601 + 4 * i = p := by
    exact ⟨(p - 601) / 4, by omega, by omega⟩
  have h := List.all_eq_true.mp two_candidates i (List.mem_range.mpr hi)
  have h₁ := (hp.coprime_factorial_of_lt (by omega : 70 < p)).gcd_eq_one
  have h₂ := (h2p.coprime_factorial_of_lt (by omega : 70 < 2 * p - 1)).gcd_eq_one
  have h₃ := (h4p.coprime_factorial_of_lt (by omega : 70 < 4 * p - 3)).gcd_eq_one
  have cases_p : p = 829 ∨ p = 1069 := by
    simpa [heq, h₁, h₂, h₃] using h
  rcases cases_p with rfl | rfl
  · refine ⟨14, Or.inl ?_⟩
    refine advance 1657 (by decide +kernel) ?_
    refine advance 3313 (by decide +kernel) ?_
    refine advance 6625 (by decide +kernel) ?_
    refine advance 1325 (by decide +kernel) ?_
    refine advance 265 (by decide +kernel) ?_
    refine advance 53 (by decide +kernel) ?_
    refine advance 105 (by decide +kernel) ?_
    refine advance 35 (by decide +kernel) ?_
    refine advance 7 (by decide +kernel) ?_
    refine advance 13 (by decide +kernel) ?_
    refine advance 25 (by decide +kernel) ?_
    refine advance 5 (by decide +kernel) ?_
    refine advance 9 (by decide +kernel) ?_
    refine advance 3 (by decide +kernel) ?_
    rfl
  · refine ⟨9, Or.inr ?_⟩
    refine advance 2137 (by decide +kernel) ?_
    refine advance 4273 (by decide +kernel) ?_
    refine advance 8545 (by decide +kernel) ?_
    refine advance 1709 (by decide +kernel) ?_
    refine advance 3417 (by decide +kernel) ?_
    refine advance 1139 (by decide +kernel) ?_
    refine advance 67 (by decide +kernel) ?_
    refine advance 133 (by decide +kernel) ?_
    refine advance 19 (by decide +kernel) ?_
    rfl
