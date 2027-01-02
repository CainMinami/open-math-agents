import OMAStatements.S_oeis_a227637_c2

open OMA.S_oeis_a227637_c2


namespace Reachable

private def s0 : Candidates := [(0, 0), (1, 2), (3, 1), (7, 0)]
private def s1 : Candidates := [(0, 0), (1, 2), (3, 1), (7, 0), (2, 3), (3, 3), (6, 2), (7, 2), (4, 1), (7, 1)]
private def s2 : Candidates := []
private def s3 : Candidates := [(5, 3)]
private def s4 : Candidates := [(0, 0), (1, 2), (3, 1), (7, 0), (2, 3), (3, 3), (6, 2), (7, 2), (4, 1), (7, 1), (4, 3), (6, 3), (7, 3), (5, 3)]
private def s5 : Candidates := [(7, 1)]
private def s6 : Candidates := [(5, 3), (3, 3), (7, 3), (7, 2)]
private def s7 : Candidates := [(6, 3), (7, 3)]
private def s8 : Candidates := [(7, 1), (6, 3), (7, 3)]
private def s9 : Candidates := [(5, 3), (3, 3), (4, 3), (6, 3), (7, 3), (7, 2)]
private def s10 : Candidates := [(7, 3)]
private def s11 : Candidates := [(5, 3), (7, 3)]
private theorem initial : advance [(0,0)] 0 = s0 := by decide
private theorem step0 (n : ℕ) : count (n+1) s0 = count n s1 + count n s2 + count n s3 + count n s2 := by
  rw [count]
  rw [show advance s0 0 = s1 by decide]
  rw [show advance s0 1 = s2 by decide]
  rw [show advance s0 2 = s3 by decide]
  rw [show advance s0 3 = s2 by decide]
private theorem base0 : count 0 s0 = 1 := by rfl
private theorem step1 (n : ℕ) : count (n+1) s1 = count n s4 + count n s5 + count n s6 + count n s2 := by
  rw [count]
  rw [show advance s1 0 = s4 by decide]
  rw [show advance s1 1 = s5 by decide]
  rw [show advance s1 2 = s6 by decide]
  rw [show advance s1 3 = s2 by decide]
private theorem base1 : count 0 s1 = 1 := by rfl
private theorem step2 (n : ℕ) : count (n+1) s2 = count n s2 + count n s2 + count n s2 + count n s2 := by
  rw [count]
  rw [show advance s2 0 = s2 by decide]
  rw [show advance s2 1 = s2 by decide]
  rw [show advance s2 2 = s2 by decide]
  rw [show advance s2 3 = s2 by decide]
private theorem base2 : count 0 s2 = 0 := by rfl
private theorem step3 (n : ℕ) : count (n+1) s3 = count n s3 + count n s7 + count n s2 + count n s2 := by
  rw [count]
  rw [show advance s3 0 = s3 by decide]
  rw [show advance s3 1 = s7 by decide]
  rw [show advance s3 2 = s2 by decide]
  rw [show advance s3 3 = s2 by decide]
private theorem base3 : count 0 s3 = 1 := by rfl
private theorem step4 (n : ℕ) : count (n+1) s4 = count n s4 + count n s8 + count n s6 + count n s2 := by
  rw [count]
  rw [show advance s4 0 = s4 by decide]
  rw [show advance s4 1 = s8 by decide]
  rw [show advance s4 2 = s6 by decide]
  rw [show advance s4 3 = s2 by decide]
private theorem base4 : count 0 s4 = 1 := by rfl
private theorem step5 (n : ℕ) : count (n+1) s5 = count n s5 + count n s2 + count n s2 + count n s2 := by
  rw [count]
  rw [show advance s5 0 = s5 by decide]
  rw [show advance s5 1 = s2 by decide]
  rw [show advance s5 2 = s2 by decide]
  rw [show advance s5 3 = s2 by decide]
private theorem base5 : count 0 s5 = 1 := by rfl
private theorem step6 (n : ℕ) : count (n+1) s6 = count n s9 + count n s7 + count n s3 + count n s2 := by
  rw [count]
  rw [show advance s6 0 = s9 by decide]
  rw [show advance s6 1 = s7 by decide]
  rw [show advance s6 2 = s3 by decide]
  rw [show advance s6 3 = s2 by decide]
private theorem base6 : count 0 s6 = 1 := by rfl
private theorem step7 (n : ℕ) : count (n+1) s7 = count n s7 + count n s2 + count n s10 + count n s2 := by
  rw [count]
  rw [show advance s7 0 = s7 by decide]
  rw [show advance s7 1 = s2 by decide]
  rw [show advance s7 2 = s10 by decide]
  rw [show advance s7 3 = s2 by decide]
private theorem base7 : count 0 s7 = 1 := by rfl
private theorem step8 (n : ℕ) : count (n+1) s8 = count n s8 + count n s2 + count n s10 + count n s2 := by
  rw [count]
  rw [show advance s8 0 = s8 by decide]
  rw [show advance s8 1 = s2 by decide]
  rw [show advance s8 2 = s10 by decide]
  rw [show advance s8 3 = s2 by decide]
private theorem base8 : count 0 s8 = 1 := by rfl
private theorem step9 (n : ℕ) : count (n+1) s9 = count n s9 + count n s7 + count n s11 + count n s2 := by
  rw [count]
  rw [show advance s9 0 = s9 by decide]
  rw [show advance s9 1 = s7 by decide]
  rw [show advance s9 2 = s11 by decide]
  rw [show advance s9 3 = s2 by decide]
private theorem base9 : count 0 s9 = 1 := by rfl
private theorem step10 (n : ℕ) : count (n+1) s10 = count n s10 + count n s2 + count n s2 + count n s2 := by
  rw [count]
  rw [show advance s10 0 = s10 by decide]
  rw [show advance s10 1 = s2 by decide]
  rw [show advance s10 2 = s2 by decide]
  rw [show advance s10 3 = s2 by decide]
private theorem base10 : count 0 s10 = 1 := by rfl
private theorem step11 (n : ℕ) : count (n+1) s11 = count n s11 + count n s7 + count n s2 + count n s2 := by
  rw [count]
  rw [show advance s11 0 = s11 by decide]
  rw [show advance s11 1 = s7 by decide]
  rw [show advance s11 2 = s2 by decide]
  rw [show advance s11 3 = s2 by decide]
private theorem base11 : count 0 s11 = 1 := by rfl
private theorem emptyCount (n : ℕ) : count n s2 = 0 := by
  induction n with
  | zero => exact base2
  | succ n ih => rw [step2, ih]; norm_num

set_option maxHeartbeats 2000000 in
private theorem recLaw (k : ℕ) :
    arrayCount (k+7) = 5*arrayCount (k+6) - 10*arrayCount (k+5) + 10*arrayCount (k+4) - 5*arrayCount (k+3) + arrayCount (k+2) := by
  simp only [arrayCount, initial, emptyCount, step0, base0, step1, base1, step2, base2, step3, base3, step4, base4, step5, base5, step6, base6, step7, base7, step8, base8, step9, base9, step10, base10, step11, base11]
  ring

end Reachable

open Reachable

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a227637_c2.main := by
  refine ⟨?_, recLaw⟩
  intro n
  by_cases h : n < 7
  · interval_cases n <;> norm_num [lag, numerator, arrayCount, initial, emptyCount, step0, base0, step1, base1, step2, base2, step3, base3, step4, base4, step5, base5, step6, base6, step7, base7, step8, base8, step9, base9, step10, base10, step11, base11]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 7 ≤ n by omega)
    rw [Nat.add_comm 7 k]
    simp [lag, numerator, recLaw k] <;> ring
