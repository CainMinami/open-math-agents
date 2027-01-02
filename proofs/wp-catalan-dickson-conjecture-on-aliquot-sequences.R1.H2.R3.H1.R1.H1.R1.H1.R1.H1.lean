import OMAReductions.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R3_H1_R1_H1_R1_H1_R1

/-!
# A non-increasing aliquot step for each start from 6 through 81

Every proper divisor of a positive number is at most half that number.
Using this bound, the kernel checks at most eight steps per start.
The orbit from 30 needs all eight, ending this check with 259 ↦ 45.
-/

-- Credit: @Qwert-ly

open OMA.S_wp_catalan_dickson_conjecture_on_aliquot_sequences

namespace AliquotBand

private def sumBelow (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumBelow n k + (if n % k = 0 then k else 0)

private theorem sumBelow_eq (n k : ℕ) :
    sumBelow n k = ∑ d ∈ Finset.range k, if n % d = 0 then d else 0 := by
  induction k with
  | zero => simp [sumBelow]
  | succ k ih => rw [sumBelow, Finset.sum_range_succ, ih]

private def step (n : ℕ) : ℕ := sumBelow n (n / 2 + 1)

private theorem step_eq_sum (n : ℕ) : step n = ∑ d ∈ n.properDivisors, d := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [step, sumBelow]
  have hset : (Finset.range (n / 2 + 1)).filter (fun d => n % d = 0) =
      n.properDivisors := by
    ext d
    rw [Finset.mem_filter, Finset.mem_range, ← Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨hd, hdvd⟩
      exact Nat.mem_properDivisors.mpr ⟨hdvd, by omega⟩
    · intro hd
      obtain ⟨k, hk, he⟩ := (Nat.mem_properDivisors_iff_exists hn).mp hd
      refine ⟨Nat.lt_succ_of_le ?_, (Nat.mem_properDivisors.mp hd).1⟩
      rw [Nat.le_div_iff_mul_le Nat.zero_lt_two]
      exact (Nat.mul_le_mul_left d hk).trans he.symm.le
  rw [step, sumBelow_eq, ← hset, Finset.sum_filter]

private theorem step_eq_aliquot (n : ℕ) : step n = aliquot n := by
  rw [step_eq_sum, aliquot]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [← Nat.insert_self_properDivisors hn, Finset.erase_insert Nat.self_notMem_properDivisors]

private def stops : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, n =>
    let m := step n
    decide (m ≤ n) || stops fuel m

private theorem stops_of_growth (fuel n : ℕ)
    (hg : ∀ t : ℕ, aliquot^[t] n < aliquot^[t + 1] n) : stops fuel n = false := by
  induction fuel generalizing n with
  | zero => rfl
  | succ fuel ih =>
    have h₀ : n < aliquot n := hg 0
    have htail : ∀ t : ℕ, aliquot^[t] (aliquot n) < aliquot^[t + 1] (aliquot n) :=
      fun t => hg (t + 1)
    simp [stops, step_eq_aliquot, not_le_of_gt h₀, ih (aliquot n) htail]

private theorem checked : (List.range 76).all (fun i => stops 8 (6 + i)) = true := by
  decide +kernel

end AliquotBand

open AliquotBand

theorem OMA.solution : OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R3_H1_R1_H1_R1_H1_R1.H1 := by
  intro n hlo hhi hg _ _ _
  have hall : ∀ i ∈ List.range 76, stops 8 (6 + i) = true := by
    simpa using checked
  have hn := hall (n - 6) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le hlo, stops_of_growth 8 n hg] at hn
  exact Bool.false_ne_true hn
