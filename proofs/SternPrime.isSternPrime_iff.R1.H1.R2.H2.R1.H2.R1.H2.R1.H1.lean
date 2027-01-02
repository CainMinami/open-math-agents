import OMAReductions.R_SternPrime_isSternPrime_iff_R1_H1_R2_H2_R1_H2_R1_H2_R1

-- Credit: @Qwert-ly

section
open Classical

-- The primes up to the square root of 5286.
private def M : ℕ :=
  2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 *
  31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71

private theorem largePrimeGcd {q : ℕ} (hp : q.Prime) (hlo : 2643 < q) :
    Nat.gcd q M = 1 := by
  have small (d : ℕ) (hd : 0 < d) (hle : d ≤ 71) : Nat.Coprime q d := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have := Nat.le_of_dvd hd h
    omega
  change Nat.Coprime q M
  unfold M
  repeat' apply Nat.Coprime.mul_right
  all_goals apply small <;> decide

-- Every possible least factor of a composite shares a divisor with M.
private theorem smallFactors :
    (List.range 71).all (fun i => decide (Nat.gcd (i + 2) M ≠ 1)) = true := by
  decide +kernel

private theorem primeOfGcd {n : ℕ} (hlo : 1 < n) (hhi : n ≤ 5286)
    (hg : Nat.gcd n M = 1) : n.Prime := by
  by_contra hn
  have hs : n.minFac * n.minFac ≤ n := by
    first
    | apply Nat.minFac_sq_le_self
    | rw [← pow_two]; apply Nat.minFac_sq_le_self
    all_goals first | assumption | omega
  have h2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
  have h72 : n.minFac ≤ 72 := by
    by_contra! h
    have h73 : 73 ≤ n.minFac := h
    have hsq := (Nat.mul_le_mul h73 h73).trans hs
    omega
  have htest := List.all_eq_true.mp smallFactors (n.minFac - 2)
    (List.mem_range.mpr (by omega))
  have hne : Nat.gcd (n.minFac - 2 + 2) M ≠ 1 := of_decide_eq_true htest
  rw [Nat.sub_add_cancel h2] at hne
  have hd : Nat.gcd n.minFac M ∣ Nat.gcd n M :=
    Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.minFac_dvd n))
      (Nat.gcd_dvd_right _ _)
  rw [hg] at hd
  exact hne (Nat.dvd_one.mp hd)

private def checkOne (q : ℕ) : Bool :=
  !decide (Nat.gcd q M = 1) ||
    (List.range 12).any (fun i =>
      decide ((18 * (i + 1) ^ 2) % 5 ≠ q % 5) &&
        (decide (1 < q - 18 * (i + 1) ^ 2) &&
          decide (Nat.gcd (q - 18 * (i + 1) ^ 2) M = 1)))

-- Include the even number 2642 so that all blocks have the same length.
private def checkRange : Bool :=
  (List.range 21).all (fun r =>
    (List.range 42).all (fun c => checkOne (2642 + 3 * (42 * r + c))))

private theorem checkedRange : checkRange = true := by
  decide +kernel

private theorem checkedAt {q : ℕ} (hlo : 2643 < q) (hhi : q ≤ 5286)
    (hm : q % 3 = 2) : checkOne q = true := by
  let i := q / 3 - 880
  have hr : i / 42 < 21 := by unfold i; omega
  have hc : i % 42 < 42 := Nat.mod_lt _ (by decide)
  have he : 2642 + 3 * i = q := by unfold i; omega
  have hall := checkedRange
  unfold checkRange at hall
  have row := List.all_eq_true.mp hall (i / 42) (List.mem_range.mpr hr)
  have cell := List.all_eq_true.mp row (i % 42) (List.mem_range.mpr hc)
  change checkOne (2642 + 3 * (42 * (i / 42) + i % 42)) = true at cell
  rw [Nat.div_add_mod i 42, he] at cell
  exact cell

end

theorem OMA.solution : OMA.R_SternPrime_isSternPrime_iff_R1_H1_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro q hlo hhi hp hm _ _
  have hc := checkedAt hlo hhi hm
  have hq : decide (Nat.gcd q M = 1) = true := by simp [largePrimeGcd hp hlo]
  simp only [checkOne, hq, Bool.not_true, Bool.false_or] at hc
  obtain ⟨i, _, hi⟩ := List.any_eq_true.mp hc
  obtain ⟨hmod, ht⟩ := Bool.and_eq_true_iff.mp hi
  obtain ⟨hpos, hg⟩ := Bool.and_eq_true_iff.mp ht
  exact ⟨i + 1, Nat.succ_pos i, of_decide_eq_true hmod,
    primeOfGcd (of_decide_eq_true hpos) (le_trans (Nat.sub_le _ _) hhi)
      (of_decide_eq_true hg)⟩
