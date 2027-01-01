import OMAReductions.R_oeis_a027833_R2_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
Step oeis-a027833.R2.H1.R1.H2.R1.H2.R1.H1 (the range `600 < p ≤ 1200`): for every twin
prime start `p` in that range there is a later twin start `r` with
`Nat.count Nat.Prime r - Nat.count Nat.Prime p < Real.log (p + 1) ^ 2`.
There are only fourteen twin starts in `(600, 1200]`; the table below gives for each of
them a later twin start `r` (at most 1229) with at most 20 primes in `[p, r)`, checked by
`decide` in the kernel. For `p > 600`, `log (p + 1) ≥ log 512 = 9 log 2 > 6.21`, so
`log (p + 1) ^ 2 > 38 > 21`.

The countP idiom is adapted from the proof of oeis-a283225.R1.H2.R1.H2.R1.H2.R1.H1.
-/

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

private def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p ≤ 1369) && smallPrimes.all (fun q => decide (p = q ∨ p % q ≠ 0))

private lemma smallPrimes_prime : ∀ q ∈ smallPrimes, q.Prime := by decide

private lemma smallPrime_mem {q : ℕ} (hq : q ≤ 37) (hqp : q.Prime) : q ∈ smallPrimes := by
  have h : ∀ r : ℕ, r ≤ 37 → r ∈ smallPrimes ∨ ¬ r.Prime := by
    intro r hr; interval_cases r <;> decide
  rcases h q hq with hmem | hnot
  · exact hmem
  · exact absurd hqp hnot

private lemma isPrimeB_sound {p : ℕ} (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨h2, hle⟩, hall⟩ := h
  by_contra hnp
  have hm_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hm_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hm_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hm_le : p.minFac ≤ 37 := by
    by_contra hgt
    have : (37 + 1) ^ 2 ≤ p.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hmem : p.minFac ∈ smallPrimes := smallPrime_mem hm_le hm_prime
  rcases hall p.minFac hmem with heq | hmod
  · rw [← heq] at hm_sq; nlinarith
  · exact hmod (Nat.mod_eq_zero_of_dvd hm_dvd)

private lemma isPrimeB_complete {p : ℕ} (hp : p.Prime) (hle : p ≤ 1369) : isPrimeB p = true := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨hp.two_le, hle⟩, fun q hq => ?_⟩
  by_cases heq : p = q
  · exact Or.inl heq
  · refine Or.inr ?_
    intro hmod
    have hqp : q.Prime := smallPrimes_prime q hq
    rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2
    · have := hqp.two_le; omega
    · exact heq h2.symm

private def twinB (p : ℕ) : Bool := isPrimeB p && isPrimeB (p + 2)

private lemma count_add_eq (lo len : ℕ) (hhi : lo + len ≤ 1369) :
    Nat.count Nat.Prime (lo + len) =
      Nat.count Nat.Prime lo + (List.range' lo len).countP isPrimeB := by
  induction len generalizing lo with
  | zero => simp
  | succ k ih =>
    rw [List.range'_succ, List.countP_cons, show lo + (k + 1) = (lo + 1) + k by omega,
      ih (lo + 1) (by omega), Nat.count_succ]
    by_cases hp : isPrimeB lo = true
    · have hpr : lo.Prime := isPrimeB_sound hp
      simp [hp, hpr]; omega
    · have hnp : ¬ lo.Prime := fun hpr => hp (isPrimeB_complete hpr (by omega))
      simp [hp, hnp]

private def goodEntry (e : ℕ × ℕ) : Bool :=
  decide (e.1 < e.2 ∧ e.2 ≤ 1369) && twinB e.2 &&
    decide ((List.range' e.1 (e.2 - e.1)).countP isPrimeB < 21)

private def checkChunk (l : List (ℕ × ℕ)) (lo len : ℕ) : Bool :=
  l.all goodEntry &&
  (List.range' lo len).all (fun x => decide (twinB x = l.any (fun e => decide (e.1 = x))))

private def wit : List (ℕ × ℕ) :=
  [(617, 641), (641, 659), (659, 809), (809, 821), (821, 827), (827, 857), (857, 881),
   (881, 1019), (1019, 1031), (1031, 1049), (1049, 1061), (1061, 1091), (1091, 1151),
   (1151, 1229)]

set_option maxRecDepth 100000 in
private lemma chk : checkChunk wit 601 600 = true := by decide

private lemma exists_of_checkChunk (l : List (ℕ × ℕ)) (lo len : ℕ)
    (hc : checkChunk l lo len = true) {p : ℕ} (hp : p ∈ List.range' lo len)
    (ht : twinB p = true) :
    ∃ e ∈ l, e.1 = p ∧ p < e.2 ∧ twinB e.2 = true ∧
      (List.range' p (e.2 - p)).countP isPrimeB < 21 := by
  unfold checkChunk at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hall, hcov⟩ := hc
  have hx := List.all_eq_true.mp hcov p hp
  rw [decide_eq_true_eq] at hx
  have hany : l.any (fun e => decide (e.1 = p)) = true := by rw [← hx]; exact ht
  rw [List.any_eq_true] at hany
  obtain ⟨e, hel, hep⟩ := hany
  rw [decide_eq_true_eq] at hep
  have hg := List.all_eq_true.mp hall e hel
  unfold goodEntry at hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨hlt, hle⟩, htb⟩, hcnt⟩ := hg
  refine ⟨e, hel, hep, by omega, htb, ?_⟩
  have h1 : e.2 - e.1 = e.2 - p := by omega
  rw [← h1, ← hep]
  exact hcnt

private lemma log_sq_gt (p : ℕ) (hp : 600 < p) : (21 : ℝ) < Real.log (p + 1 : ℕ) ^ 2 := by
  have h512 : (512 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by
    have h : 512 ≤ p + 1 := by omega
    exact_mod_cast h
  have hlog : Real.log 512 ≤ Real.log ((p + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by norm_num) h512
  have heq : Real.log 512 = 9 * Real.log 2 := by
    rw [show (512 : ℝ) = 2 ^ 9 by norm_num, Real.log_pow]
    norm_num
  have h2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h6 : (6 : ℝ) < Real.log ((p + 1 : ℕ) : ℝ) := by rw [heq] at hlog; linarith
  have ha : (0 : ℝ) < Real.log ((p + 1 : ℕ) : ℝ) - 6 := by linarith
  have hb : (0 : ℝ) < Real.log ((p + 1 : ℕ) : ℝ) + 6 := by linarith
  have hc : (0 : ℝ) <
      (Real.log ((p + 1 : ℕ) : ℝ) - 6) * (Real.log ((p + 1 : ℕ) : ℝ) + 6) :=
    mul_pos ha hb
  nlinarith

theorem OMA.solution :
    OMA.R_oeis_a027833_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hhi hp hp2
  have hpB : twinB p = true := by
    unfold twinB
    rw [isPrimeB_complete hp (by omega), isPrimeB_complete hp2 (by omega)]
    rfl
  have hmem : p ∈ List.range' 601 600 := List.mem_range'.mpr ⟨p - 601, by omega, by omega⟩
  obtain ⟨e, hel, hep, hlt, htb, hcnt⟩ :=
    exists_of_checkChunk wit 601 600 chk hmem hpB
  unfold twinB at htb
  simp only [Bool.and_eq_true] at htb
  obtain ⟨hr1, hr2⟩ := htb
  have hrle : e.2 ≤ 1369 := by
    have h := hr1
    unfold isPrimeB at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  refine ⟨e.2, hlt, isPrimeB_sound hr1, isPrimeB_sound hr2, ?_⟩
  have hce := count_add_eq p (e.2 - p) (by omega)
  have hdiff : Nat.count Nat.Prime e.2 - Nat.count Nat.Prime p =
      (List.range' p (e.2 - p)).countP isPrimeB := by
    have h : p + (e.2 - p) = e.2 := by omega
    rw [h] at hce
    omega
  have hlt' : Nat.count Nat.Prime e.2 - Nat.count Nat.Prime p < 21 := by
    rw [hdiff]; exact hcnt
  have hR : ((Nat.count Nat.Prime e.2 - Nat.count Nat.Prime p : ℕ) : ℝ) < 21 := by
    exact_mod_cast hlt'
  linarith [log_sq_gt p hlo]
