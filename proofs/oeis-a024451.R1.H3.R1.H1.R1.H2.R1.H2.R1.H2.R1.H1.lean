import OMAReductions.R_oeis_a024451_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
# A024451: the squares of primes in (1200, 2400]

The recurrence comes from the parent reductions (original coprimality argument
credited to @samyycX). We keep a single unreduced fraction for each prefix.
Since the reduced numerator divides its numerator, it suffices to check the
latter. This lets the kernel test each prefix against all the squares at once.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e60375830d0c3a4c2c03d02a9eaee99c1b47938b/reductions/oeis-a024451.R1.H3.R1.lean

namespace A024451Band

open OMA.S_oeis_a024451 (a)

private def isPrime (p : ℕ) : Bool := decide (2 ≤ p ∧ p.minFac = p)

private theorem isPrime_iff (p : ℕ) : isPrime p = true ↔ p.Prime := by
  rw [isPrime, decide_eq_true_eq, Nat.prime_def_minFac]

private def primesBelow (t : ℕ) := (List.range t).filter isPrime

private def targets := (primesBelow 2401).filter (fun r => decide (1200 < r))

private def safe (u : ℕ) : Bool := targets.all (fun r => u % (r * r) != 0)

private def advance (s : ℕ × ℕ × Bool) (p : ℕ) : ℕ × ℕ × Bool :=
  let u := p * s.1 + s.2.1
  (u, p * s.2.1, s.2.2 && safe u)

private def scan (t : ℕ) := (primesBelow t).foldl advance (0, 1, true)

private noncomputable def total (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, (1 : ℚ) / (Nat.nth Nat.Prime i : ℚ)

private theorem reduced_dvd {u v n : ℕ} (hv : 0 < v)
    (h : total n = (u : ℚ) / v) : a n ∣ u := by
  have hd := Int.natAbs_dvd_natAbs.mpr
    (Rat.num_dvd (u : ℤ) (b := (v : ℤ)) (by exact_mod_cast hv.ne'))
  change (total n).num.natAbs ∣ u
  rw [h]
  simpa only [Rat.divInt_eq_div, Int.cast_natCast, Int.natAbs_natCast] using hd

private def Valid (n : ℕ) (s : ℕ × ℕ × Bool) : Prop :=
  0 < s.2.1 ∧ total n = (s.1 : ℚ) / s.2.1 ∧
    (s.2.2 = true → ∀ i, 1 ≤ i → i ≤ n → ∀ r ∈ targets, ¬ r * r ∣ a i)

private theorem advance_valid {s : ℕ × ℕ × Bool} {p n : ℕ}
    (hs : Valid n s) (hp : p.Prime) (he : Nat.nth Nat.Prime n = p) :
    Valid (n + 1) (advance s p) := by
  obtain ⟨hv, hsum, hprev⟩ := hs
  have hv' := mul_pos hp.pos hv
  have hsum' : total (n + 1) = ((p * s.1 + s.2.1 : ℕ) : ℚ) / (p * s.2.1 : ℕ) := by
    have hq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hd : (s.2.1 : ℚ) ≠ 0 := by exact_mod_cast hv.ne'
    rw [show total (n + 1) = total n + 1 / (p : ℚ) by
      simp only [total, Finset.sum_range_succ, he], hsum]
    push_cast
    field_simp
  refine ⟨hv', hsum', ?_⟩
  intro h i hi hin r hr
  simp only [advance, Bool.and_eq_true] at h
  by_cases hlast : i = n + 1
  · subst i
    have ht := List.all_eq_true.mp h.2 r hr
    simp only [bne_iff_ne, ne_eq] at ht
    exact fun hd => ht (Nat.mod_eq_zero_of_dvd (dvd_trans hd (reduced_dvd hv' hsum')))
  · exact hprev h.1 i hi (by omega) r hr

private theorem scan_valid (t : ℕ) : Valid (Nat.count Nat.Prime t) (scan t) := by
  induction t with
  | zero =>
    simp [scan, primesBelow, Valid, total]
    intro i hi hi0
    omega
  | succ t ih =>
    rw [Nat.count_succ]
    by_cases hp : t.Prime
    · have h : isPrime t = true := (isPrime_iff t).mpr hp
      simpa [scan, primesBelow, List.range_succ, List.filter_append, List.foldl_append, hp, h]
        using advance_valid ih hp (Nat.nth_count hp)
    · have h : isPrime t = false := Bool.eq_false_iff.mpr (mt (isPrime_iff t).mp hp)
      simpa [scan, primesBelow, List.range_succ, List.filter_append, List.foldl_append, hp, h]
        using ih

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
private theorem certificate : (scan 2401).2.2 = true := by
  decide +kernel

end A024451Band

open A024451Band in
theorem OMA.solution : OMA.R_oeis_a024451_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro r n hl hu hp _ _ hn hnr
  apply (scan_valid 2401).2.2 certificate n hn
    (hnr.le.trans (Nat.count_monotone Nat.Prime (show r ≤ 2401 by omega))) r
  exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
    (isPrime_iff r).mpr hp⟩, decide_eq_true hl⟩
