import OMAReductions.R_oeis_a155214_R1

open OMA.S_oeis_a155214

private lemma nth_prime_at {k p : ℕ} (hp : p.Prime)
    (hcnt : ((Finset.range p).filter Nat.Prime).card = k) :
    Nat.nth Nat.Prime k = p := by
  rw [← hcnt, ← Nat.count_eq_card_filter_range, Nat.nth_count hp]

private lemma even_sum_of_ge3 (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) : Even (p + nthPrime p) := by
  unfold nthPrime
  have hp2_eq : Nat.nth Nat.Prime 2 = 5 := nth_prime_at (by norm_num) (by decide)
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hle : 5 ≤ Nat.nth Nat.Prime (p - 1) := by
    have : 2 ≤ p - 1 := by omega
    have hm := hmono.monotone this
    rwa [hp2_eq] at hm
  have hpr_nth : (Nat.nth Nat.Prime (p - 1)).Prime := Nat.prime_nth_prime (p - 1)
  have hodd1 : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hodd2 : (Nat.nth Nat.Prime (p - 1)) % 2 = 1 := hpr_nth.eq_two_or_odd.resolve_left (by omega)
  exact ⟨(p + Nat.nth Nat.Prime (p - 1)) / 2, by omega⟩

theorem OMA.solution : OMA.R_oeis_a155214_R1.H1 := by
  have p1 : nthPrime 2 = 3 := by unfold nthPrime; exact nth_prime_at (by norm_num) (by decide)
  have p2 : nthPrime 3 = 5 := by unfold nthPrime; exact nth_prime_at (by norm_num) (by decide)
  have h5 : 5 ∈ S := ⟨by unfold IsPalindrome; decide, 2, by norm_num, by rw [p1]⟩
  have h8 : 8 ∈ S := ⟨by unfold IsPalindrome; decide, 3, by norm_num, by rw [p2]⟩
  refine ⟨even_sum_of_ge3, ⟨h5, h8⟩, fun hunb => Set.infinite_of_forall_exists_gt (fun M => ?_)⟩
  obtain ⟨n, hgt, _, hnS⟩ := hunb (max M 10) (Nat.le_max_right M 10)
  exact ⟨n, hnS, lt_of_le_of_lt (Nat.le_max_left M 10) hgt⟩
