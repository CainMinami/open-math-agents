import OMAReductions.R_oeis_a236306_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
For every prime q with 600 < q ≤ 1200 that is neither of the form 2^t + 1 nor has
(q - 1) / 2 prime, an explicit small prime p < q (p ≤ 281) is given such that p and
p! are primitive roots modulo q: for every prime d dividing q - 1 the powers
p^((q-1)/d) and (p!)^((q-1)/d) are not 1 modulo q.  The prime divisors d of q - 1
are found in the prime factorisation of q - 1 via `Nat.Prime.dvd_mul`.
All modular powers are reduced as natural numbers in the kernel.
-/

private theorem pow_ne_one_of_modeq {a e q : ℕ} (h : ¬ (a ^ e ≡ 1 [MOD q])) :
    (a : ZMod q) ^ e ≠ 1 := by
  intro hc
  apply h
  have h2 : ((a ^ e : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
    rw [Nat.cast_pow, Nat.cast_one]
    exact hc
  exact (ZMod.natCast_eq_natCast_iff (a ^ e) 1 q).mp h2

private theorem natCast_ne_zero {a q : ℕ} (hq : q.Prime) (ha : a < q) (ha2 : 1 ≤ a) :
    (a : ZMod q) ≠ 0 := by
  intro h
  have hd : q ∣ a := (ZMod.natCast_eq_zero_iff a q).mp h
  have := Nat.le_of_dvd (by omega) hd
  omega

private theorem factorial_ne_zero {p q : ℕ} (hq : q.Prime) (hp : p < q) :
    ((Nat.factorial p : ℕ) : ZMod q) ≠ 0 := by
  intro h
  have hd : q ∣ Nat.factorial p := (ZMod.natCast_eq_zero_iff _ _).mp h
  have := (Nat.Prime.dvd_factorial hq).mp hd
  omega

private theorem prime_mem_of_dvd_prod : ∀ (L : List ℕ), L.all (fun r => decide r.Prime) = true →
    ∀ d : ℕ, d.Prime → d ∣ L.prod → d ∈ L
  | [], _, d, hd, hdd => by
    simp only [List.prod_nil] at hdd
    have := Nat.le_of_dvd (by decide) hdd
    have := hd.two_le
    omega
  | a :: t, hL, d, hd, hdd => by
    have hL' : (decide a.Prime && t.all (fun r => decide r.Prime)) = true := by
      simpa [List.all_cons] using hL
    rw [Bool.and_eq_true] at hL'
    obtain ⟨haD, hLt⟩ := hL'
    have ha : a.Prime := of_decide_eq_true haD
    rw [List.prod_cons] at hdd
    rcases hd.dvd_mul.mp hdd with h | h
    · rcases (Nat.dvd_prime ha).mp h with h1 | h2
      · have := hd.two_le; omega
      · simp [h2]
    · exact List.mem_cons_of_mem a (prime_mem_of_dvd_prod t hLt d hd h)


private lemma case_601 : ∃ p : ℕ, p.Prime ∧ p < 601 ∧
    ((p : ℕ) : ZMod 601) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 601 - 1 → ((p : ℕ) : ZMod 601) ^ ((601 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 601) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 601 - 1 → ((Nat.factorial p : ℕ) : ZMod 601) ^ ((601 - 1) / d) ≠ 1) := by
  refine ⟨7, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 3, 5, 5] : List ℕ).prod := by
      rw [show ([2, 2, 2, 3, 5, 5] : List ℕ).prod = 601 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 3, 5, 5] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 7) (e := (601 - 1) / 2) (q := 601) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 7) (e := (601 - 1) / 2) (q := 601) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 7) (e := (601 - 1) / 2) (q := 601) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 7) (e := (601 - 1) / 3) (q := 601) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 7) (e := (601 - 1) / 5) (q := 601) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 7) (e := (601 - 1) / 5) (q := 601) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 3, 5, 5] : List ℕ).prod := by
      rw [show ([2, 2, 2, 3, 5, 5] : List ℕ).prod = 601 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 3, 5, 5] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 7) (e := (601 - 1) / 2) (q := 601) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 7) (e := (601 - 1) / 2) (q := 601) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 7) (e := (601 - 1) / 2) (q := 601) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 7) (e := (601 - 1) / 3) (q := 601) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 7) (e := (601 - 1) / 5) (q := 601) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 7) (e := (601 - 1) / 5) (q := 601) (by decide +kernel)
private lemma case_607 : ∃ p : ℕ, p.Prime ∧ p < 607 ∧
    ((p : ℕ) : ZMod 607) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 607 - 1 → ((p : ℕ) : ZMod 607) ^ ((607 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 607) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 607 - 1 → ((Nat.factorial p : ℕ) : ZMod 607) ^ ((607 - 1) / d) ≠ 1) := by
  refine ⟨23, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 101] : List ℕ).prod := by
      rw [show ([2, 3, 101] : List ℕ).prod = 607 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 101] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 23) (e := (607 - 1) / 2) (q := 607) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 23) (e := (607 - 1) / 3) (q := 607) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 23) (e := (607 - 1) / 101) (q := 607) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 101] : List ℕ).prod := by
      rw [show ([2, 3, 101] : List ℕ).prod = 607 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 101] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 23) (e := (607 - 1) / 2) (q := 607) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 23) (e := (607 - 1) / 3) (q := 607) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 23) (e := (607 - 1) / 101) (q := 607) (by decide +kernel)
private lemma case_613 : ∃ p : ℕ, p.Prime ∧ p < 613 ∧
    ((p : ℕ) : ZMod 613) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 613 - 1 → ((p : ℕ) : ZMod 613) ^ ((613 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 613) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 613 - 1 → ((Nat.factorial p : ℕ) : ZMod 613) ^ ((613 - 1) / d) ≠ 1) := by
  refine ⟨2, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 3, 3, 17] : List ℕ).prod := by
      rw [show ([2, 2, 3, 3, 17] : List ℕ).prod = 613 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 3, 3, 17] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 2) (e := (613 - 1) / 2) (q := 613) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (613 - 1) / 2) (q := 613) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (613 - 1) / 3) (q := 613) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (613 - 1) / 3) (q := 613) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (613 - 1) / 17) (q := 613) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 3, 3, 17] : List ℕ).prod := by
      rw [show ([2, 2, 3, 3, 17] : List ℕ).prod = 613 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 3, 3, 17] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (613 - 1) / 2) (q := 613) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (613 - 1) / 2) (q := 613) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (613 - 1) / 3) (q := 613) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (613 - 1) / 3) (q := 613) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (613 - 1) / 17) (q := 613) (by decide +kernel)
private lemma case_617 : ∃ p : ℕ, p.Prime ∧ p < 617 ∧
    ((p : ℕ) : ZMod 617) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 617 - 1 → ((p : ℕ) : ZMod 617) ^ ((617 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 617) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 617 - 1 → ((Nat.factorial p : ℕ) : ZMod 617) ^ ((617 - 1) / d) ≠ 1) := by
  refine ⟨17, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 7, 11] : List ℕ).prod := by
      rw [show ([2, 2, 2, 7, 11] : List ℕ).prod = 617 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 7, 11] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 17) (e := (617 - 1) / 2) (q := 617) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 17) (e := (617 - 1) / 2) (q := 617) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 17) (e := (617 - 1) / 2) (q := 617) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 17) (e := (617 - 1) / 7) (q := 617) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 17) (e := (617 - 1) / 11) (q := 617) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 7, 11] : List ℕ).prod := by
      rw [show ([2, 2, 2, 7, 11] : List ℕ).prod = 617 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 7, 11] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 17) (e := (617 - 1) / 2) (q := 617) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 17) (e := (617 - 1) / 2) (q := 617) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 17) (e := (617 - 1) / 2) (q := 617) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 17) (e := (617 - 1) / 7) (q := 617) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 17) (e := (617 - 1) / 11) (q := 617) (by decide +kernel)
private lemma case_619 : ∃ p : ℕ, p.Prime ∧ p < 619 ∧
    ((p : ℕ) : ZMod 619) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 619 - 1 → ((p : ℕ) : ZMod 619) ^ ((619 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 619) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 619 - 1 → ((Nat.factorial p : ℕ) : ZMod 619) ^ ((619 - 1) / d) ≠ 1) := by
  refine ⟨2, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 103] : List ℕ).prod := by
      rw [show ([2, 3, 103] : List ℕ).prod = 619 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 103] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 2) (e := (619 - 1) / 2) (q := 619) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (619 - 1) / 3) (q := 619) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (619 - 1) / 103) (q := 619) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 103] : List ℕ).prod := by
      rw [show ([2, 3, 103] : List ℕ).prod = 619 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 103] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (619 - 1) / 2) (q := 619) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (619 - 1) / 3) (q := 619) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (619 - 1) / 103) (q := 619) (by decide +kernel)
private lemma case_631 : ∃ p : ℕ, p.Prime ∧ p < 631 ∧
    ((p : ℕ) : ZMod 631) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 631 - 1 → ((p : ℕ) : ZMod 631) ^ ((631 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 631) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 631 - 1 → ((Nat.factorial p : ℕ) : ZMod 631) ^ ((631 - 1) / d) ≠ 1) := by
  refine ⟨19, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 3, 5, 7] : List ℕ).prod := by
      rw [show ([2, 3, 3, 5, 7] : List ℕ).prod = 631 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 3, 5, 7] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 19) (e := (631 - 1) / 2) (q := 631) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 19) (e := (631 - 1) / 3) (q := 631) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 19) (e := (631 - 1) / 3) (q := 631) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 19) (e := (631 - 1) / 5) (q := 631) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 19) (e := (631 - 1) / 7) (q := 631) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 3, 5, 7] : List ℕ).prod := by
      rw [show ([2, 3, 3, 5, 7] : List ℕ).prod = 631 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 3, 5, 7] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 19) (e := (631 - 1) / 2) (q := 631) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 19) (e := (631 - 1) / 3) (q := 631) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 19) (e := (631 - 1) / 3) (q := 631) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 19) (e := (631 - 1) / 5) (q := 631) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 19) (e := (631 - 1) / 7) (q := 631) (by decide +kernel)
private lemma case_641 : ∃ p : ℕ, p.Prime ∧ p < 641 ∧
    ((p : ℕ) : ZMod 641) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 641 - 1 → ((p : ℕ) : ZMod 641) ^ ((641 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 641) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 641 - 1 → ((Nat.factorial p : ℕ) : ZMod 641) ^ ((641 - 1) / d) ≠ 1) := by
  refine ⟨3, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 2, 2, 2, 2, 5] : List ℕ).prod := by
      rw [show ([2, 2, 2, 2, 2, 2, 2, 5] : List ℕ).prod = 641 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 2, 2, 2, 2, 5] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 3) (e := (641 - 1) / 2) (q := 641) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (641 - 1) / 2) (q := 641) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (641 - 1) / 2) (q := 641) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (641 - 1) / 2) (q := 641) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (641 - 1) / 2) (q := 641) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (641 - 1) / 2) (q := 641) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (641 - 1) / 2) (q := 641) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (641 - 1) / 5) (q := 641) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 2, 2, 2, 2, 5] : List ℕ).prod := by
      rw [show ([2, 2, 2, 2, 2, 2, 2, 5] : List ℕ).prod = 641 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 2, 2, 2, 2, 5] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (641 - 1) / 2) (q := 641) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (641 - 1) / 2) (q := 641) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (641 - 1) / 2) (q := 641) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (641 - 1) / 2) (q := 641) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (641 - 1) / 2) (q := 641) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (641 - 1) / 2) (q := 641) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (641 - 1) / 2) (q := 641) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (641 - 1) / 5) (q := 641) (by decide +kernel)
private lemma case_643 : ∃ p : ℕ, p.Prime ∧ p < 643 ∧
    ((p : ℕ) : ZMod 643) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 643 - 1 → ((p : ℕ) : ZMod 643) ^ ((643 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 643) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 643 - 1 → ((Nat.factorial p : ℕ) : ZMod 643) ^ ((643 - 1) / d) ≠ 1) := by
  refine ⟨13, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 107] : List ℕ).prod := by
      rw [show ([2, 3, 107] : List ℕ).prod = 643 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 107] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 13) (e := (643 - 1) / 2) (q := 643) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 13) (e := (643 - 1) / 3) (q := 643) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 13) (e := (643 - 1) / 107) (q := 643) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 107] : List ℕ).prod := by
      rw [show ([2, 3, 107] : List ℕ).prod = 643 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 107] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 13) (e := (643 - 1) / 2) (q := 643) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 13) (e := (643 - 1) / 3) (q := 643) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 13) (e := (643 - 1) / 107) (q := 643) (by decide +kernel)
private lemma case_647 : ∃ p : ℕ, p.Prime ∧ p < 647 ∧
    ((p : ℕ) : ZMod 647) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 647 - 1 → ((p : ℕ) : ZMod 647) ^ ((647 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 647) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 647 - 1 → ((Nat.factorial p : ℕ) : ZMod 647) ^ ((647 - 1) / d) ≠ 1) := by
  refine ⟨5, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 17, 19] : List ℕ).prod := by
      rw [show ([2, 17, 19] : List ℕ).prod = 647 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 17, 19] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 5) (e := (647 - 1) / 2) (q := 647) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 5) (e := (647 - 1) / 17) (q := 647) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 5) (e := (647 - 1) / 19) (q := 647) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 17, 19] : List ℕ).prod := by
      rw [show ([2, 17, 19] : List ℕ).prod = 647 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 17, 19] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 5) (e := (647 - 1) / 2) (q := 647) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 5) (e := (647 - 1) / 17) (q := 647) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 5) (e := (647 - 1) / 19) (q := 647) (by decide +kernel)
private lemma case_653 : ∃ p : ℕ, p.Prime ∧ p < 653 ∧
    ((p : ℕ) : ZMod 653) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 653 - 1 → ((p : ℕ) : ZMod 653) ^ ((653 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 653) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 653 - 1 → ((Nat.factorial p : ℕ) : ZMod 653) ^ ((653 - 1) / d) ≠ 1) := by
  refine ⟨2, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 163] : List ℕ).prod := by
      rw [show ([2, 2, 163] : List ℕ).prod = 653 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 163] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 2) (e := (653 - 1) / 2) (q := 653) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (653 - 1) / 2) (q := 653) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (653 - 1) / 163) (q := 653) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 163] : List ℕ).prod := by
      rw [show ([2, 2, 163] : List ℕ).prod = 653 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 163] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (653 - 1) / 2) (q := 653) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (653 - 1) / 2) (q := 653) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (653 - 1) / 163) (q := 653) (by decide +kernel)
private lemma case_659 : ∃ p : ℕ, p.Prime ∧ p < 659 ∧
    ((p : ℕ) : ZMod 659) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 659 - 1 → ((p : ℕ) : ZMod 659) ^ ((659 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 659) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 659 - 1 → ((Nat.factorial p : ℕ) : ZMod 659) ^ ((659 - 1) / d) ≠ 1) := by
  refine ⟨2, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 7, 47] : List ℕ).prod := by
      rw [show ([2, 7, 47] : List ℕ).prod = 659 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 7, 47] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 2) (e := (659 - 1) / 2) (q := 659) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (659 - 1) / 7) (q := 659) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (659 - 1) / 47) (q := 659) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 7, 47] : List ℕ).prod := by
      rw [show ([2, 7, 47] : List ℕ).prod = 659 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 7, 47] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (659 - 1) / 2) (q := 659) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (659 - 1) / 7) (q := 659) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (659 - 1) / 47) (q := 659) (by decide +kernel)
private lemma case_661 : ∃ p : ℕ, p.Prime ∧ p < 661 ∧
    ((p : ℕ) : ZMod 661) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 661 - 1 → ((p : ℕ) : ZMod 661) ^ ((661 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 661) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 661 - 1 → ((Nat.factorial p : ℕ) : ZMod 661) ^ ((661 - 1) / d) ≠ 1) := by
  refine ⟨2, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 3, 5, 11] : List ℕ).prod := by
      rw [show ([2, 2, 3, 5, 11] : List ℕ).prod = 661 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 3, 5, 11] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 2) (e := (661 - 1) / 2) (q := 661) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (661 - 1) / 2) (q := 661) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (661 - 1) / 3) (q := 661) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (661 - 1) / 5) (q := 661) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (661 - 1) / 11) (q := 661) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 3, 5, 11] : List ℕ).prod := by
      rw [show ([2, 2, 3, 5, 11] : List ℕ).prod = 661 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 3, 5, 11] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (661 - 1) / 2) (q := 661) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (661 - 1) / 2) (q := 661) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (661 - 1) / 3) (q := 661) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (661 - 1) / 5) (q := 661) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (661 - 1) / 11) (q := 661) (by decide +kernel)
private lemma case_673 : ∃ p : ℕ, p.Prime ∧ p < 673 ∧
    ((p : ℕ) : ZMod 673) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 673 - 1 → ((p : ℕ) : ZMod 673) ^ ((673 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 673) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 673 - 1 → ((Nat.factorial p : ℕ) : ZMod 673) ^ ((673 - 1) / d) ≠ 1) := by
  refine ⟨17, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 2, 2, 3, 7] : List ℕ).prod := by
      rw [show ([2, 2, 2, 2, 2, 3, 7] : List ℕ).prod = 673 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 2, 2, 3, 7] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 17) (e := (673 - 1) / 2) (q := 673) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 17) (e := (673 - 1) / 2) (q := 673) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 17) (e := (673 - 1) / 2) (q := 673) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 17) (e := (673 - 1) / 2) (q := 673) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 17) (e := (673 - 1) / 2) (q := 673) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 17) (e := (673 - 1) / 3) (q := 673) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 17) (e := (673 - 1) / 7) (q := 673) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 2, 2, 3, 7] : List ℕ).prod := by
      rw [show ([2, 2, 2, 2, 2, 3, 7] : List ℕ).prod = 673 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 2, 2, 3, 7] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 17) (e := (673 - 1) / 2) (q := 673) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 17) (e := (673 - 1) / 2) (q := 673) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 17) (e := (673 - 1) / 2) (q := 673) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 17) (e := (673 - 1) / 2) (q := 673) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 17) (e := (673 - 1) / 2) (q := 673) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 17) (e := (673 - 1) / 3) (q := 673) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 17) (e := (673 - 1) / 7) (q := 673) (by decide +kernel)
private lemma case_677 : ∃ p : ℕ, p.Prime ∧ p < 677 ∧
    ((p : ℕ) : ZMod 677) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 677 - 1 → ((p : ℕ) : ZMod 677) ^ ((677 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 677) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 677 - 1 → ((Nat.factorial p : ℕ) : ZMod 677) ^ ((677 - 1) / d) ≠ 1) := by
  refine ⟨2, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 13, 13] : List ℕ).prod := by
      rw [show ([2, 2, 13, 13] : List ℕ).prod = 677 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 13, 13] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 2) (e := (677 - 1) / 2) (q := 677) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (677 - 1) / 2) (q := 677) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (677 - 1) / 13) (q := 677) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (677 - 1) / 13) (q := 677) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 13, 13] : List ℕ).prod := by
      rw [show ([2, 2, 13, 13] : List ℕ).prod = 677 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 13, 13] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (677 - 1) / 2) (q := 677) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (677 - 1) / 2) (q := 677) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (677 - 1) / 13) (q := 677) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (677 - 1) / 13) (q := 677) (by decide +kernel)
private lemma case_683 : ∃ p : ℕ, p.Prime ∧ p < 683 ∧
    ((p : ℕ) : ZMod 683) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 683 - 1 → ((p : ℕ) : ZMod 683) ^ ((683 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 683) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 683 - 1 → ((Nat.factorial p : ℕ) : ZMod 683) ^ ((683 - 1) / d) ≠ 1) := by
  refine ⟨13, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 11, 31] : List ℕ).prod := by
      rw [show ([2, 11, 31] : List ℕ).prod = 683 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 11, 31] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 13) (e := (683 - 1) / 2) (q := 683) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 13) (e := (683 - 1) / 11) (q := 683) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 13) (e := (683 - 1) / 31) (q := 683) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 11, 31] : List ℕ).prod := by
      rw [show ([2, 11, 31] : List ℕ).prod = 683 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 11, 31] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 13) (e := (683 - 1) / 2) (q := 683) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 13) (e := (683 - 1) / 11) (q := 683) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 13) (e := (683 - 1) / 31) (q := 683) (by decide +kernel)
private lemma case_691 : ∃ p : ℕ, p.Prime ∧ p < 691 ∧
    ((p : ℕ) : ZMod 691) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 691 - 1 → ((p : ℕ) : ZMod 691) ^ ((691 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 691) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 691 - 1 → ((Nat.factorial p : ℕ) : ZMod 691) ^ ((691 - 1) / d) ≠ 1) := by
  refine ⟨13, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 5, 23] : List ℕ).prod := by
      rw [show ([2, 3, 5, 23] : List ℕ).prod = 691 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 5, 23] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 13) (e := (691 - 1) / 2) (q := 691) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 13) (e := (691 - 1) / 3) (q := 691) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 13) (e := (691 - 1) / 5) (q := 691) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 13) (e := (691 - 1) / 23) (q := 691) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 5, 23] : List ℕ).prod := by
      rw [show ([2, 3, 5, 23] : List ℕ).prod = 691 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 5, 23] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 13) (e := (691 - 1) / 2) (q := 691) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 13) (e := (691 - 1) / 3) (q := 691) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 13) (e := (691 - 1) / 5) (q := 691) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 13) (e := (691 - 1) / 23) (q := 691) (by decide +kernel)
private lemma case_701 : ∃ p : ℕ, p.Prime ∧ p < 701 ∧
    ((p : ℕ) : ZMod 701) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 701 - 1 → ((p : ℕ) : ZMod 701) ^ ((701 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 701) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 701 - 1 → ((Nat.factorial p : ℕ) : ZMod 701) ^ ((701 - 1) / d) ≠ 1) := by
  refine ⟨2, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 5, 5, 7] : List ℕ).prod := by
      rw [show ([2, 2, 5, 5, 7] : List ℕ).prod = 701 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 5, 5, 7] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 2) (e := (701 - 1) / 2) (q := 701) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (701 - 1) / 2) (q := 701) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (701 - 1) / 5) (q := 701) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (701 - 1) / 5) (q := 701) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (701 - 1) / 7) (q := 701) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 5, 5, 7] : List ℕ).prod := by
      rw [show ([2, 2, 5, 5, 7] : List ℕ).prod = 701 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 5, 5, 7] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (701 - 1) / 2) (q := 701) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (701 - 1) / 2) (q := 701) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (701 - 1) / 5) (q := 701) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (701 - 1) / 5) (q := 701) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (701 - 1) / 7) (q := 701) (by decide +kernel)
private lemma case_709 : ∃ p : ℕ, p.Prime ∧ p < 709 ∧
    ((p : ℕ) : ZMod 709) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 709 - 1 → ((p : ℕ) : ZMod 709) ^ ((709 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 709) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 709 - 1 → ((Nat.factorial p : ℕ) : ZMod 709) ^ ((709 - 1) / d) ≠ 1) := by
  refine ⟨2, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 3, 59] : List ℕ).prod := by
      rw [show ([2, 2, 3, 59] : List ℕ).prod = 709 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 3, 59] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 2) (e := (709 - 1) / 2) (q := 709) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (709 - 1) / 2) (q := 709) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (709 - 1) / 3) (q := 709) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (709 - 1) / 59) (q := 709) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 3, 59] : List ℕ).prod := by
      rw [show ([2, 2, 3, 59] : List ℕ).prod = 709 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 3, 59] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (709 - 1) / 2) (q := 709) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (709 - 1) / 2) (q := 709) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (709 - 1) / 3) (q := 709) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (709 - 1) / 59) (q := 709) (by decide +kernel)
private lemma case_727 : ∃ p : ℕ, p.Prime ∧ p < 727 ∧
    ((p : ℕ) : ZMod 727) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 727 - 1 → ((p : ℕ) : ZMod 727) ^ ((727 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 727) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 727 - 1 → ((Nat.factorial p : ℕ) : ZMod 727) ^ ((727 - 1) / d) ≠ 1) := by
  refine ⟨19, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 11, 11] : List ℕ).prod := by
      rw [show ([2, 3, 11, 11] : List ℕ).prod = 727 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 11, 11] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 19) (e := (727 - 1) / 2) (q := 727) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 19) (e := (727 - 1) / 3) (q := 727) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 19) (e := (727 - 1) / 11) (q := 727) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 19) (e := (727 - 1) / 11) (q := 727) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 11, 11] : List ℕ).prod := by
      rw [show ([2, 3, 11, 11] : List ℕ).prod = 727 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 11, 11] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 19) (e := (727 - 1) / 2) (q := 727) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 19) (e := (727 - 1) / 3) (q := 727) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 19) (e := (727 - 1) / 11) (q := 727) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 19) (e := (727 - 1) / 11) (q := 727) (by decide +kernel)
private lemma case_733 : ∃ p : ℕ, p.Prime ∧ p < 733 ∧
    ((p : ℕ) : ZMod 733) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 733 - 1 → ((p : ℕ) : ZMod 733) ^ ((733 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 733) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 733 - 1 → ((Nat.factorial p : ℕ) : ZMod 733) ^ ((733 - 1) / d) ≠ 1) := by
  refine ⟨13, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 3, 61] : List ℕ).prod := by
      rw [show ([2, 2, 3, 61] : List ℕ).prod = 733 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 3, 61] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 13) (e := (733 - 1) / 2) (q := 733) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 13) (e := (733 - 1) / 2) (q := 733) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 13) (e := (733 - 1) / 3) (q := 733) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 13) (e := (733 - 1) / 61) (q := 733) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 3, 61] : List ℕ).prod := by
      rw [show ([2, 2, 3, 61] : List ℕ).prod = 733 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 3, 61] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 13) (e := (733 - 1) / 2) (q := 733) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 13) (e := (733 - 1) / 2) (q := 733) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 13) (e := (733 - 1) / 3) (q := 733) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 13) (e := (733 - 1) / 61) (q := 733) (by decide +kernel)
private lemma case_739 : ∃ p : ℕ, p.Prime ∧ p < 739 ∧
    ((p : ℕ) : ZMod 739) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 739 - 1 → ((p : ℕ) : ZMod 739) ^ ((739 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 739) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 739 - 1 → ((Nat.factorial p : ℕ) : ZMod 739) ^ ((739 - 1) / d) ≠ 1) := by
  refine ⟨101, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 3, 41] : List ℕ).prod := by
      rw [show ([2, 3, 3, 41] : List ℕ).prod = 739 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 3, 41] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 101) (e := (739 - 1) / 2) (q := 739) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 101) (e := (739 - 1) / 3) (q := 739) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 101) (e := (739 - 1) / 3) (q := 739) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 101) (e := (739 - 1) / 41) (q := 739) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 3, 41] : List ℕ).prod := by
      rw [show ([2, 3, 3, 41] : List ℕ).prod = 739 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 3, 41] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 101) (e := (739 - 1) / 2) (q := 739) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 101) (e := (739 - 1) / 3) (q := 739) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 101) (e := (739 - 1) / 3) (q := 739) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 101) (e := (739 - 1) / 41) (q := 739) (by decide +kernel)
private lemma case_743 : ∃ p : ℕ, p.Prime ∧ p < 743 ∧
    ((p : ℕ) : ZMod 743) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 743 - 1 → ((p : ℕ) : ZMod 743) ^ ((743 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 743) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 743 - 1 → ((Nat.factorial p : ℕ) : ZMod 743) ^ ((743 - 1) / d) ≠ 1) := by
  refine ⟨5, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 7, 53] : List ℕ).prod := by
      rw [show ([2, 7, 53] : List ℕ).prod = 743 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 7, 53] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 5) (e := (743 - 1) / 2) (q := 743) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 5) (e := (743 - 1) / 7) (q := 743) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 5) (e := (743 - 1) / 53) (q := 743) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 7, 53] : List ℕ).prod := by
      rw [show ([2, 7, 53] : List ℕ).prod = 743 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 7, 53] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 5) (e := (743 - 1) / 2) (q := 743) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 5) (e := (743 - 1) / 7) (q := 743) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 5) (e := (743 - 1) / 53) (q := 743) (by decide +kernel)
private lemma case_751 : ∃ p : ℕ, p.Prime ∧ p < 751 ∧
    ((p : ℕ) : ZMod 751) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 751 - 1 → ((p : ℕ) : ZMod 751) ^ ((751 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 751) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 751 - 1 → ((Nat.factorial p : ℕ) : ZMod 751) ^ ((751 - 1) / d) ≠ 1) := by
  refine ⟨79, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 5, 5, 5] : List ℕ).prod := by
      rw [show ([2, 3, 5, 5, 5] : List ℕ).prod = 751 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 5, 5, 5] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 79) (e := (751 - 1) / 2) (q := 751) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 79) (e := (751 - 1) / 3) (q := 751) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 79) (e := (751 - 1) / 5) (q := 751) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 79) (e := (751 - 1) / 5) (q := 751) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 79) (e := (751 - 1) / 5) (q := 751) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 5, 5, 5] : List ℕ).prod := by
      rw [show ([2, 3, 5, 5, 5] : List ℕ).prod = 751 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 5, 5, 5] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 79) (e := (751 - 1) / 2) (q := 751) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 79) (e := (751 - 1) / 3) (q := 751) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 79) (e := (751 - 1) / 5) (q := 751) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 79) (e := (751 - 1) / 5) (q := 751) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 79) (e := (751 - 1) / 5) (q := 751) (by decide +kernel)
private lemma case_757 : ∃ p : ℕ, p.Prime ∧ p < 757 ∧
    ((p : ℕ) : ZMod 757) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 757 - 1 → ((p : ℕ) : ZMod 757) ^ ((757 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 757) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 757 - 1 → ((Nat.factorial p : ℕ) : ZMod 757) ^ ((757 - 1) / d) ≠ 1) := by
  refine ⟨2, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 3, 3, 3, 7] : List ℕ).prod := by
      rw [show ([2, 2, 3, 3, 3, 7] : List ℕ).prod = 757 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 3, 3, 3, 7] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 2) (e := (757 - 1) / 2) (q := 757) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (757 - 1) / 2) (q := 757) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (757 - 1) / 3) (q := 757) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (757 - 1) / 3) (q := 757) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (757 - 1) / 3) (q := 757) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (757 - 1) / 7) (q := 757) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 3, 3, 3, 7] : List ℕ).prod := by
      rw [show ([2, 2, 3, 3, 3, 7] : List ℕ).prod = 757 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 3, 3, 3, 7] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (757 - 1) / 2) (q := 757) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (757 - 1) / 2) (q := 757) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (757 - 1) / 3) (q := 757) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (757 - 1) / 3) (q := 757) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (757 - 1) / 3) (q := 757) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (757 - 1) / 7) (q := 757) (by decide +kernel)
private lemma case_761 : ∃ p : ℕ, p.Prime ∧ p < 761 ∧
    ((p : ℕ) : ZMod 761) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 761 - 1 → ((p : ℕ) : ZMod 761) ^ ((761 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 761) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 761 - 1 → ((Nat.factorial p : ℕ) : ZMod 761) ^ ((761 - 1) / d) ≠ 1) := by
  refine ⟨7, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 5, 19] : List ℕ).prod := by
      rw [show ([2, 2, 2, 5, 19] : List ℕ).prod = 761 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 5, 19] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 7) (e := (761 - 1) / 2) (q := 761) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 7) (e := (761 - 1) / 2) (q := 761) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 7) (e := (761 - 1) / 2) (q := 761) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 7) (e := (761 - 1) / 5) (q := 761) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 7) (e := (761 - 1) / 19) (q := 761) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 5, 19] : List ℕ).prod := by
      rw [show ([2, 2, 2, 5, 19] : List ℕ).prod = 761 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 5, 19] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 7) (e := (761 - 1) / 2) (q := 761) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 7) (e := (761 - 1) / 2) (q := 761) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 7) (e := (761 - 1) / 2) (q := 761) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 7) (e := (761 - 1) / 5) (q := 761) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 7) (e := (761 - 1) / 19) (q := 761) (by decide +kernel)
private lemma case_769 : ∃ p : ℕ, p.Prime ∧ p < 769 ∧
    ((p : ℕ) : ZMod 769) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 769 - 1 → ((p : ℕ) : ZMod 769) ^ ((769 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 769) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 769 - 1 → ((Nat.factorial p : ℕ) : ZMod 769) ^ ((769 - 1) / d) ≠ 1) := by
  refine ⟨13, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 2, 2, 2, 2, 2, 3] : List ℕ).prod := by
      rw [show ([2, 2, 2, 2, 2, 2, 2, 2, 3] : List ℕ).prod = 769 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 2, 2, 2, 2, 2, 3] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 13) (e := (769 - 1) / 2) (q := 769) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 13) (e := (769 - 1) / 2) (q := 769) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 13) (e := (769 - 1) / 2) (q := 769) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 13) (e := (769 - 1) / 2) (q := 769) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 13) (e := (769 - 1) / 2) (q := 769) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 13) (e := (769 - 1) / 2) (q := 769) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 13) (e := (769 - 1) / 2) (q := 769) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 13) (e := (769 - 1) / 2) (q := 769) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 13) (e := (769 - 1) / 3) (q := 769) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 2, 2, 2, 2, 2, 3] : List ℕ).prod := by
      rw [show ([2, 2, 2, 2, 2, 2, 2, 2, 3] : List ℕ).prod = 769 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 2, 2, 2, 2, 2, 3] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 13) (e := (769 - 1) / 2) (q := 769) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 13) (e := (769 - 1) / 2) (q := 769) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 13) (e := (769 - 1) / 2) (q := 769) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 13) (e := (769 - 1) / 2) (q := 769) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 13) (e := (769 - 1) / 2) (q := 769) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 13) (e := (769 - 1) / 2) (q := 769) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 13) (e := (769 - 1) / 2) (q := 769) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 13) (e := (769 - 1) / 2) (q := 769) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 13) (e := (769 - 1) / 3) (q := 769) (by decide +kernel)
private lemma case_773 : ∃ p : ℕ, p.Prime ∧ p < 773 ∧
    ((p : ℕ) : ZMod 773) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 773 - 1 → ((p : ℕ) : ZMod 773) ^ ((773 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 773) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 773 - 1 → ((Nat.factorial p : ℕ) : ZMod 773) ^ ((773 - 1) / d) ≠ 1) := by
  refine ⟨2, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 193] : List ℕ).prod := by
      rw [show ([2, 2, 193] : List ℕ).prod = 773 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 193] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 2) (e := (773 - 1) / 2) (q := 773) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (773 - 1) / 2) (q := 773) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (773 - 1) / 193) (q := 773) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 193] : List ℕ).prod := by
      rw [show ([2, 2, 193] : List ℕ).prod = 773 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 193] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (773 - 1) / 2) (q := 773) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (773 - 1) / 2) (q := 773) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (773 - 1) / 193) (q := 773) (by decide +kernel)
private lemma case_787 : ∃ p : ℕ, p.Prime ∧ p < 787 ∧
    ((p : ℕ) : ZMod 787) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 787 - 1 → ((p : ℕ) : ZMod 787) ^ ((787 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 787) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 787 - 1 → ((Nat.factorial p : ℕ) : ZMod 787) ^ ((787 - 1) / d) ≠ 1) := by
  refine ⟨2, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 131] : List ℕ).prod := by
      rw [show ([2, 3, 131] : List ℕ).prod = 787 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 131] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 2) (e := (787 - 1) / 2) (q := 787) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (787 - 1) / 3) (q := 787) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (787 - 1) / 131) (q := 787) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 131] : List ℕ).prod := by
      rw [show ([2, 3, 131] : List ℕ).prod = 787 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 131] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (787 - 1) / 2) (q := 787) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (787 - 1) / 3) (q := 787) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (787 - 1) / 131) (q := 787) (by decide +kernel)
private lemma case_797 : ∃ p : ℕ, p.Prime ∧ p < 797 ∧
    ((p : ℕ) : ZMod 797) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 797 - 1 → ((p : ℕ) : ZMod 797) ^ ((797 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 797) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 797 - 1 → ((Nat.factorial p : ℕ) : ZMod 797) ^ ((797 - 1) / d) ≠ 1) := by
  refine ⟨2, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 199] : List ℕ).prod := by
      rw [show ([2, 2, 199] : List ℕ).prod = 797 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 199] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 2) (e := (797 - 1) / 2) (q := 797) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (797 - 1) / 2) (q := 797) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (797 - 1) / 199) (q := 797) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 199] : List ℕ).prod := by
      rw [show ([2, 2, 199] : List ℕ).prod = 797 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 199] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (797 - 1) / 2) (q := 797) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (797 - 1) / 2) (q := 797) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (797 - 1) / 199) (q := 797) (by decide +kernel)
private lemma case_809 : ∃ p : ℕ, p.Prime ∧ p < 809 ∧
    ((p : ℕ) : ZMod 809) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 809 - 1 → ((p : ℕ) : ZMod 809) ^ ((809 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 809) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 809 - 1 → ((Nat.factorial p : ℕ) : ZMod 809) ^ ((809 - 1) / d) ≠ 1) := by
  refine ⟨3, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 101] : List ℕ).prod := by
      rw [show ([2, 2, 2, 101] : List ℕ).prod = 809 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 101] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 3) (e := (809 - 1) / 2) (q := 809) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (809 - 1) / 2) (q := 809) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (809 - 1) / 2) (q := 809) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (809 - 1) / 101) (q := 809) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 101] : List ℕ).prod := by
      rw [show ([2, 2, 2, 101] : List ℕ).prod = 809 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 101] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (809 - 1) / 2) (q := 809) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (809 - 1) / 2) (q := 809) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (809 - 1) / 2) (q := 809) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (809 - 1) / 101) (q := 809) (by decide +kernel)
private lemma case_811 : ∃ p : ℕ, p.Prime ∧ p < 811 ∧
    ((p : ℕ) : ZMod 811) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 811 - 1 → ((p : ℕ) : ZMod 811) ^ ((811 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 811) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 811 - 1 → ((Nat.factorial p : ℕ) : ZMod 811) ^ ((811 - 1) / d) ≠ 1) := by
  refine ⟨23, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 3, 3, 3, 5] : List ℕ).prod := by
      rw [show ([2, 3, 3, 3, 3, 5] : List ℕ).prod = 811 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 3, 3, 3, 5] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 23) (e := (811 - 1) / 2) (q := 811) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 23) (e := (811 - 1) / 3) (q := 811) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 23) (e := (811 - 1) / 3) (q := 811) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 23) (e := (811 - 1) / 3) (q := 811) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 23) (e := (811 - 1) / 3) (q := 811) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 23) (e := (811 - 1) / 5) (q := 811) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 3, 3, 3, 5] : List ℕ).prod := by
      rw [show ([2, 3, 3, 3, 3, 5] : List ℕ).prod = 811 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 3, 3, 3, 5] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 23) (e := (811 - 1) / 2) (q := 811) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 23) (e := (811 - 1) / 3) (q := 811) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 23) (e := (811 - 1) / 3) (q := 811) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 23) (e := (811 - 1) / 3) (q := 811) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 23) (e := (811 - 1) / 3) (q := 811) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 23) (e := (811 - 1) / 5) (q := 811) (by decide +kernel)
private lemma case_821 : ∃ p : ℕ, p.Prime ∧ p < 821 ∧
    ((p : ℕ) : ZMod 821) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 821 - 1 → ((p : ℕ) : ZMod 821) ^ ((821 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 821) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 821 - 1 → ((Nat.factorial p : ℕ) : ZMod 821) ^ ((821 - 1) / d) ≠ 1) := by
  refine ⟨2, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 5, 41] : List ℕ).prod := by
      rw [show ([2, 2, 5, 41] : List ℕ).prod = 821 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 5, 41] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 2) (e := (821 - 1) / 2) (q := 821) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (821 - 1) / 2) (q := 821) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (821 - 1) / 5) (q := 821) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (821 - 1) / 41) (q := 821) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 5, 41] : List ℕ).prod := by
      rw [show ([2, 2, 5, 41] : List ℕ).prod = 821 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 5, 41] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (821 - 1) / 2) (q := 821) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (821 - 1) / 2) (q := 821) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (821 - 1) / 5) (q := 821) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (821 - 1) / 41) (q := 821) (by decide +kernel)
private lemma case_823 : ∃ p : ℕ, p.Prime ∧ p < 823 ∧
    ((p : ℕ) : ZMod 823) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 823 - 1 → ((p : ℕ) : ZMod 823) ^ ((823 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 823) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 823 - 1 → ((Nat.factorial p : ℕ) : ZMod 823) ^ ((823 - 1) / d) ≠ 1) := by
  refine ⟨3, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 137] : List ℕ).prod := by
      rw [show ([2, 3, 137] : List ℕ).prod = 823 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 137] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 3) (e := (823 - 1) / 2) (q := 823) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (823 - 1) / 3) (q := 823) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (823 - 1) / 137) (q := 823) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 137] : List ℕ).prod := by
      rw [show ([2, 3, 137] : List ℕ).prod = 823 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 137] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (823 - 1) / 2) (q := 823) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (823 - 1) / 3) (q := 823) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (823 - 1) / 137) (q := 823) (by decide +kernel)
private lemma case_827 : ∃ p : ℕ, p.Prime ∧ p < 827 ∧
    ((p : ℕ) : ZMod 827) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 827 - 1 → ((p : ℕ) : ZMod 827) ^ ((827 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 827) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 827 - 1 → ((Nat.factorial p : ℕ) : ZMod 827) ^ ((827 - 1) / d) ≠ 1) := by
  refine ⟨2, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 7, 59] : List ℕ).prod := by
      rw [show ([2, 7, 59] : List ℕ).prod = 827 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 7, 59] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 2) (e := (827 - 1) / 2) (q := 827) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (827 - 1) / 7) (q := 827) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (827 - 1) / 59) (q := 827) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 7, 59] : List ℕ).prod := by
      rw [show ([2, 7, 59] : List ℕ).prod = 827 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 7, 59] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (827 - 1) / 2) (q := 827) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (827 - 1) / 7) (q := 827) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (827 - 1) / 59) (q := 827) (by decide +kernel)
private lemma case_829 : ∃ p : ℕ, p.Prime ∧ p < 829 ∧
    ((p : ℕ) : ZMod 829) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 829 - 1 → ((p : ℕ) : ZMod 829) ^ ((829 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 829) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 829 - 1 → ((Nat.factorial p : ℕ) : ZMod 829) ^ ((829 - 1) / d) ≠ 1) := by
  refine ⟨2, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 3, 3, 23] : List ℕ).prod := by
      rw [show ([2, 2, 3, 3, 23] : List ℕ).prod = 829 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 3, 3, 23] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 2) (e := (829 - 1) / 2) (q := 829) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (829 - 1) / 2) (q := 829) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (829 - 1) / 3) (q := 829) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (829 - 1) / 3) (q := 829) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (829 - 1) / 23) (q := 829) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 3, 3, 23] : List ℕ).prod := by
      rw [show ([2, 2, 3, 3, 23] : List ℕ).prod = 829 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 3, 3, 23] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (829 - 1) / 2) (q := 829) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (829 - 1) / 2) (q := 829) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (829 - 1) / 3) (q := 829) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (829 - 1) / 3) (q := 829) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (829 - 1) / 23) (q := 829) (by decide +kernel)
private lemma case_853 : ∃ p : ℕ, p.Prime ∧ p < 853 ∧
    ((p : ℕ) : ZMod 853) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 853 - 1 → ((p : ℕ) : ZMod 853) ^ ((853 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 853) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 853 - 1 → ((Nat.factorial p : ℕ) : ZMod 853) ^ ((853 - 1) / d) ≠ 1) := by
  refine ⟨2, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 3, 71] : List ℕ).prod := by
      rw [show ([2, 2, 3, 71] : List ℕ).prod = 853 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 3, 71] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 2) (e := (853 - 1) / 2) (q := 853) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (853 - 1) / 2) (q := 853) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (853 - 1) / 3) (q := 853) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (853 - 1) / 71) (q := 853) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 3, 71] : List ℕ).prod := by
      rw [show ([2, 2, 3, 71] : List ℕ).prod = 853 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 3, 71] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (853 - 1) / 2) (q := 853) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (853 - 1) / 2) (q := 853) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (853 - 1) / 3) (q := 853) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (853 - 1) / 71) (q := 853) (by decide +kernel)
private lemma case_857 : ∃ p : ℕ, p.Prime ∧ p < 857 ∧
    ((p : ℕ) : ZMod 857) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 857 - 1 → ((p : ℕ) : ZMod 857) ^ ((857 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 857) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 857 - 1 → ((Nat.factorial p : ℕ) : ZMod 857) ^ ((857 - 1) / d) ≠ 1) := by
  refine ⟨3, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 107] : List ℕ).prod := by
      rw [show ([2, 2, 2, 107] : List ℕ).prod = 857 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 107] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 3) (e := (857 - 1) / 2) (q := 857) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (857 - 1) / 2) (q := 857) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (857 - 1) / 2) (q := 857) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (857 - 1) / 107) (q := 857) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 107] : List ℕ).prod := by
      rw [show ([2, 2, 2, 107] : List ℕ).prod = 857 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 107] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (857 - 1) / 2) (q := 857) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (857 - 1) / 2) (q := 857) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (857 - 1) / 2) (q := 857) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (857 - 1) / 107) (q := 857) (by decide +kernel)
private lemma case_859 : ∃ p : ℕ, p.Prime ∧ p < 859 ∧
    ((p : ℕ) : ZMod 859) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 859 - 1 → ((p : ℕ) : ZMod 859) ^ ((859 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 859) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 859 - 1 → ((Nat.factorial p : ℕ) : ZMod 859) ^ ((859 - 1) / d) ≠ 1) := by
  refine ⟨2, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 11, 13] : List ℕ).prod := by
      rw [show ([2, 3, 11, 13] : List ℕ).prod = 859 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 11, 13] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 2) (e := (859 - 1) / 2) (q := 859) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (859 - 1) / 3) (q := 859) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (859 - 1) / 11) (q := 859) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (859 - 1) / 13) (q := 859) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 11, 13] : List ℕ).prod := by
      rw [show ([2, 3, 11, 13] : List ℕ).prod = 859 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 11, 13] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (859 - 1) / 2) (q := 859) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (859 - 1) / 3) (q := 859) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (859 - 1) / 11) (q := 859) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (859 - 1) / 13) (q := 859) (by decide +kernel)
private lemma case_877 : ∃ p : ℕ, p.Prime ∧ p < 877 ∧
    ((p : ℕ) : ZMod 877) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 877 - 1 → ((p : ℕ) : ZMod 877) ^ ((877 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 877) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 877 - 1 → ((Nat.factorial p : ℕ) : ZMod 877) ^ ((877 - 1) / d) ≠ 1) := by
  refine ⟨2, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 3, 73] : List ℕ).prod := by
      rw [show ([2, 2, 3, 73] : List ℕ).prod = 877 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 3, 73] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 2) (e := (877 - 1) / 2) (q := 877) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (877 - 1) / 2) (q := 877) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (877 - 1) / 3) (q := 877) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (877 - 1) / 73) (q := 877) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 3, 73] : List ℕ).prod := by
      rw [show ([2, 2, 3, 73] : List ℕ).prod = 877 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 3, 73] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (877 - 1) / 2) (q := 877) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (877 - 1) / 2) (q := 877) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (877 - 1) / 3) (q := 877) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (877 - 1) / 73) (q := 877) (by decide +kernel)
private lemma case_881 : ∃ p : ℕ, p.Prime ∧ p < 881 ∧
    ((p : ℕ) : ZMod 881) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 881 - 1 → ((p : ℕ) : ZMod 881) ^ ((881 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 881) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 881 - 1 → ((Nat.factorial p : ℕ) : ZMod 881) ^ ((881 - 1) / d) ≠ 1) := by
  refine ⟨3, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 2, 5, 11] : List ℕ).prod := by
      rw [show ([2, 2, 2, 2, 5, 11] : List ℕ).prod = 881 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 2, 5, 11] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 3) (e := (881 - 1) / 2) (q := 881) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (881 - 1) / 2) (q := 881) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (881 - 1) / 2) (q := 881) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (881 - 1) / 2) (q := 881) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (881 - 1) / 5) (q := 881) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (881 - 1) / 11) (q := 881) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 2, 5, 11] : List ℕ).prod := by
      rw [show ([2, 2, 2, 2, 5, 11] : List ℕ).prod = 881 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 2, 5, 11] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (881 - 1) / 2) (q := 881) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (881 - 1) / 2) (q := 881) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (881 - 1) / 2) (q := 881) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (881 - 1) / 2) (q := 881) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (881 - 1) / 5) (q := 881) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (881 - 1) / 11) (q := 881) (by decide +kernel)
private lemma case_883 : ∃ p : ℕ, p.Prime ∧ p < 883 ∧
    ((p : ℕ) : ZMod 883) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 883 - 1 → ((p : ℕ) : ZMod 883) ^ ((883 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 883) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 883 - 1 → ((Nat.factorial p : ℕ) : ZMod 883) ^ ((883 - 1) / d) ≠ 1) := by
  refine ⟨2, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 3, 7, 7] : List ℕ).prod := by
      rw [show ([2, 3, 3, 7, 7] : List ℕ).prod = 883 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 3, 7, 7] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 2) (e := (883 - 1) / 2) (q := 883) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (883 - 1) / 3) (q := 883) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (883 - 1) / 3) (q := 883) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (883 - 1) / 7) (q := 883) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (883 - 1) / 7) (q := 883) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 3, 7, 7] : List ℕ).prod := by
      rw [show ([2, 3, 3, 7, 7] : List ℕ).prod = 883 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 3, 7, 7] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (883 - 1) / 2) (q := 883) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (883 - 1) / 3) (q := 883) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (883 - 1) / 3) (q := 883) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (883 - 1) / 7) (q := 883) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (883 - 1) / 7) (q := 883) (by decide +kernel)
private lemma case_907 : ∃ p : ℕ, p.Prime ∧ p < 907 ∧
    ((p : ℕ) : ZMod 907) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 907 - 1 → ((p : ℕ) : ZMod 907) ^ ((907 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 907) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 907 - 1 → ((Nat.factorial p : ℕ) : ZMod 907) ^ ((907 - 1) / d) ≠ 1) := by
  refine ⟨2, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 151] : List ℕ).prod := by
      rw [show ([2, 3, 151] : List ℕ).prod = 907 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 151] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 2) (e := (907 - 1) / 2) (q := 907) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (907 - 1) / 3) (q := 907) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (907 - 1) / 151) (q := 907) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 151] : List ℕ).prod := by
      rw [show ([2, 3, 151] : List ℕ).prod = 907 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 151] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (907 - 1) / 2) (q := 907) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (907 - 1) / 3) (q := 907) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (907 - 1) / 151) (q := 907) (by decide +kernel)
private lemma case_911 : ∃ p : ℕ, p.Prime ∧ p < 911 ∧
    ((p : ℕ) : ZMod 911) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 911 - 1 → ((p : ℕ) : ZMod 911) ^ ((911 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 911) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 911 - 1 → ((Nat.factorial p : ℕ) : ZMod 911) ^ ((911 - 1) / d) ≠ 1) := by
  refine ⟨79, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 5, 7, 13] : List ℕ).prod := by
      rw [show ([2, 5, 7, 13] : List ℕ).prod = 911 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 5, 7, 13] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 79) (e := (911 - 1) / 2) (q := 911) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 79) (e := (911 - 1) / 5) (q := 911) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 79) (e := (911 - 1) / 7) (q := 911) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 79) (e := (911 - 1) / 13) (q := 911) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 5, 7, 13] : List ℕ).prod := by
      rw [show ([2, 5, 7, 13] : List ℕ).prod = 911 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 5, 7, 13] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 79) (e := (911 - 1) / 2) (q := 911) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 79) (e := (911 - 1) / 5) (q := 911) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 79) (e := (911 - 1) / 7) (q := 911) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 79) (e := (911 - 1) / 13) (q := 911) (by decide +kernel)
private lemma case_919 : ∃ p : ℕ, p.Prime ∧ p < 919 ∧
    ((p : ℕ) : ZMod 919) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 919 - 1 → ((p : ℕ) : ZMod 919) ^ ((919 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 919) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 919 - 1 → ((Nat.factorial p : ℕ) : ZMod 919) ^ ((919 - 1) / d) ≠ 1) := by
  refine ⟨19, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 3, 3, 17] : List ℕ).prod := by
      rw [show ([2, 3, 3, 3, 17] : List ℕ).prod = 919 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 3, 3, 17] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 19) (e := (919 - 1) / 2) (q := 919) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 19) (e := (919 - 1) / 3) (q := 919) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 19) (e := (919 - 1) / 3) (q := 919) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 19) (e := (919 - 1) / 3) (q := 919) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 19) (e := (919 - 1) / 17) (q := 919) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 3, 3, 17] : List ℕ).prod := by
      rw [show ([2, 3, 3, 3, 17] : List ℕ).prod = 919 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 3, 3, 17] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 19) (e := (919 - 1) / 2) (q := 919) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 19) (e := (919 - 1) / 3) (q := 919) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 19) (e := (919 - 1) / 3) (q := 919) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 19) (e := (919 - 1) / 3) (q := 919) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 19) (e := (919 - 1) / 17) (q := 919) (by decide +kernel)
private lemma case_929 : ∃ p : ℕ, p.Prime ∧ p < 929 ∧
    ((p : ℕ) : ZMod 929) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 929 - 1 → ((p : ℕ) : ZMod 929) ^ ((929 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 929) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 929 - 1 → ((Nat.factorial p : ℕ) : ZMod 929) ^ ((929 - 1) / d) ≠ 1) := by
  refine ⟨3, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 2, 2, 29] : List ℕ).prod := by
      rw [show ([2, 2, 2, 2, 2, 29] : List ℕ).prod = 929 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 2, 2, 29] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 3) (e := (929 - 1) / 2) (q := 929) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (929 - 1) / 2) (q := 929) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (929 - 1) / 2) (q := 929) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (929 - 1) / 2) (q := 929) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (929 - 1) / 2) (q := 929) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (929 - 1) / 29) (q := 929) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 2, 2, 29] : List ℕ).prod := by
      rw [show ([2, 2, 2, 2, 2, 29] : List ℕ).prod = 929 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 2, 2, 29] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (929 - 1) / 2) (q := 929) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (929 - 1) / 2) (q := 929) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (929 - 1) / 2) (q := 929) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (929 - 1) / 2) (q := 929) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (929 - 1) / 2) (q := 929) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (929 - 1) / 29) (q := 929) (by decide +kernel)
private lemma case_937 : ∃ p : ℕ, p.Prime ∧ p < 937 ∧
    ((p : ℕ) : ZMod 937) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 937 - 1 → ((p : ℕ) : ZMod 937) ^ ((937 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 937) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 937 - 1 → ((Nat.factorial p : ℕ) : ZMod 937) ^ ((937 - 1) / d) ≠ 1) := by
  refine ⟨43, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 3, 3, 13] : List ℕ).prod := by
      rw [show ([2, 2, 2, 3, 3, 13] : List ℕ).prod = 937 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 3, 3, 13] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 43) (e := (937 - 1) / 2) (q := 937) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 43) (e := (937 - 1) / 2) (q := 937) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 43) (e := (937 - 1) / 2) (q := 937) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 43) (e := (937 - 1) / 3) (q := 937) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 43) (e := (937 - 1) / 3) (q := 937) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 43) (e := (937 - 1) / 13) (q := 937) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 3, 3, 13] : List ℕ).prod := by
      rw [show ([2, 2, 2, 3, 3, 13] : List ℕ).prod = 937 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 3, 3, 13] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 43) (e := (937 - 1) / 2) (q := 937) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 43) (e := (937 - 1) / 2) (q := 937) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 43) (e := (937 - 1) / 2) (q := 937) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 43) (e := (937 - 1) / 3) (q := 937) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 43) (e := (937 - 1) / 3) (q := 937) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 43) (e := (937 - 1) / 13) (q := 937) (by decide +kernel)
private lemma case_941 : ∃ p : ℕ, p.Prime ∧ p < 941 ∧
    ((p : ℕ) : ZMod 941) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 941 - 1 → ((p : ℕ) : ZMod 941) ^ ((941 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 941) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 941 - 1 → ((Nat.factorial p : ℕ) : ZMod 941) ^ ((941 - 1) / d) ≠ 1) := by
  refine ⟨2, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 5, 47] : List ℕ).prod := by
      rw [show ([2, 2, 5, 47] : List ℕ).prod = 941 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 5, 47] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 2) (e := (941 - 1) / 2) (q := 941) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (941 - 1) / 2) (q := 941) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (941 - 1) / 5) (q := 941) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (941 - 1) / 47) (q := 941) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 5, 47] : List ℕ).prod := by
      rw [show ([2, 2, 5, 47] : List ℕ).prod = 941 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 5, 47] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (941 - 1) / 2) (q := 941) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (941 - 1) / 2) (q := 941) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (941 - 1) / 5) (q := 941) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (941 - 1) / 47) (q := 941) (by decide +kernel)
private lemma case_947 : ∃ p : ℕ, p.Prime ∧ p < 947 ∧
    ((p : ℕ) : ZMod 947) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 947 - 1 → ((p : ℕ) : ZMod 947) ^ ((947 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 947) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 947 - 1 → ((Nat.factorial p : ℕ) : ZMod 947) ^ ((947 - 1) / d) ≠ 1) := by
  refine ⟨2, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 11, 43] : List ℕ).prod := by
      rw [show ([2, 11, 43] : List ℕ).prod = 947 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 11, 43] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 2) (e := (947 - 1) / 2) (q := 947) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (947 - 1) / 11) (q := 947) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (947 - 1) / 43) (q := 947) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 11, 43] : List ℕ).prod := by
      rw [show ([2, 11, 43] : List ℕ).prod = 947 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 11, 43] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (947 - 1) / 2) (q := 947) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (947 - 1) / 11) (q := 947) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (947 - 1) / 43) (q := 947) (by decide +kernel)
private lemma case_953 : ∃ p : ℕ, p.Prime ∧ p < 953 ∧
    ((p : ℕ) : ZMod 953) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 953 - 1 → ((p : ℕ) : ZMod 953) ^ ((953 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 953) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 953 - 1 → ((Nat.factorial p : ℕ) : ZMod 953) ^ ((953 - 1) / d) ≠ 1) := by
  refine ⟨3, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 7, 17] : List ℕ).prod := by
      rw [show ([2, 2, 2, 7, 17] : List ℕ).prod = 953 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 7, 17] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 3) (e := (953 - 1) / 2) (q := 953) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (953 - 1) / 2) (q := 953) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (953 - 1) / 2) (q := 953) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (953 - 1) / 7) (q := 953) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (953 - 1) / 17) (q := 953) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 7, 17] : List ℕ).prod := by
      rw [show ([2, 2, 2, 7, 17] : List ℕ).prod = 953 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 7, 17] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (953 - 1) / 2) (q := 953) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (953 - 1) / 2) (q := 953) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (953 - 1) / 2) (q := 953) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (953 - 1) / 7) (q := 953) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (953 - 1) / 17) (q := 953) (by decide +kernel)
private lemma case_967 : ∃ p : ℕ, p.Prime ∧ p < 967 ∧
    ((p : ℕ) : ZMod 967) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 967 - 1 → ((p : ℕ) : ZMod 967) ^ ((967 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 967) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 967 - 1 → ((Nat.factorial p : ℕ) : ZMod 967) ^ ((967 - 1) / d) ≠ 1) := by
  refine ⟨19, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 7, 23] : List ℕ).prod := by
      rw [show ([2, 3, 7, 23] : List ℕ).prod = 967 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 7, 23] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 19) (e := (967 - 1) / 2) (q := 967) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 19) (e := (967 - 1) / 3) (q := 967) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 19) (e := (967 - 1) / 7) (q := 967) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 19) (e := (967 - 1) / 23) (q := 967) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 7, 23] : List ℕ).prod := by
      rw [show ([2, 3, 7, 23] : List ℕ).prod = 967 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 7, 23] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 19) (e := (967 - 1) / 2) (q := 967) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 19) (e := (967 - 1) / 3) (q := 967) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 19) (e := (967 - 1) / 7) (q := 967) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 19) (e := (967 - 1) / 23) (q := 967) (by decide +kernel)
private lemma case_971 : ∃ p : ℕ, p.Prime ∧ p < 971 ∧
    ((p : ℕ) : ZMod 971) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 971 - 1 → ((p : ℕ) : ZMod 971) ^ ((971 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 971) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 971 - 1 → ((Nat.factorial p : ℕ) : ZMod 971) ^ ((971 - 1) / d) ≠ 1) := by
  refine ⟨11, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 5, 97] : List ℕ).prod := by
      rw [show ([2, 5, 97] : List ℕ).prod = 971 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 5, 97] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 11) (e := (971 - 1) / 2) (q := 971) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 11) (e := (971 - 1) / 5) (q := 971) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 11) (e := (971 - 1) / 97) (q := 971) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 5, 97] : List ℕ).prod := by
      rw [show ([2, 5, 97] : List ℕ).prod = 971 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 5, 97] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 11) (e := (971 - 1) / 2) (q := 971) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 11) (e := (971 - 1) / 5) (q := 971) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 11) (e := (971 - 1) / 97) (q := 971) (by decide +kernel)
private lemma case_977 : ∃ p : ℕ, p.Prime ∧ p < 977 ∧
    ((p : ℕ) : ZMod 977) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 977 - 1 → ((p : ℕ) : ZMod 977) ^ ((977 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 977) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 977 - 1 → ((Nat.factorial p : ℕ) : ZMod 977) ^ ((977 - 1) / d) ≠ 1) := by
  refine ⟨3, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 2, 61] : List ℕ).prod := by
      rw [show ([2, 2, 2, 2, 61] : List ℕ).prod = 977 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 2, 61] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 3) (e := (977 - 1) / 2) (q := 977) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (977 - 1) / 2) (q := 977) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (977 - 1) / 2) (q := 977) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (977 - 1) / 2) (q := 977) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (977 - 1) / 61) (q := 977) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 2, 61] : List ℕ).prod := by
      rw [show ([2, 2, 2, 2, 61] : List ℕ).prod = 977 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 2, 61] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (977 - 1) / 2) (q := 977) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (977 - 1) / 2) (q := 977) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (977 - 1) / 2) (q := 977) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (977 - 1) / 2) (q := 977) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (977 - 1) / 61) (q := 977) (by decide +kernel)
private lemma case_991 : ∃ p : ℕ, p.Prime ∧ p < 991 ∧
    ((p : ℕ) : ZMod 991) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 991 - 1 → ((p : ℕ) : ZMod 991) ^ ((991 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 991) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 991 - 1 → ((Nat.factorial p : ℕ) : ZMod 991) ^ ((991 - 1) / d) ≠ 1) := by
  refine ⟨7, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 3, 5, 11] : List ℕ).prod := by
      rw [show ([2, 3, 3, 5, 11] : List ℕ).prod = 991 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 3, 5, 11] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 7) (e := (991 - 1) / 2) (q := 991) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 7) (e := (991 - 1) / 3) (q := 991) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 7) (e := (991 - 1) / 3) (q := 991) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 7) (e := (991 - 1) / 5) (q := 991) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 7) (e := (991 - 1) / 11) (q := 991) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 3, 5, 11] : List ℕ).prod := by
      rw [show ([2, 3, 3, 5, 11] : List ℕ).prod = 991 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 3, 5, 11] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 7) (e := (991 - 1) / 2) (q := 991) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 7) (e := (991 - 1) / 3) (q := 991) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 7) (e := (991 - 1) / 3) (q := 991) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 7) (e := (991 - 1) / 5) (q := 991) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 7) (e := (991 - 1) / 11) (q := 991) (by decide +kernel)
private lemma case_997 : ∃ p : ℕ, p.Prime ∧ p < 997 ∧
    ((p : ℕ) : ZMod 997) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 997 - 1 → ((p : ℕ) : ZMod 997) ^ ((997 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 997) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 997 - 1 → ((Nat.factorial p : ℕ) : ZMod 997) ^ ((997 - 1) / d) ≠ 1) := by
  refine ⟨29, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 3, 83] : List ℕ).prod := by
      rw [show ([2, 2, 3, 83] : List ℕ).prod = 997 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 3, 83] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 29) (e := (997 - 1) / 2) (q := 997) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 29) (e := (997 - 1) / 2) (q := 997) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 29) (e := (997 - 1) / 3) (q := 997) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 29) (e := (997 - 1) / 83) (q := 997) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 3, 83] : List ℕ).prod := by
      rw [show ([2, 2, 3, 83] : List ℕ).prod = 997 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 3, 83] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 29) (e := (997 - 1) / 2) (q := 997) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 29) (e := (997 - 1) / 2) (q := 997) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 29) (e := (997 - 1) / 3) (q := 997) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 29) (e := (997 - 1) / 83) (q := 997) (by decide +kernel)
private lemma case_1009 : ∃ p : ℕ, p.Prime ∧ p < 1009 ∧
    ((p : ℕ) : ZMod 1009) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1009 - 1 → ((p : ℕ) : ZMod 1009) ^ ((1009 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 1009) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1009 - 1 → ((Nat.factorial p : ℕ) : ZMod 1009) ^ ((1009 - 1) / d) ≠ 1) := by
  refine ⟨11, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 2, 3, 3, 7] : List ℕ).prod := by
      rw [show ([2, 2, 2, 2, 3, 3, 7] : List ℕ).prod = 1009 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 2, 3, 3, 7] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 11) (e := (1009 - 1) / 2) (q := 1009) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 11) (e := (1009 - 1) / 2) (q := 1009) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 11) (e := (1009 - 1) / 2) (q := 1009) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 11) (e := (1009 - 1) / 2) (q := 1009) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 11) (e := (1009 - 1) / 3) (q := 1009) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 11) (e := (1009 - 1) / 3) (q := 1009) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 11) (e := (1009 - 1) / 7) (q := 1009) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 2, 3, 3, 7] : List ℕ).prod := by
      rw [show ([2, 2, 2, 2, 3, 3, 7] : List ℕ).prod = 1009 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 2, 3, 3, 7] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 11) (e := (1009 - 1) / 2) (q := 1009) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 11) (e := (1009 - 1) / 2) (q := 1009) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 11) (e := (1009 - 1) / 2) (q := 1009) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 11) (e := (1009 - 1) / 2) (q := 1009) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 11) (e := (1009 - 1) / 3) (q := 1009) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 11) (e := (1009 - 1) / 3) (q := 1009) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 11) (e := (1009 - 1) / 7) (q := 1009) (by decide +kernel)
private lemma case_1013 : ∃ p : ℕ, p.Prime ∧ p < 1013 ∧
    ((p : ℕ) : ZMod 1013) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1013 - 1 → ((p : ℕ) : ZMod 1013) ^ ((1013 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 1013) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1013 - 1 → ((Nat.factorial p : ℕ) : ZMod 1013) ^ ((1013 - 1) / d) ≠ 1) := by
  refine ⟨5, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 11, 23] : List ℕ).prod := by
      rw [show ([2, 2, 11, 23] : List ℕ).prod = 1013 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 11, 23] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 5) (e := (1013 - 1) / 2) (q := 1013) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 5) (e := (1013 - 1) / 2) (q := 1013) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 5) (e := (1013 - 1) / 11) (q := 1013) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 5) (e := (1013 - 1) / 23) (q := 1013) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 11, 23] : List ℕ).prod := by
      rw [show ([2, 2, 11, 23] : List ℕ).prod = 1013 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 11, 23] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 5) (e := (1013 - 1) / 2) (q := 1013) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 5) (e := (1013 - 1) / 2) (q := 1013) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 5) (e := (1013 - 1) / 11) (q := 1013) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 5) (e := (1013 - 1) / 23) (q := 1013) (by decide +kernel)
private lemma case_1021 : ∃ p : ℕ, p.Prime ∧ p < 1021 ∧
    ((p : ℕ) : ZMod 1021) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1021 - 1 → ((p : ℕ) : ZMod 1021) ^ ((1021 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 1021) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1021 - 1 → ((Nat.factorial p : ℕ) : ZMod 1021) ^ ((1021 - 1) / d) ≠ 1) := by
  refine ⟨239, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 3, 5, 17] : List ℕ).prod := by
      rw [show ([2, 2, 3, 5, 17] : List ℕ).prod = 1021 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 3, 5, 17] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 239) (e := (1021 - 1) / 2) (q := 1021) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 239) (e := (1021 - 1) / 2) (q := 1021) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 239) (e := (1021 - 1) / 3) (q := 1021) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 239) (e := (1021 - 1) / 5) (q := 1021) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 239) (e := (1021 - 1) / 17) (q := 1021) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 3, 5, 17] : List ℕ).prod := by
      rw [show ([2, 2, 3, 5, 17] : List ℕ).prod = 1021 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 3, 5, 17] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 239) (e := (1021 - 1) / 2) (q := 1021) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 239) (e := (1021 - 1) / 2) (q := 1021) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 239) (e := (1021 - 1) / 3) (q := 1021) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 239) (e := (1021 - 1) / 5) (q := 1021) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 239) (e := (1021 - 1) / 17) (q := 1021) (by decide +kernel)
private lemma case_1031 : ∃ p : ℕ, p.Prime ∧ p < 1031 ∧
    ((p : ℕ) : ZMod 1031) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1031 - 1 → ((p : ℕ) : ZMod 1031) ^ ((1031 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 1031) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1031 - 1 → ((Nat.factorial p : ℕ) : ZMod 1031) ^ ((1031 - 1) / d) ≠ 1) := by
  refine ⟨59, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 5, 103] : List ℕ).prod := by
      rw [show ([2, 5, 103] : List ℕ).prod = 1031 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 5, 103] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 59) (e := (1031 - 1) / 2) (q := 1031) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 59) (e := (1031 - 1) / 5) (q := 1031) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 59) (e := (1031 - 1) / 103) (q := 1031) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 5, 103] : List ℕ).prod := by
      rw [show ([2, 5, 103] : List ℕ).prod = 1031 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 5, 103] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 59) (e := (1031 - 1) / 2) (q := 1031) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 59) (e := (1031 - 1) / 5) (q := 1031) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 59) (e := (1031 - 1) / 103) (q := 1031) (by decide +kernel)
private lemma case_1033 : ∃ p : ℕ, p.Prime ∧ p < 1033 ∧
    ((p : ℕ) : ZMod 1033) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1033 - 1 → ((p : ℕ) : ZMod 1033) ^ ((1033 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 1033) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1033 - 1 → ((Nat.factorial p : ℕ) : ZMod 1033) ^ ((1033 - 1) / d) ≠ 1) := by
  refine ⟨11, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 3, 43] : List ℕ).prod := by
      rw [show ([2, 2, 2, 3, 43] : List ℕ).prod = 1033 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 3, 43] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 11) (e := (1033 - 1) / 2) (q := 1033) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 11) (e := (1033 - 1) / 2) (q := 1033) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 11) (e := (1033 - 1) / 2) (q := 1033) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 11) (e := (1033 - 1) / 3) (q := 1033) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 11) (e := (1033 - 1) / 43) (q := 1033) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 3, 43] : List ℕ).prod := by
      rw [show ([2, 2, 2, 3, 43] : List ℕ).prod = 1033 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 3, 43] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 11) (e := (1033 - 1) / 2) (q := 1033) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 11) (e := (1033 - 1) / 2) (q := 1033) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 11) (e := (1033 - 1) / 2) (q := 1033) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 11) (e := (1033 - 1) / 3) (q := 1033) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 11) (e := (1033 - 1) / 43) (q := 1033) (by decide +kernel)
private lemma case_1039 : ∃ p : ℕ, p.Prime ∧ p < 1039 ∧
    ((p : ℕ) : ZMod 1039) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1039 - 1 → ((p : ℕ) : ZMod 1039) ^ ((1039 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 1039) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1039 - 1 → ((Nat.factorial p : ℕ) : ZMod 1039) ^ ((1039 - 1) / d) ≠ 1) := by
  refine ⟨3, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 173] : List ℕ).prod := by
      rw [show ([2, 3, 173] : List ℕ).prod = 1039 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 173] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 3) (e := (1039 - 1) / 2) (q := 1039) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (1039 - 1) / 3) (q := 1039) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (1039 - 1) / 173) (q := 1039) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 173] : List ℕ).prod := by
      rw [show ([2, 3, 173] : List ℕ).prod = 1039 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 173] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (1039 - 1) / 2) (q := 1039) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (1039 - 1) / 3) (q := 1039) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (1039 - 1) / 173) (q := 1039) (by decide +kernel)
private lemma case_1049 : ∃ p : ℕ, p.Prime ∧ p < 1049 ∧
    ((p : ℕ) : ZMod 1049) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1049 - 1 → ((p : ℕ) : ZMod 1049) ^ ((1049 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 1049) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1049 - 1 → ((Nat.factorial p : ℕ) : ZMod 1049) ^ ((1049 - 1) / d) ≠ 1) := by
  refine ⟨3, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 131] : List ℕ).prod := by
      rw [show ([2, 2, 2, 131] : List ℕ).prod = 1049 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 131] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 3) (e := (1049 - 1) / 2) (q := 1049) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (1049 - 1) / 2) (q := 1049) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (1049 - 1) / 2) (q := 1049) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (1049 - 1) / 131) (q := 1049) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 131] : List ℕ).prod := by
      rw [show ([2, 2, 2, 131] : List ℕ).prod = 1049 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 131] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (1049 - 1) / 2) (q := 1049) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (1049 - 1) / 2) (q := 1049) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (1049 - 1) / 2) (q := 1049) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (1049 - 1) / 131) (q := 1049) (by decide +kernel)
private lemma case_1051 : ∃ p : ℕ, p.Prime ∧ p < 1051 ∧
    ((p : ℕ) : ZMod 1051) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1051 - 1 → ((p : ℕ) : ZMod 1051) ^ ((1051 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 1051) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1051 - 1 → ((Nat.factorial p : ℕ) : ZMod 1051) ^ ((1051 - 1) / d) ≠ 1) := by
  refine ⟨17, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 5, 5, 7] : List ℕ).prod := by
      rw [show ([2, 3, 5, 5, 7] : List ℕ).prod = 1051 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 5, 5, 7] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 17) (e := (1051 - 1) / 2) (q := 1051) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 17) (e := (1051 - 1) / 3) (q := 1051) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 17) (e := (1051 - 1) / 5) (q := 1051) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 17) (e := (1051 - 1) / 5) (q := 1051) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 17) (e := (1051 - 1) / 7) (q := 1051) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 5, 5, 7] : List ℕ).prod := by
      rw [show ([2, 3, 5, 5, 7] : List ℕ).prod = 1051 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 5, 5, 7] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 17) (e := (1051 - 1) / 2) (q := 1051) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 17) (e := (1051 - 1) / 3) (q := 1051) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 17) (e := (1051 - 1) / 5) (q := 1051) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 17) (e := (1051 - 1) / 5) (q := 1051) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 17) (e := (1051 - 1) / 7) (q := 1051) (by decide +kernel)
private lemma case_1061 : ∃ p : ℕ, p.Prime ∧ p < 1061 ∧
    ((p : ℕ) : ZMod 1061) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1061 - 1 → ((p : ℕ) : ZMod 1061) ^ ((1061 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 1061) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1061 - 1 → ((Nat.factorial p : ℕ) : ZMod 1061) ^ ((1061 - 1) / d) ≠ 1) := by
  refine ⟨2, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 5, 53] : List ℕ).prod := by
      rw [show ([2, 2, 5, 53] : List ℕ).prod = 1061 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 5, 53] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 2) (e := (1061 - 1) / 2) (q := 1061) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (1061 - 1) / 2) (q := 1061) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (1061 - 1) / 5) (q := 1061) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (1061 - 1) / 53) (q := 1061) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 5, 53] : List ℕ).prod := by
      rw [show ([2, 2, 5, 53] : List ℕ).prod = 1061 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 5, 53] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (1061 - 1) / 2) (q := 1061) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (1061 - 1) / 2) (q := 1061) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (1061 - 1) / 5) (q := 1061) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (1061 - 1) / 53) (q := 1061) (by decide +kernel)
private lemma case_1063 : ∃ p : ℕ, p.Prime ∧ p < 1063 ∧
    ((p : ℕ) : ZMod 1063) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1063 - 1 → ((p : ℕ) : ZMod 1063) ^ ((1063 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 1063) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1063 - 1 → ((Nat.factorial p : ℕ) : ZMod 1063) ^ ((1063 - 1) / d) ≠ 1) := by
  refine ⟨3, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 3, 59] : List ℕ).prod := by
      rw [show ([2, 3, 3, 59] : List ℕ).prod = 1063 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 3, 59] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 3) (e := (1063 - 1) / 2) (q := 1063) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (1063 - 1) / 3) (q := 1063) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (1063 - 1) / 3) (q := 1063) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (1063 - 1) / 59) (q := 1063) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 3, 59] : List ℕ).prod := by
      rw [show ([2, 3, 3, 59] : List ℕ).prod = 1063 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 3, 59] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (1063 - 1) / 2) (q := 1063) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (1063 - 1) / 3) (q := 1063) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (1063 - 1) / 3) (q := 1063) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (1063 - 1) / 59) (q := 1063) (by decide +kernel)
private lemma case_1069 : ∃ p : ℕ, p.Prime ∧ p < 1069 ∧
    ((p : ℕ) : ZMod 1069) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1069 - 1 → ((p : ℕ) : ZMod 1069) ^ ((1069 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 1069) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1069 - 1 → ((Nat.factorial p : ℕ) : ZMod 1069) ^ ((1069 - 1) / d) ≠ 1) := by
  refine ⟨7, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 3, 89] : List ℕ).prod := by
      rw [show ([2, 2, 3, 89] : List ℕ).prod = 1069 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 3, 89] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 7) (e := (1069 - 1) / 2) (q := 1069) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 7) (e := (1069 - 1) / 2) (q := 1069) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 7) (e := (1069 - 1) / 3) (q := 1069) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 7) (e := (1069 - 1) / 89) (q := 1069) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 3, 89] : List ℕ).prod := by
      rw [show ([2, 2, 3, 89] : List ℕ).prod = 1069 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 3, 89] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 7) (e := (1069 - 1) / 2) (q := 1069) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 7) (e := (1069 - 1) / 2) (q := 1069) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 7) (e := (1069 - 1) / 3) (q := 1069) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 7) (e := (1069 - 1) / 89) (q := 1069) (by decide +kernel)
private lemma case_1087 : ∃ p : ℕ, p.Prime ∧ p < 1087 ∧
    ((p : ℕ) : ZMod 1087) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1087 - 1 → ((p : ℕ) : ZMod 1087) ^ ((1087 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 1087) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1087 - 1 → ((Nat.factorial p : ℕ) : ZMod 1087) ^ ((1087 - 1) / d) ≠ 1) := by
  refine ⟨281, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 181] : List ℕ).prod := by
      rw [show ([2, 3, 181] : List ℕ).prod = 1087 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 181] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 281) (e := (1087 - 1) / 2) (q := 1087) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 281) (e := (1087 - 1) / 3) (q := 1087) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 281) (e := (1087 - 1) / 181) (q := 1087) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 181] : List ℕ).prod := by
      rw [show ([2, 3, 181] : List ℕ).prod = 1087 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 181] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 281) (e := (1087 - 1) / 2) (q := 1087) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 281) (e := (1087 - 1) / 3) (q := 1087) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 281) (e := (1087 - 1) / 181) (q := 1087) (by decide +kernel)
private lemma case_1091 : ∃ p : ℕ, p.Prime ∧ p < 1091 ∧
    ((p : ℕ) : ZMod 1091) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1091 - 1 → ((p : ℕ) : ZMod 1091) ^ ((1091 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 1091) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1091 - 1 → ((Nat.factorial p : ℕ) : ZMod 1091) ^ ((1091 - 1) / d) ≠ 1) := by
  refine ⟨2, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 5, 109] : List ℕ).prod := by
      rw [show ([2, 5, 109] : List ℕ).prod = 1091 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 5, 109] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 2) (e := (1091 - 1) / 2) (q := 1091) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (1091 - 1) / 5) (q := 1091) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (1091 - 1) / 109) (q := 1091) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 5, 109] : List ℕ).prod := by
      rw [show ([2, 5, 109] : List ℕ).prod = 1091 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 5, 109] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (1091 - 1) / 2) (q := 1091) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (1091 - 1) / 5) (q := 1091) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (1091 - 1) / 109) (q := 1091) (by decide +kernel)
private lemma case_1093 : ∃ p : ℕ, p.Prime ∧ p < 1093 ∧
    ((p : ℕ) : ZMod 1093) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1093 - 1 → ((p : ℕ) : ZMod 1093) ^ ((1093 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 1093) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1093 - 1 → ((Nat.factorial p : ℕ) : ZMod 1093) ^ ((1093 - 1) / d) ≠ 1) := by
  refine ⟨19, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 3, 7, 13] : List ℕ).prod := by
      rw [show ([2, 2, 3, 7, 13] : List ℕ).prod = 1093 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 3, 7, 13] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 19) (e := (1093 - 1) / 2) (q := 1093) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 19) (e := (1093 - 1) / 2) (q := 1093) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 19) (e := (1093 - 1) / 3) (q := 1093) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 19) (e := (1093 - 1) / 7) (q := 1093) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 19) (e := (1093 - 1) / 13) (q := 1093) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 3, 7, 13] : List ℕ).prod := by
      rw [show ([2, 2, 3, 7, 13] : List ℕ).prod = 1093 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 3, 7, 13] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 19) (e := (1093 - 1) / 2) (q := 1093) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 19) (e := (1093 - 1) / 2) (q := 1093) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 19) (e := (1093 - 1) / 3) (q := 1093) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 19) (e := (1093 - 1) / 7) (q := 1093) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 19) (e := (1093 - 1) / 13) (q := 1093) (by decide +kernel)
private lemma case_1097 : ∃ p : ℕ, p.Prime ∧ p < 1097 ∧
    ((p : ℕ) : ZMod 1097) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1097 - 1 → ((p : ℕ) : ZMod 1097) ^ ((1097 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 1097) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1097 - 1 → ((Nat.factorial p : ℕ) : ZMod 1097) ^ ((1097 - 1) / d) ≠ 1) := by
  refine ⟨3, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 137] : List ℕ).prod := by
      rw [show ([2, 2, 2, 137] : List ℕ).prod = 1097 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 137] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 3) (e := (1097 - 1) / 2) (q := 1097) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (1097 - 1) / 2) (q := 1097) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (1097 - 1) / 2) (q := 1097) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (1097 - 1) / 137) (q := 1097) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 137] : List ℕ).prod := by
      rw [show ([2, 2, 2, 137] : List ℕ).prod = 1097 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 137] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (1097 - 1) / 2) (q := 1097) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (1097 - 1) / 2) (q := 1097) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (1097 - 1) / 2) (q := 1097) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (1097 - 1) / 137) (q := 1097) (by decide +kernel)
private lemma case_1103 : ∃ p : ℕ, p.Prime ∧ p < 1103 ∧
    ((p : ℕ) : ZMod 1103) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1103 - 1 → ((p : ℕ) : ZMod 1103) ^ ((1103 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 1103) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1103 - 1 → ((Nat.factorial p : ℕ) : ZMod 1103) ^ ((1103 - 1) / d) ≠ 1) := by
  refine ⟨5, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 19, 29] : List ℕ).prod := by
      rw [show ([2, 19, 29] : List ℕ).prod = 1103 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 19, 29] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 5) (e := (1103 - 1) / 2) (q := 1103) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 5) (e := (1103 - 1) / 19) (q := 1103) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 5) (e := (1103 - 1) / 29) (q := 1103) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 19, 29] : List ℕ).prod := by
      rw [show ([2, 19, 29] : List ℕ).prod = 1103 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 19, 29] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 5) (e := (1103 - 1) / 2) (q := 1103) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 5) (e := (1103 - 1) / 19) (q := 1103) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 5) (e := (1103 - 1) / 29) (q := 1103) (by decide +kernel)
private lemma case_1109 : ∃ p : ℕ, p.Prime ∧ p < 1109 ∧
    ((p : ℕ) : ZMod 1109) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1109 - 1 → ((p : ℕ) : ZMod 1109) ^ ((1109 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 1109) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1109 - 1 → ((Nat.factorial p : ℕ) : ZMod 1109) ^ ((1109 - 1) / d) ≠ 1) := by
  refine ⟨2, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 277] : List ℕ).prod := by
      rw [show ([2, 2, 277] : List ℕ).prod = 1109 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 277] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 2) (e := (1109 - 1) / 2) (q := 1109) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (1109 - 1) / 2) (q := 1109) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (1109 - 1) / 277) (q := 1109) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 277] : List ℕ).prod := by
      rw [show ([2, 2, 277] : List ℕ).prod = 1109 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 277] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (1109 - 1) / 2) (q := 1109) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (1109 - 1) / 2) (q := 1109) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (1109 - 1) / 277) (q := 1109) (by decide +kernel)
private lemma case_1117 : ∃ p : ℕ, p.Prime ∧ p < 1117 ∧
    ((p : ℕ) : ZMod 1117) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1117 - 1 → ((p : ℕ) : ZMod 1117) ^ ((1117 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 1117) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1117 - 1 → ((Nat.factorial p : ℕ) : ZMod 1117) ^ ((1117 - 1) / d) ≠ 1) := by
  refine ⟨2, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 3, 3, 31] : List ℕ).prod := by
      rw [show ([2, 2, 3, 3, 31] : List ℕ).prod = 1117 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 3, 3, 31] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 2) (e := (1117 - 1) / 2) (q := 1117) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (1117 - 1) / 2) (q := 1117) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (1117 - 1) / 3) (q := 1117) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (1117 - 1) / 3) (q := 1117) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (1117 - 1) / 31) (q := 1117) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 3, 3, 31] : List ℕ).prod := by
      rw [show ([2, 2, 3, 3, 31] : List ℕ).prod = 1117 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 3, 3, 31] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (1117 - 1) / 2) (q := 1117) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (1117 - 1) / 2) (q := 1117) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (1117 - 1) / 3) (q := 1117) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (1117 - 1) / 3) (q := 1117) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (1117 - 1) / 31) (q := 1117) (by decide +kernel)
private lemma case_1123 : ∃ p : ℕ, p.Prime ∧ p < 1123 ∧
    ((p : ℕ) : ZMod 1123) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1123 - 1 → ((p : ℕ) : ZMod 1123) ^ ((1123 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 1123) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1123 - 1 → ((Nat.factorial p : ℕ) : ZMod 1123) ^ ((1123 - 1) / d) ≠ 1) := by
  refine ⟨2, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 11, 17] : List ℕ).prod := by
      rw [show ([2, 3, 11, 17] : List ℕ).prod = 1123 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 11, 17] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 2) (e := (1123 - 1) / 2) (q := 1123) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (1123 - 1) / 3) (q := 1123) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (1123 - 1) / 11) (q := 1123) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (1123 - 1) / 17) (q := 1123) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 11, 17] : List ℕ).prod := by
      rw [show ([2, 3, 11, 17] : List ℕ).prod = 1123 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 11, 17] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (1123 - 1) / 2) (q := 1123) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (1123 - 1) / 3) (q := 1123) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (1123 - 1) / 11) (q := 1123) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (1123 - 1) / 17) (q := 1123) (by decide +kernel)
private lemma case_1129 : ∃ p : ℕ, p.Prime ∧ p < 1129 ∧
    ((p : ℕ) : ZMod 1129) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1129 - 1 → ((p : ℕ) : ZMod 1129) ^ ((1129 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 1129) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1129 - 1 → ((Nat.factorial p : ℕ) : ZMod 1129) ^ ((1129 - 1) / d) ≠ 1) := by
  refine ⟨11, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 3, 47] : List ℕ).prod := by
      rw [show ([2, 2, 2, 3, 47] : List ℕ).prod = 1129 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 3, 47] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 11) (e := (1129 - 1) / 2) (q := 1129) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 11) (e := (1129 - 1) / 2) (q := 1129) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 11) (e := (1129 - 1) / 2) (q := 1129) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 11) (e := (1129 - 1) / 3) (q := 1129) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 11) (e := (1129 - 1) / 47) (q := 1129) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 3, 47] : List ℕ).prod := by
      rw [show ([2, 2, 2, 3, 47] : List ℕ).prod = 1129 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 3, 47] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 11) (e := (1129 - 1) / 2) (q := 1129) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 11) (e := (1129 - 1) / 2) (q := 1129) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 11) (e := (1129 - 1) / 2) (q := 1129) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 11) (e := (1129 - 1) / 3) (q := 1129) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 11) (e := (1129 - 1) / 47) (q := 1129) (by decide +kernel)
private lemma case_1151 : ∃ p : ℕ, p.Prime ∧ p < 1151 ∧
    ((p : ℕ) : ZMod 1151) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1151 - 1 → ((p : ℕ) : ZMod 1151) ^ ((1151 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 1151) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1151 - 1 → ((Nat.factorial p : ℕ) : ZMod 1151) ^ ((1151 - 1) / d) ≠ 1) := by
  refine ⟨101, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 5, 5, 23] : List ℕ).prod := by
      rw [show ([2, 5, 5, 23] : List ℕ).prod = 1151 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 5, 5, 23] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 101) (e := (1151 - 1) / 2) (q := 1151) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 101) (e := (1151 - 1) / 5) (q := 1151) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 101) (e := (1151 - 1) / 5) (q := 1151) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 101) (e := (1151 - 1) / 23) (q := 1151) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 5, 5, 23] : List ℕ).prod := by
      rw [show ([2, 5, 5, 23] : List ℕ).prod = 1151 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 5, 5, 23] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 101) (e := (1151 - 1) / 2) (q := 1151) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 101) (e := (1151 - 1) / 5) (q := 1151) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 101) (e := (1151 - 1) / 5) (q := 1151) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 101) (e := (1151 - 1) / 23) (q := 1151) (by decide +kernel)
private lemma case_1153 : ∃ p : ℕ, p.Prime ∧ p < 1153 ∧
    ((p : ℕ) : ZMod 1153) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1153 - 1 → ((p : ℕ) : ZMod 1153) ^ ((1153 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 1153) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1153 - 1 → ((Nat.factorial p : ℕ) : ZMod 1153) ^ ((1153 - 1) / d) ≠ 1) := by
  refine ⟨5, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 2, 2, 2, 2, 3, 3] : List ℕ).prod := by
      rw [show ([2, 2, 2, 2, 2, 2, 2, 3, 3] : List ℕ).prod = 1153 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 2, 2, 2, 2, 3, 3] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 5) (e := (1153 - 1) / 2) (q := 1153) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 5) (e := (1153 - 1) / 2) (q := 1153) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 5) (e := (1153 - 1) / 2) (q := 1153) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 5) (e := (1153 - 1) / 2) (q := 1153) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 5) (e := (1153 - 1) / 2) (q := 1153) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 5) (e := (1153 - 1) / 2) (q := 1153) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 5) (e := (1153 - 1) / 2) (q := 1153) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 5) (e := (1153 - 1) / 3) (q := 1153) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 5) (e := (1153 - 1) / 3) (q := 1153) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 2, 2, 2, 2, 3, 3] : List ℕ).prod := by
      rw [show ([2, 2, 2, 2, 2, 2, 2, 3, 3] : List ℕ).prod = 1153 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 2, 2, 2, 2, 3, 3] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 5) (e := (1153 - 1) / 2) (q := 1153) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 5) (e := (1153 - 1) / 2) (q := 1153) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 5) (e := (1153 - 1) / 2) (q := 1153) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 5) (e := (1153 - 1) / 2) (q := 1153) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 5) (e := (1153 - 1) / 2) (q := 1153) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 5) (e := (1153 - 1) / 2) (q := 1153) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 5) (e := (1153 - 1) / 2) (q := 1153) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 5) (e := (1153 - 1) / 3) (q := 1153) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 5) (e := (1153 - 1) / 3) (q := 1153) (by decide +kernel)
private lemma case_1163 : ∃ p : ℕ, p.Prime ∧ p < 1163 ∧
    ((p : ℕ) : ZMod 1163) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1163 - 1 → ((p : ℕ) : ZMod 1163) ^ ((1163 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 1163) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1163 - 1 → ((Nat.factorial p : ℕ) : ZMod 1163) ^ ((1163 - 1) / d) ≠ 1) := by
  refine ⟨29, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 7, 83] : List ℕ).prod := by
      rw [show ([2, 7, 83] : List ℕ).prod = 1163 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 7, 83] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 29) (e := (1163 - 1) / 2) (q := 1163) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 29) (e := (1163 - 1) / 7) (q := 1163) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 29) (e := (1163 - 1) / 83) (q := 1163) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 7, 83] : List ℕ).prod := by
      rw [show ([2, 7, 83] : List ℕ).prod = 1163 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 7, 83] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 29) (e := (1163 - 1) / 2) (q := 1163) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 29) (e := (1163 - 1) / 7) (q := 1163) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 29) (e := (1163 - 1) / 83) (q := 1163) (by decide +kernel)
private lemma case_1171 : ∃ p : ℕ, p.Prime ∧ p < 1171 ∧
    ((p : ℕ) : ZMod 1171) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1171 - 1 → ((p : ℕ) : ZMod 1171) ^ ((1171 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 1171) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1171 - 1 → ((Nat.factorial p : ℕ) : ZMod 1171) ^ ((1171 - 1) / d) ≠ 1) := by
  refine ⟨2, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 3, 5, 13] : List ℕ).prod := by
      rw [show ([2, 3, 3, 5, 13] : List ℕ).prod = 1171 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 3, 5, 13] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 2) (e := (1171 - 1) / 2) (q := 1171) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (1171 - 1) / 3) (q := 1171) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (1171 - 1) / 3) (q := 1171) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (1171 - 1) / 5) (q := 1171) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 2) (e := (1171 - 1) / 13) (q := 1171) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 3, 3, 5, 13] : List ℕ).prod := by
      rw [show ([2, 3, 3, 5, 13] : List ℕ).prod = 1171 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 3, 3, 5, 13] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (1171 - 1) / 2) (q := 1171) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (1171 - 1) / 3) (q := 1171) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (1171 - 1) / 3) (q := 1171) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (1171 - 1) / 5) (q := 1171) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 2) (e := (1171 - 1) / 13) (q := 1171) (by decide +kernel)
private lemma case_1181 : ∃ p : ℕ, p.Prime ∧ p < 1181 ∧
    ((p : ℕ) : ZMod 1181) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1181 - 1 → ((p : ℕ) : ZMod 1181) ^ ((1181 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 1181) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1181 - 1 → ((Nat.factorial p : ℕ) : ZMod 1181) ^ ((1181 - 1) / d) ≠ 1) := by
  refine ⟨7, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 5, 59] : List ℕ).prod := by
      rw [show ([2, 2, 5, 59] : List ℕ).prod = 1181 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 5, 59] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 7) (e := (1181 - 1) / 2) (q := 1181) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 7) (e := (1181 - 1) / 2) (q := 1181) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 7) (e := (1181 - 1) / 5) (q := 1181) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 7) (e := (1181 - 1) / 59) (q := 1181) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 5, 59] : List ℕ).prod := by
      rw [show ([2, 2, 5, 59] : List ℕ).prod = 1181 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 5, 59] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 7) (e := (1181 - 1) / 2) (q := 1181) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 7) (e := (1181 - 1) / 2) (q := 1181) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 7) (e := (1181 - 1) / 5) (q := 1181) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 7) (e := (1181 - 1) / 59) (q := 1181) (by decide +kernel)
private lemma case_1193 : ∃ p : ℕ, p.Prime ∧ p < 1193 ∧
    ((p : ℕ) : ZMod 1193) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1193 - 1 → ((p : ℕ) : ZMod 1193) ^ ((1193 - 1) / d) ≠ 1) ∧
    ((Nat.factorial p : ℕ) : ZMod 1193) ≠ 0 ∧
    (∀ d : ℕ, d.Prime → d ∣ 1193 - 1 → ((Nat.factorial p : ℕ) : ZMod 1193) ^ ((1193 - 1) / d) ≠ 1) := by
  refine ⟨3, by norm_num, by norm_num, natCast_ne_zero (by norm_num) (by norm_num) (by norm_num),
    ?_, factorial_ne_zero (by norm_num) (by norm_num), ?_⟩
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 149] : List ℕ).prod := by
      rw [show ([2, 2, 2, 149] : List ℕ).prod = 1193 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 149] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := 3) (e := (1193 - 1) / 2) (q := 1193) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (1193 - 1) / 2) (q := 1193) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (1193 - 1) / 2) (q := 1193) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := 3) (e := (1193 - 1) / 149) (q := 1193) (by decide +kernel)
  · intro d hdp hdd
    have hd2 : d ∣ ([2, 2, 2, 149] : List ℕ).prod := by
      rw [show ([2, 2, 2, 149] : List ℕ).prod = 1193 - 1 by decide]
      exact hdd
    have hmem := prime_mem_of_dvd_prod ([2, 2, 2, 149] : List ℕ) (by decide +kernel) d hdp hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (1193 - 1) / 2) (q := 1193) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (1193 - 1) / 2) (q := 1193) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (1193 - 1) / 2) (q := 1193) (by decide +kernel)
    · exact pow_ne_one_of_modeq (a := Nat.factorial 3) (e := (1193 - 1) / 149) (q := 1193) (by decide +kernel)

theorem OMA.solution : OMA.R_oeis_a236306_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro q hlo hhi hqp h7 hferm hsafe
  interval_cases q
  · exact case_601
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_607
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_613
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_617
  · exact absurd hqp (by norm_num)
  · exact case_619
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_631
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_641
  · exact absurd hqp (by norm_num)
  · exact case_643
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_647
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_653
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_659
  · exact absurd hqp (by norm_num)
  · exact case_661
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_673
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_677
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_683
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_691
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_701
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_709
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd (by norm_num : ((719 - 1) / 2).Prime) hsafe
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_727
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_733
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_739
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_743
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_751
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_757
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_761
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_769
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_773
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_787
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_797
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_809
  · exact absurd hqp (by norm_num)
  · exact case_811
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_821
  · exact absurd hqp (by norm_num)
  · exact case_823
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_827
  · exact absurd hqp (by norm_num)
  · exact case_829
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd (by norm_num : ((839 - 1) / 2).Prime) hsafe
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_853
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_857
  · exact absurd hqp (by norm_num)
  · exact case_859
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd (by norm_num : ((863 - 1) / 2).Prime) hsafe
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_877
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_881
  · exact absurd hqp (by norm_num)
  · exact case_883
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd (by norm_num : ((887 - 1) / 2).Prime) hsafe
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_907
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_911
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_919
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_929
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_937
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_941
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_947
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_953
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_967
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_971
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_977
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd (by norm_num : ((983 - 1) / 2).Prime) hsafe
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_991
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_997
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_1009
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_1013
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd (by norm_num : ((1019 - 1) / 2).Prime) hsafe
  · exact absurd hqp (by norm_num)
  · exact case_1021
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_1031
  · exact absurd hqp (by norm_num)
  · exact case_1033
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_1039
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_1049
  · exact absurd hqp (by norm_num)
  · exact case_1051
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_1061
  · exact absurd hqp (by norm_num)
  · exact case_1063
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_1069
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_1087
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_1091
  · exact absurd hqp (by norm_num)
  · exact case_1093
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_1097
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_1103
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_1109
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_1117
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_1123
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_1129
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_1151
  · exact absurd hqp (by norm_num)
  · exact case_1153
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_1163
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_1171
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_1181
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd (by norm_num : ((1187 - 1) / 2).Prime) hsafe
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact case_1193
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
