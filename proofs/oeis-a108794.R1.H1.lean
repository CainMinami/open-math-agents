import OMAReductions.R_oeis_a108794_R1

open OMA.S_oeis_a108794

private lemma not_semiprime_of_prime {q : ℕ} (hq : q.Prime) : ¬ q.IsSemiprime := by
  rintro ⟨_, hcf⟩
  rw [ArithmeticFunction.cardFactors_apply_prime hq] at hcf
  omega

private lemma semiprime_of_prime_mul {a b : ℕ} (ha : a.Prime) (hb : b.Prime) :
    (a * b).IsSemiprime := by
  refine ⟨Nat.mul_ne_zero ha.ne_zero hb.ne_zero, ?_⟩
  rw [ArithmeticFunction.cardFactors_mul ha.ne_zero hb.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime ha,
    ArithmeticFunction.cardFactors_apply_prime hb]

theorem OMA.solution : OMA.R_oeis_a108794_R1.H1 := by
  refine ⟨fun p ⟨hp, hsp⟩ ⟨hp2, _⟩ => ?_, ⟨?_, ?_⟩, fun hunb => ?_⟩
  · have hge2 : 2 ≤ p := hp.two_le
    have hne2 : p ≠ 2 := by rintro rfl; norm_num at hp2
    have hne3 : p ≠ 3 := by
      rintro rfl
      have hlen : (Nat.digits 10 3).length = 1 := by decide
      rw [hlen] at hsp
      exact not_semiprime_of_prime (by norm_num : (10 ^ 1 - 3 : ℕ).Prime) hsp
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hne2
    have hmod3_0 : p % 3 ≠ 0 := by
      intro h0
      have hd3 : 3 ∣ p := ⟨p / 3, by omega⟩
      have heq := (hp.dvd_iff_eq (by norm_num : 3 ≠ 1)).mp hd3
      exact hne3 heq
    have hmod3_1 : p % 3 ≠ 1 := by
      intro h1
      have hd3 : 3 ∣ p + 2 := ⟨(p + 2) / 3, by omega⟩
      have heq := (hp2.dvd_iff_eq (by norm_num : 3 ≠ 1)).mp hd3
      omega
    have hm6 : p % 6 = 5 := by omega
    have hne5 : p ≠ 5 := by
      rintro rfl
      have hlen : (Nat.digits 10 5).length = 1 := by decide
      rw [hlen] at hsp
      exact not_semiprime_of_prime (by norm_num : (10 ^ 1 - 5 : ℕ).Prime) hsp
    exact ⟨by omega, hm6⟩
  · refine ⟨by norm_num, ?_⟩
    have hlen : (Nat.digits 10 149).length = 3 := by decide
    rw [hlen, show (10 ^ 3 - 149 : ℕ) = 23 * 37 by norm_num]
    exact semiprime_of_prime_mul (by norm_num) (by norm_num)
  · refine ⟨by norm_num, ?_⟩
    have hlen : (Nat.digits 10 151).length = 3 := by decide
    rw [hlen, show (10 ^ 3 - 151 : ℕ) = 3 * 283 by norm_num]
    exact semiprime_of_prime_mul (by norm_num) (by norm_num)
  · refine Set.infinite_of_forall_exists_gt (fun N => ?_)
    obtain ⟨p, hgt, _, h1, h2⟩ := hunb (max N 149) (le_max_right N 149)
    exact ⟨p, ⟨h1, h2⟩, by omega⟩
