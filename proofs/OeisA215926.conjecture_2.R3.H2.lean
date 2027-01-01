import OMAReductions.R_OeisA215926_conjecture_2_R3

open OeisA215926 ArithmeticFunction

private lemma nondeficient_of_two_mul_le_sigma {N : ℕ} (hN : 0 < N)
    (h : 2 * N ≤ ∑ d ∈ N.divisors, d) : N.Perfect ∨ N.Abundant := by
  have hsum : ∑ d ∈ N.properDivisors, d + N = ∑ d ∈ N.divisors, d :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self.symm
  rcases eq_or_lt_of_le (show N ≤ ∑ d ∈ N.properDivisors, d by omega) with heq | hlt
  · exact Or.inl ⟨heq.symm, hN⟩
  · exact Or.inr hlt

private lemma six_mul_nondeficient {t : ℕ} (ht : 0 < t) :
    (6 * t).Perfect ∨ (6 * t).Abundant := by
  apply nondeficient_of_two_mul_le_sigma (by omega)
  let S : Finset ℕ := {t, 2 * t, 3 * t, 6 * t}
  have hsub : S ⊆ (6 * t).divisors := by
    intro d hd
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    rcases hd with rfl | rfl | rfl | rfl
    · exact ⟨⟨6, by ring⟩, by omega⟩
    · exact ⟨⟨3, by ring⟩, by omega⟩
    · exact ⟨⟨2, by ring⟩, by omega⟩
    · exact ⟨⟨1, by ring⟩, by omega⟩
  have hle : ∑ d ∈ S, d ≤ ∑ d ∈ (6 * t).divisors, d :=
    Finset.sum_le_sum_of_subset hsub
  have hS : ∑ d ∈ S, d = 12 * t := by
    simp only [S]
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega), Finset.sum_singleton]
    ring
  omega

private lemma geom_sum_two' (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), 2 ^ i) + 1 = 2 ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have : 2 ^ (j + 1 + 1) = 2 ^ (j + 1) + 2 ^ (j + 1) := by ring
    omega

private lemma sum_divisors_two_pow' (k : ℕ) :
    ∑ d ∈ (2 ^ k).divisors, d = 2 ^ (k + 1) - 1 := by
  have hsig : sigma 1 (2 ^ k) = ∑ d ∈ (2 ^ k).divisors, d := by
    simp [sigma_apply]
  rw [← hsig, sigma_one_apply_prime_pow Nat.prime_two]
  have hgeom := geom_sum_two' k
  omega

private lemma two_pow_deficient' (k : ℕ) : (2 ^ k).Deficient := by
  have hsum : ∑ d ∈ (2 ^ k).properDivisors, d + 2 ^ k = ∑ d ∈ (2 ^ k).divisors, d :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self.symm
  rw [sum_divisors_two_pow'] at hsum
  have hpos2 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  unfold Nat.Deficient
  omega

private lemma one_add_self_le_sum_divisors {n : ℕ} (hn : 2 ≤ n) :
    n + 1 ≤ ∑ d ∈ n.divisors, d := by
  have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    rcases hd with rfl | rfl
    · exact ⟨one_dvd _, by omega⟩
    · exact ⟨dvd_refl _, by omega⟩
  have hle : ∑ d ∈ ({1, n} : Finset ℕ), d ≤ ∑ d ∈ n.divisors, d := Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair (by omega : (1 : ℕ) ≠ n)] at hle
  omega

theorem OMA.solution : OMA.R_OeisA215926_conjecture_2_R3.H2 := by
  intro m n hm hn2 hnm
  by_cases hm1 : m = 1
  · subst hm1
    have hn : n = 2 := by omega
    subst hn
    rw [a_2]
    decide
  · have hm2 : 2 ≤ m := by omega
    rcases Nat.even_or_odd n with ⟨t, rfl⟩ | hodd
    · have ht : 0 < t := by omega
      have hmem : 3 ∈ {k : ℕ | k.Deficient ∧ ((k * (t + t)).Perfect ∨ (k * (t + t)).Abundant)} := by
        refine ⟨by decide, ?_⟩
        rw [show 3 * (t + t) = 6 * t by ring]
        exact six_mul_nondeficient ht
      have hle : a (t + t) ≤ 3 := Nat.sInf_le hmem
      have h4 : 4 ≤ 2 ^ m := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm2
      omega
    · have hne : n ≠ 2 ^ m := by
        intro heq
        have heven : Even (2 ^ m) := by
          rw [show 2 ^ m = 2 * 2 ^ (m - 1) by
            conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']]
          exact even_two_mul _
        rw [← heq] at heven
        exact (Nat.not_even_iff_odd.mpr hodd) heven
      have hlt : n < 2 ^ m := lt_of_le_of_ne hnm hne
      have hcop : Nat.Coprime (2 ^ (m - 1)) n :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr (by
          intro h2
          have : Even n := even_iff_two_dvd.mpr h2
          exact (Nat.not_even_iff_odd.mpr hodd) this)).pow_left (m - 1)
      have hsig_mul : sigma 1 (2 ^ (m - 1) * n) = sigma 1 (2 ^ (m - 1)) * sigma 1 n :=
        isMultiplicative_sigma.map_mul_of_coprime hcop
      have hsig1 : sigma 1 (2 ^ (m - 1)) = 2 ^ m - 1 := by
        have h1 : sigma 1 (2 ^ (m - 1)) = ∑ d ∈ (2 ^ (m - 1)).divisors, d := by simp [sigma_apply]
        rw [h1, sum_divisors_two_pow', Nat.sub_add_cancel hm]
      have hsig2 : n + 1 ≤ sigma 1 n := by
        simpa [sigma_apply] using one_add_self_le_sum_divisors hn2
      have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      have hpow_split : 2 * 2 ^ (m - 1) = 2 ^ m := by
        conv_rhs => rw [← Nat.sub_add_cancel hm, pow_succ']
      have hineq : 2 * (2 ^ (m - 1) * n) ≤ ∑ d ∈ (2 ^ (m - 1) * n).divisors, d := by
        have h0 : ∑ d ∈ (2 ^ (m - 1) * n).divisors, d = sigma 1 (2 ^ (m - 1) * n) := by
          simp [sigma_apply]
        rw [h0, hsig_mul, hsig1]
        have hmul : (2 ^ m - 1) * (n + 1) ≤ (2 ^ m - 1) * sigma 1 n :=
          Nat.mul_le_mul_left _ hsig2
        have hge : 2 ^ m * n ≤ (2 ^ m - 1) * (n + 1) := by
          zify [h2m_pos]
          nlinarith
        calc 2 * (2 ^ (m - 1) * n) = (2 * 2 ^ (m - 1)) * n := by ring
          _ = 2 ^ m * n := by rw [hpow_split]
          _ ≤ (2 ^ m - 1) * (n + 1) := hge
          _ ≤ (2 ^ m - 1) * sigma 1 n := hmul
      have hmem : 2 ^ (m - 1) ∈ {k : ℕ | k.Deficient ∧ ((k * n).Perfect ∨ (k * n).Abundant)} :=
        ⟨two_pow_deficient' (m - 1), nondeficient_of_two_mul_le_sigma (by positivity) hineq⟩
      have hle : a n ≤ 2 ^ (m - 1) := Nat.sInf_le hmem
      have hlt2 : 2 ^ (m - 1) < 2 ^ m := by
        have : 0 < 2 ^ (m - 1) := Nat.pow_pos (by decide)
        omega
      omega
