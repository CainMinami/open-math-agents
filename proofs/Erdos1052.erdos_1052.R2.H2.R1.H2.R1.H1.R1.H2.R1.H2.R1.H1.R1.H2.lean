import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-!
# Step ...R1.H2: uniform Mersenne-leaf bound for the core `3^6`

`L = 0` works: for `e = 6` there is no admissible `S` at all.  Indeed `1 + 3^6 = 730 = 2 * 5 * 73`,
so the core hypothesis puts `5` and `73` into `S`.  Then `74 = 1 + 73 = 2 * 37` divides the left
side of the product equation, hence `37` divides its right side `2^(a+1) * 3^6 * prod S`; as `37`
is neither `2` nor `3`, `37` lies in `S`.  Similarly `38 = 1 + 37 = 2 * 19` forces `19` in `S`.
Now `5` divides both `730 = 1 + 3^6` and `20 = 1 + 19`, so `25` divides the left side, while the
right side contains the prime `5` exactly once (`S` is a Finset of primes), a contradiction.
-/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  refine ⟨0, ?_⟩
  intro a S ha hodd hcyc hcop hcard hsub hpS hfil hseed hcore heq
  exfalso
  have h5prime : Nat.Prime 5 := by norm_num
  have h37prime : Nat.Prime 37 := by norm_num
  have h20prime : Nat.Prime 19 := by norm_num
  have h5P : _root_.Prime (5 : ℕ) := Nat.prime_iff.1 h5prime
  have h37P : _root_.Prime (37 : ℕ) := Nat.prime_iff.1 h37prime
  have h19P : _root_.Prime (19 : ℕ) := Nat.prime_iff.1 h20prime
  -- 5 and 73 lie in S because they divide 1 + 3^6 = 730
  have h5S : 5 ∈ S := hcore 5 h5prime (by norm_num) (by norm_num) (by norm_num)
  have h73S : 73 ∈ S := hcore 73 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- 37 lies in S: 74 = 1 + 73 divides the left side
  have hdvd74 : (74 : ℕ) ∣ (1 + 2 ^ a) * (1 + 3 ^ 6) * (∏ p ∈ S, (1 + p)) := by
    have h := Finset.dvd_prod_of_mem (fun p => 1 + p) h73S
    exact dvd_mul_of_dvd_right (by simpa using h) _
  have h37R : (37 : ℕ) ∣ 2 ^ (a + 1) * 3 ^ 6 * (∏ p ∈ S, p) := by
    rw [← heq]
    exact dvd_trans (by norm_num : (37 : ℕ) ∣ 74) hdvd74
  have h37prod : (37 : ℕ) ∣ ∏ p ∈ S, p := by
    rcases h37prime.dvd_mul.mp h37R with h | h
    · rcases h37prime.dvd_mul.mp h with h' | h'
      · exact absurd (h37prime.dvd_of_dvd_pow h') (by norm_num)
      · exact absurd h' (by norm_num)
    · exact h
  have h37S : 37 ∈ S := by
    obtain ⟨q, hqS, hq⟩ := (Prime.dvd_finsetProd_iff h37P (fun x => x)).1 h37prod
    have hqeq : q = 37 :=
      ((Nat.prime_dvd_prime_iff_eq h37prime (hpS q hqS).1).1 hq).symm
    rwa [hqeq] at hqS
  -- 19 lies in S: 38 = 1 + 37 divides the left side
  have hdvd38 : (38 : ℕ) ∣ (1 + 2 ^ a) * (1 + 3 ^ 6) * (∏ p ∈ S, (1 + p)) := by
    have h := Finset.dvd_prod_of_mem (fun p => 1 + p) h37S
    exact dvd_mul_of_dvd_right (by simpa using h) _
  have h19R : (19 : ℕ) ∣ 2 ^ (a + 1) * 3 ^ 6 * (∏ p ∈ S, p) := by
    rw [← heq]
    exact dvd_trans (by norm_num : (19 : ℕ) ∣ 38) hdvd38
  have h19prod : (19 : ℕ) ∣ ∏ p ∈ S, p := by
    rcases h20prime.dvd_mul.mp h19R with h | h
    · rcases h20prime.dvd_mul.mp h with h' | h'
      · exact absurd (h20prime.dvd_of_dvd_pow h') (by norm_num)
      · exact absurd h' (by norm_num)
    · exact h
  have h19S : 19 ∈ S := by
    obtain ⟨q, hqS, hq⟩ := (Prime.dvd_finsetProd_iff h19P (fun x => x)).1 h19prod
    have hqeq : q = 19 :=
      ((Nat.prime_dvd_prime_iff_eq h20prime (hpS q hqS).1).1 hq).symm
    rwa [hqeq] at hqS
  -- 25 divides the left side: 730 = 1 + 3^6 and 20 = 1 + 19
  have h730 : (730 : ℕ) ∣ (1 + 2 ^ a) * (1 + 3 ^ 6) := by
    have h : (1 + 3 ^ 6 : ℕ) = 730 := by norm_num
    rw [h]
    exact dvd_mul_of_dvd_right dvd_rfl (1 + 2 ^ a)
  have h20 : (20 : ℕ) ∣ ∏ p ∈ S, (1 + p) := by
    have h := Finset.dvd_prod_of_mem (fun p => 1 + p) h19S
    exact (by simpa using h : (20 : ℕ) ∣ ∏ p ∈ S, (1 + p))
  have h25L : (25 : ℕ) ∣ (1 + 2 ^ a) * (1 + 3 ^ 6) * (∏ p ∈ S, (1 + p)) :=
    dvd_trans (by norm_num : (25 : ℕ) ∣ 730 * 20) (mul_dvd_mul h730 h20)
  -- the right side contains the prime 5 only once
  have h5prod : (5 : ℕ) ∣ ∏ p ∈ S, p := by
    have h5 : (5 : ℕ) ∣ 2 ^ (a + 1) * 3 ^ 6 * (∏ p ∈ S, p) := by
      rw [← heq]
      exact dvd_trans (by norm_num : (5 : ℕ) ∣ 25) h25L
    rcases h5prime.dvd_mul.mp h5 with h | h
    · rcases h5prime.dvd_mul.mp h with h' | h'
      · exact absurd (h5prime.dvd_of_dvd_pow h') (by norm_num)
      · exact absurd h' (by norm_num)
    · exact h
  have h25R : (25 : ℕ) ∣ 2 ^ (a + 1) * 3 ^ 6 * (∏ p ∈ S, p) := by
    rw [← heq]
    exact h25L
  -- split off the single factor 5 from prod S
  have hsplit : (∏ p ∈ S, p) = 5 * ∏ p ∈ S.erase 5, p :=
    (Finset.mul_prod_erase S (fun x => x) h5S).symm
  have h5rest : (5 : ℕ) ∣ 2 ^ (a + 1) * 3 ^ 6 * ∏ p ∈ S.erase 5, p := by
    rw [hsplit] at h25R
    have e : (5 : ℕ) * (2 ^ (a + 1) * 3 ^ 6 * ∏ p ∈ S.erase 5, p) =
        2 ^ (a + 1) * 3 ^ 6 * (5 * ∏ p ∈ S.erase 5, p) := by ring
    have h' : (5 : ℕ) * 5 ∣ 5 * (2 ^ (a + 1) * 3 ^ 6 * ∏ p ∈ S.erase 5, p) := by
      rw [e]
      exact h25R
    exact (mul_dvd_mul_iff_left (by norm_num : (5 : ℕ) ≠ 0)).1 h'
  have h5erased : (5 : ℕ) ∣ ∏ p ∈ S.erase 5, p := by
    rcases h5prime.dvd_mul.mp h5rest with h | h
    · rcases h5prime.dvd_mul.mp h with h' | h'
      · exact absurd (h5prime.dvd_of_dvd_pow h') (by norm_num)
      · exact absurd h' (by norm_num)
    · exact h
  obtain ⟨q, hqmem, hq⟩ := (Prime.dvd_finsetProd_iff h5P (fun x => x)).1 h5erased
  have hqS : q ∈ S := Finset.mem_of_mem_erase hqmem
  have hqne : q ≠ 5 := (Finset.mem_erase.1 hqmem).1
  have hqeq : q = 5 := ((Nat.prime_dvd_prime_iff_eq h5prime (hpS q hqS).1).1 hq).symm
  exact hqne hqeq
