import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H2_R2_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
Erdos1052, step Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H2.R2.H2.R2.H2.R1.H1.R1.H1.R1.H2
(the band 75 < q ≤ 150).

A prime q with 75 < q ≤ 150 and q % 12 = 5 is one of 89, 101, 113, 137, 149.
No a, S can satisfy the balance equation, so V = 0 is a bound.

Every prime r ≠ 2 dividing q + 1 divides q^e + 1 because e is odd.  Such an r
divides the left side, hence the right side 2^(a+1)*q^e*∏_{p∈S} p; it is odd and
r ≠ q, so r divides ∏_{p∈S} p and, being prime, equals some p ∈ S.  For
q = 89, 101, 137, 149 take r = 5, 17, 23, 5: each r % 3 = 2, contradicting
p % 3 ≠ 2 for p ∈ S.  For q = 113, r = 19 gives 19 ∈ S; then 5 divides 1 + 19
and hence the left side, so as above 5 ∈ S, again contradicting p % 3 ≠ 2.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H2_R2_H2_R1_H1_R1_H1_R1.H2 := by
  intro q e hlo hhi hq hmod he heodd
  refine ⟨0, ?_⟩
  intro a S ha hcard heven hqdiv hsub h3mem hS hmod3 heq hfac
  exfalso
  interval_cases q
  · exact absurd hmod (by norm_num)
  · exact absurd hq (by intro h; have := h.eq_one_or_self_of_dvd 7 (by norm_num); omega)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · have hrp : Nat.Prime (5:ℕ) := by decide +kernel
    have hdiv : (5:ℕ) ∣ 1 + 89^e := by
      have h := Odd.nat_add_dvd_pow_add_pow (x := 89) (y := 1) (n := e) heodd
      rw [one_pow] at h
      have hd : (5:ℕ) ∣ 89 + 1 := by norm_num
      have h' : (5:ℕ) ∣ 89^e + 1 := dvd_trans hd h
      rw [Nat.add_comm]
      exact h'
    have hdvdL : (5:ℕ) ∣ (1 + 2^a) * (1 + 89^e) * (∏ p ∈ S, (1+p)) := by
      have h1 : (5:ℕ) ∣ (1 + 2^a) * (1 + 89^e) := dvd_mul_of_dvd_right hdiv (1 + 2^a)
      exact dvd_mul_of_dvd_left h1 _
    have hdvdR : (5:ℕ) ∣ (2^(a+1) * 89^e) * (∏ p ∈ S, p) := by
      rwa [heq] at hdvdL
    have hnot2 : ¬ (5:ℕ) ∣ 2^(a+1) := by
      intro h
      have := hrp.dvd_of_dvd_pow h
      norm_num at this
    have hnotq : ¬ (5:ℕ) ∣ 89^e := by
      intro h
      have := hrp.dvd_of_dvd_pow h
      norm_num at this
    have hP : (5:ℕ) ∣ ∏ p ∈ S, p := by
      rcases (Prime.dvd_mul (Nat.prime_iff.mp hrp)).mp hdvdR with h2q | hP
      · rcases (Prime.dvd_mul (Nat.prime_iff.mp hrp)).mp h2q with h2 | hq2
        · exact absurd h2 hnot2
        · exact absurd hq2 hnotq
      · exact hP
    obtain ⟨p, hpS, hrp_dvd⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hrp) (fun p => p)).mp hP
    have hpp : p.Prime := (hS p hpS).1
    have hp_eq : p = 5 := by
      have h := (Nat.prime_dvd_prime_iff_eq hrp hpp).mp hrp_dvd
      omega
    have hrS : (5:ℕ) ∈ S := by rwa [hp_eq] at hpS
    exact (hmod3 5 hrS) (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · have hrp : Nat.Prime (17:ℕ) := by decide +kernel
    have hdiv : (17:ℕ) ∣ 1 + 101^e := by
      have h := Odd.nat_add_dvd_pow_add_pow (x := 101) (y := 1) (n := e) heodd
      rw [one_pow] at h
      have hd : (17:ℕ) ∣ 101 + 1 := by norm_num
      have h' : (17:ℕ) ∣ 101^e + 1 := dvd_trans hd h
      rw [Nat.add_comm]
      exact h'
    have hdvdL : (17:ℕ) ∣ (1 + 2^a) * (1 + 101^e) * (∏ p ∈ S, (1+p)) := by
      have h1 : (17:ℕ) ∣ (1 + 2^a) * (1 + 101^e) := dvd_mul_of_dvd_right hdiv (1 + 2^a)
      exact dvd_mul_of_dvd_left h1 _
    have hdvdR : (17:ℕ) ∣ (2^(a+1) * 101^e) * (∏ p ∈ S, p) := by
      rwa [heq] at hdvdL
    have hnot2 : ¬ (17:ℕ) ∣ 2^(a+1) := by
      intro h
      have := hrp.dvd_of_dvd_pow h
      norm_num at this
    have hnotq : ¬ (17:ℕ) ∣ 101^e := by
      intro h
      have := hrp.dvd_of_dvd_pow h
      norm_num at this
    have hP : (17:ℕ) ∣ ∏ p ∈ S, p := by
      rcases (Prime.dvd_mul (Nat.prime_iff.mp hrp)).mp hdvdR with h2q | hP
      · rcases (Prime.dvd_mul (Nat.prime_iff.mp hrp)).mp h2q with h2 | hq2
        · exact absurd h2 hnot2
        · exact absurd hq2 hnotq
      · exact hP
    obtain ⟨p, hpS, hrp_dvd⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hrp) (fun p => p)).mp hP
    have hpp : p.Prime := (hS p hpS).1
    have hp_eq : p = 17 := by
      have h := (Nat.prime_dvd_prime_iff_eq hrp hpp).mp hrp_dvd
      omega
    have hrS : (17:ℕ) ∈ S := by rwa [hp_eq] at hpS
    exact (hmod3 17 hrS) (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · have hrp : Nat.Prime (19:ℕ) := by decide +kernel
    have hdiv : (19:ℕ) ∣ 1 + 113^e := by
      have h := Odd.nat_add_dvd_pow_add_pow (x := 113) (y := 1) (n := e) heodd
      rw [one_pow] at h
      have hd : (19:ℕ) ∣ 113 + 1 := by norm_num
      have h' : (19:ℕ) ∣ 113^e + 1 := dvd_trans hd h
      rw [Nat.add_comm]
      exact h'
    have hdvdL : (19:ℕ) ∣ (1 + 2^a) * (1 + 113^e) * (∏ p ∈ S, (1+p)) := by
      have h1 : (19:ℕ) ∣ (1 + 2^a) * (1 + 113^e) := dvd_mul_of_dvd_right hdiv (1 + 2^a)
      exact dvd_mul_of_dvd_left h1 _
    have hdvdR : (19:ℕ) ∣ (2^(a+1) * 113^e) * (∏ p ∈ S, p) := by
      rwa [heq] at hdvdL
    have hnot2 : ¬ (19:ℕ) ∣ 2^(a+1) := by
      intro h
      have := hrp.dvd_of_dvd_pow h
      norm_num at this
    have hnotq : ¬ (19:ℕ) ∣ 113^e := by
      intro h
      have := hrp.dvd_of_dvd_pow h
      norm_num at this
    have hP : (19:ℕ) ∣ ∏ p ∈ S, p := by
      rcases (Prime.dvd_mul (Nat.prime_iff.mp hrp)).mp hdvdR with h2q | hP
      · rcases (Prime.dvd_mul (Nat.prime_iff.mp hrp)).mp h2q with h2 | hq2
        · exact absurd h2 hnot2
        · exact absurd hq2 hnotq
      · exact hP
    obtain ⟨p, hpS, hrp_dvd⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hrp) (fun p => p)).mp hP
    have hpp : p.Prime := (hS p hpS).1
    have hp_eq : p = 19 := by
      have h := (Nat.prime_dvd_prime_iff_eq hrp hpp).mp hrp_dvd
      omega
    have h19S : (19:ℕ) ∈ S := by rwa [hp_eq] at hpS
    have hfactor : (5:ℕ) ∣ ∏ p ∈ S, (1+p) := by
      have hsplit : ∏ p ∈ S, (1+p) = (1+19) * ∏ p ∈ S.erase 19, (1+p) :=
        (Finset.mul_prod_erase S (fun p => 1+p) h19S).symm
      rw [hsplit]
      exact dvd_mul_of_dvd_left (by norm_num : (5:ℕ) ∣ 1 + 19) _
    have hdvdL5 : (5:ℕ) ∣ (1 + 2^a) * (1 + 113^e) * (∏ p ∈ S, (1+p)) := by
      exact dvd_mul_of_dvd_right hfactor ((1 + 2^a) * (1 + 113^e))
    have hdvdR5 : (5:ℕ) ∣ (2^(a+1) * 113^e) * (∏ p ∈ S, p) := by
      rwa [heq] at hdvdL5
    have h5p : Nat.Prime (5:ℕ) := by decide +kernel
    have hnot2' : ¬ (5:ℕ) ∣ 2^(a+1) := by
      intro h
      have := h5p.dvd_of_dvd_pow h
      norm_num at this
    have hnotq' : ¬ (5:ℕ) ∣ 113^e := by
      intro h
      have := h5p.dvd_of_dvd_pow h
      norm_num at this
    have h5P : (5:ℕ) ∣ ∏ p ∈ S, p := by
      rcases (Prime.dvd_mul (Nat.prime_iff.mp h5p)).mp hdvdR5 with h2q | hP
      · rcases (Prime.dvd_mul (Nat.prime_iff.mp h5p)).mp h2q with h2 | hq2
        · exact absurd h2 hnot2'
        · exact absurd hq2 hnotq'
      · exact hP
    obtain ⟨y, hyS, h5y⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp h5p) (fun p => p)).mp h5P
    have hyp : y.Prime := (hS y hyS).1
    have hy5 : y = 5 := by
      have h := (Nat.prime_dvd_prime_iff_eq h5p hyp).mp h5y
      omega
    have h5S : (5:ℕ) ∈ S := by rwa [hy5] at hyS
    exact (hmod3 5 h5S) (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hq (by intro h; have := h.eq_one_or_self_of_dvd 25 (by norm_num); omega)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · have hrp : Nat.Prime (23:ℕ) := by decide +kernel
    have hdiv : (23:ℕ) ∣ 1 + 137^e := by
      have h := Odd.nat_add_dvd_pow_add_pow (x := 137) (y := 1) (n := e) heodd
      rw [one_pow] at h
      have hd : (23:ℕ) ∣ 137 + 1 := by norm_num
      have h' : (23:ℕ) ∣ 137^e + 1 := dvd_trans hd h
      rw [Nat.add_comm]
      exact h'
    have hdvdL : (23:ℕ) ∣ (1 + 2^a) * (1 + 137^e) * (∏ p ∈ S, (1+p)) := by
      have h1 : (23:ℕ) ∣ (1 + 2^a) * (1 + 137^e) := dvd_mul_of_dvd_right hdiv (1 + 2^a)
      exact dvd_mul_of_dvd_left h1 _
    have hdvdR : (23:ℕ) ∣ (2^(a+1) * 137^e) * (∏ p ∈ S, p) := by
      rwa [heq] at hdvdL
    have hnot2 : ¬ (23:ℕ) ∣ 2^(a+1) := by
      intro h
      have := hrp.dvd_of_dvd_pow h
      norm_num at this
    have hnotq : ¬ (23:ℕ) ∣ 137^e := by
      intro h
      have := hrp.dvd_of_dvd_pow h
      norm_num at this
    have hP : (23:ℕ) ∣ ∏ p ∈ S, p := by
      rcases (Prime.dvd_mul (Nat.prime_iff.mp hrp)).mp hdvdR with h2q | hP
      · rcases (Prime.dvd_mul (Nat.prime_iff.mp hrp)).mp h2q with h2 | hq2
        · exact absurd h2 hnot2
        · exact absurd hq2 hnotq
      · exact hP
    obtain ⟨p, hpS, hrp_dvd⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hrp) (fun p => p)).mp hP
    have hpp : p.Prime := (hS p hpS).1
    have hp_eq : p = 23 := by
      have h := (Nat.prime_dvd_prime_iff_eq hrp hpp).mp hrp_dvd
      omega
    have hrS : (23:ℕ) ∈ S := by rwa [hp_eq] at hpS
    exact (hmod3 23 hrS) (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · exact absurd hmod (by norm_num)
  · have hrp : Nat.Prime (5:ℕ) := by decide +kernel
    have hdiv : (5:ℕ) ∣ 1 + 149^e := by
      have h := Odd.nat_add_dvd_pow_add_pow (x := 149) (y := 1) (n := e) heodd
      rw [one_pow] at h
      have hd : (5:ℕ) ∣ 149 + 1 := by norm_num
      have h' : (5:ℕ) ∣ 149^e + 1 := dvd_trans hd h
      rw [Nat.add_comm]
      exact h'
    have hdvdL : (5:ℕ) ∣ (1 + 2^a) * (1 + 149^e) * (∏ p ∈ S, (1+p)) := by
      have h1 : (5:ℕ) ∣ (1 + 2^a) * (1 + 149^e) := dvd_mul_of_dvd_right hdiv (1 + 2^a)
      exact dvd_mul_of_dvd_left h1 _
    have hdvdR : (5:ℕ) ∣ (2^(a+1) * 149^e) * (∏ p ∈ S, p) := by
      rwa [heq] at hdvdL
    have hnot2 : ¬ (5:ℕ) ∣ 2^(a+1) := by
      intro h
      have := hrp.dvd_of_dvd_pow h
      norm_num at this
    have hnotq : ¬ (5:ℕ) ∣ 149^e := by
      intro h
      have := hrp.dvd_of_dvd_pow h
      norm_num at this
    have hP : (5:ℕ) ∣ ∏ p ∈ S, p := by
      rcases (Prime.dvd_mul (Nat.prime_iff.mp hrp)).mp hdvdR with h2q | hP
      · rcases (Prime.dvd_mul (Nat.prime_iff.mp hrp)).mp h2q with h2 | hq2
        · exact absurd h2 hnot2
        · exact absurd hq2 hnotq
      · exact hP
    obtain ⟨p, hpS, hrp_dvd⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hrp) (fun p => p)).mp hP
    have hpp : p.Prime := (hS p hpS).1
    have hp_eq : p = 5 := by
      have h := (Nat.prime_dvd_prime_iff_eq hrp hpp).mp hrp_dvd
      omega
    have hrS : (5:ℕ) ∈ S := by rwa [hp_eq] at hpS
    exact (hmod3 5 hrS) (by norm_num)
  · exact absurd hmod (by norm_num)
