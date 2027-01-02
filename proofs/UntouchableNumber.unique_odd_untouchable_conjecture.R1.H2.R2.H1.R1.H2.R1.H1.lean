import OMAReductions.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R2_H1_R1_H2_R1

/-
Finite Goldbach witnesses for 429 < m and m <= 858 with m % 4 = 1.
Each such m equals 1 + p + q for primes p < q. The aliquot hypothesis is unused.
-/

private def witnessP : Nat -> Nat
  | 0 => 11
  | 1 => 3
  | 2 => 7
  | 3 => 5
  | 4 => 5
  | 5 => 3
  | 6 => 7
  | 7 => 3
  | 8 => 3
  | 9 => 5
  | 10 => 5
  | 11 => 13
  | 12 => 13
  | 13 => 5
  | 14 => 31
  | 15 => 5
  | 16 => 5
  | 17 => 13
  | 18 => 5
  | 19 => 5
  | 20 => 3
  | 21 => 7
  | 22 => 11
  | 23 => 3
  | 24 => 5
  | 25 => 11
  | 26 => 13
  | 27 => 17
  | 28 => 3
  | 29 => 7
  | 30 => 5
  | 31 => 47
  | 32 => 3
  | 33 => 7
  | 34 => 5
  | 35 => 3
  | 36 => 5
  | 37 => 3
  | 38 => 7
  | 39 => 11
  | 40 => 5
  | 41 => 3
  | 42 => 7
  | 43 => 3
  | 44 => 7
  | 45 => 5
  | 46 => 3
  | 47 => 3
  | 48 => 5
  | 49 => 11
  | 50 => 13
  | 51 => 5
  | 52 => 23
  | 53 => 3
  | 54 => 5
  | 55 => 5
  | 56 => 3
  | 57 => 7
  | 58 => 3
  | 59 => 7
  | 60 => 11
  | 61 => 3
  | 62 => 3
  | 63 => 7
  | 64 => 5
  | 65 => 19
  | 66 => 5
  | 67 => 17
  | 68 => 3
  | 69 => 7
  | 70 => 3
  | 71 => 7
  | 72 => 11
  | 73 => 5
  | 74 => 19
  | 75 => 5
  | 76 => 3
  | 77 => 7
  | 78 => 5
  | 79 => 5
  | 80 => 13
  | 81 => 5
  | 82 => 3
  | 83 => 3
  | 84 => 7
  | 85 => 3
  | 86 => 3
  | 87 => 7
  | 88 => 11
  | 89 => 19
  | 90 => 5
  | 91 => 23
  | 92 => 3
  | 93 => 7
  | 94 => 11
  | 95 => 3
  | 96 => 5
  | 97 => 11
  | 98 => 3
  | 99 => 5
  | 100 => 3
  | 101 => 7
  | 102 => 11
  | 103 => 5
  | 104 => 19
  | 105 => 13
  | 106 => 3
  | _ => 3

private def checkPrime (n : Nat) : Bool :=
  decide (2 <= n /\ n < 900) &&
    (List.range 30).all (fun d => decide (d < 2 \/ n < d * d \/ n % d ≠ 0))

private lemma prime_of_check (n : Nat) (hc : checkPrime n = true) : Nat.Prime n := by
  simp only [checkPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hc
  rcases hc with ⟨⟨h2, hn⟩, hd⟩
  rw [Nat.prime_def_lt']
  refine ⟨h2, fun m hm2 hmlt hdiv => ?_⟩
  have hmul : m * (n / m) = n := Nat.mul_div_cancel' hdiv
  by_cases h1 : m <= n / m
  · have hsq : m * m <= n := by nlinarith
    have hltD : m < 30 := by nlinarith
    have h := hd m hltD
    have hmod : n % m = 0 := Nat.mod_eq_zero_of_dvd hdiv
    omega
  · have hdiv' : n / m ∣ n := Nat.div_dvd_of_dvd hdiv
    have hge2 : 2 <= n / m := by nlinarith
    have hsq : (n / m) * (n / m) <= n := by nlinarith
    have hltD : n / m < 30 := by nlinarith
    have h := hd (n / m) hltD
    have hmod : n % (n / m) = 0 := Nat.mod_eq_zero_of_dvd hdiv'
    omega

private def checkAt (i : Nat) : Bool :=
  let m := 433 + 4 * i
  let p := witnessP i
  let q := m - 1 - p
  checkPrime p && checkPrime q && decide (p < q /\ m = 1 + p + q)

private lemma all_check : (List.range 107).all checkAt = true := by decide

theorem OMA.solution :
    OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro m hlo hhi hmod _
  have hi : (m - 433) / 4 < 107 := by omega
  have hm : m = 433 + 4 * ((m - 433) / 4) := by omega
  have h := List.all_eq_true.mp all_check ((m - 433) / 4) (List.mem_range.mpr hi)
  simp only [checkAt, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hp, hq⟩, hlt, heq⟩
  rw [← hm] at hq hlt heq
  exact ⟨witnessP ((m - 433) / 4), m - 1 - witnessP ((m - 433) / 4),
    prime_of_check _ hp, prime_of_check _ hq, hlt, heq⟩
