import OMAReductions.R_oeis_a387043_R1_H2_R1_H2_R1_H2_R1

namespace A387043H1

private def noDivFrom (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => d * d > n
  | fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else noDivFrom n (d + 2) fuel

private theorem noDivFrom_sound (n d fuel : ℕ) (hd : 3 ≤ d) (hodd : d % 2 = 1)
    (h : noDivFrom n d fuel = true) :
    ∀ k, d ≤ k → k * k ≤ n → k % 2 = 1 → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero =>
    simp only [noDivFrom, decide_eq_true_eq] at h
    intro k hdk hk2 _
    nlinarith
  | succ f ih =>
    unfold noDivFrom at h
    split at h
    · rename_i hgt
      intro k hdk hk2 _
      nlinarith
    · split at h
      · simp at h
      · rename_i hle hndiv
        simp only [beq_iff_eq] at hndiv
        intro k hdk hk2 hkodd hdvd
        rcases eq_or_lt_of_le hdk with rfl | hlt
        · exact hndiv (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (d + 2) (by omega) (by omega) h k (by omega) hk2 hkodd hdvd

private theorem noDivFrom_false (n d fuel : ℕ) (hd : 3 ≤ d) (hbound : n < (d + 2 * fuel) * (d + 2 * fuel))
    (h : noDivFrom n d fuel = false) : ¬ n.Prime := by
  induction fuel generalizing d with
  | zero =>
    simp only [noDivFrom, decide_eq_false_iff_not, not_lt] at h
    nlinarith
  | succ f ih =>
    unfold noDivFrom at h
    split at h
    · simp at h
    · split at h
      · rename_i hle hdvd0
        simp only [not_lt] at hle
        simp only [beq_iff_eq] at hdvd0
        intro hp
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hdvd0
        rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
        · omega
        · nlinarith
      · exact ih (d + 2) (by omega) (by nlinarith) h

private def isPrimeFast (n : ℕ) : Bool :=
  if n == 2 then true
  else if n < 2 || n % 2 == 0 then false
  else noDivFrom n 3 32

private theorem isPrimeFast_sound (n : ℕ) (h : isPrimeFast n = true) : n.Prime := by
  unfold isPrimeFast at h
  split at h
  · rename_i h2; simp at h2; subst h2; exact Nat.prime_two
  · split at h
    · simp at h
    · rename_i hne2 hlt
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or, not_lt] at hne2 hlt
      rw [Nat.prime_def_lt']
      refine ⟨hlt.1, ?_⟩
      intro m hm2 hmlt hdvd
      by_cases hmeven : m % 2 = 0
      · have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero hmeven
        exact hlt.2 (Nat.mod_eq_zero_of_dvd (dvd_trans h2m hdvd))
      · have hmodd : m % 2 = 1 := by omega
        by_cases hmsq : m * m ≤ n
        · exact noDivFrom_sound n 3 32 (by omega) (by omega) h m (by omega) hmsq hmodd hdvd
        · obtain ⟨q, hq⟩ := hdvd
          have hqge2 : 2 ≤ q := by nlinarith
          have hqsq : q * q ≤ n := by nlinarith
          have hqdvd : q ∣ n := ⟨m, by linarith⟩
          by_cases hqeven : q % 2 = 0
          · exact hlt.2 (Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero hqeven) hqdvd))
          · exact noDivFrom_sound n 3 32 (by omega) (by omega) h q (by omega) hqsq (by omega) hqdvd

private theorem isPrimeFast_false (n : ℕ) (hn : n < 4000) (h : isPrimeFast n = false) : ¬ n.Prime := by
  unfold isPrimeFast at h
  split at h
  · simp at h
  · split at h
    · rename_i hne2 hbad
      simp only [beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hne2 hbad
      rcases hbad with hlt2 | heven
      · intro hp; have := hp.two_le; omega
      · intro hp
        rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero heven) with h1 | h2
        · omega
        · exact hne2 h2.symm
    · exact noDivFrom_false n 3 32 (by omega) (by omega) h

private def primeList : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359]

private def checkPrimeList (fuel cur : ℕ) (ps : List ℕ) : Bool :=
  match fuel, ps with
  | _, [] => true
  | 0, _ :: _ => false
  | fuel + 1, p :: rest =>
    if cur == p then isPrimeFast p && checkPrimeList fuel (cur + 1) rest
    else if cur < p then !isPrimeFast cur && checkPrimeList fuel (cur + 1) (p :: rest)
    else false

private theorem checkPrimeList_count (fuel cur cnt : ℕ) (ps : List ℕ)
    (hcur : cur + fuel < 4000)
    (hcnt : Nat.count Nat.Prime cur = cnt)
    (h : checkPrimeList fuel cur ps = true) :
    ∀ i, i < ps.length →
      (ps.getD i 0).Prime ∧ Nat.count Nat.Prime (ps.getD i 0) = cnt + i := by
  induction fuel generalizing cur cnt ps with
  | zero =>
    cases ps with
    | nil => intro i hi; simp at hi
    | cons p rest => simp [checkPrimeList] at h
  | succ f ih =>
    cases ps with
    | nil => intro i hi; simp at hi
    | cons p rest =>
      unfold checkPrimeList at h
      split at h
      · rename_i heq
        simp only [beq_iff_eq] at heq
        subst heq
        simp only [Bool.and_eq_true] at h
        have hp : cur.Prime := isPrimeFast_sound cur h.1
        have hcnt1 : Nat.count Nat.Prime (cur + 1) = cnt + 1 := by
          rw [Nat.count_succ, if_pos hp, hcnt]
        intro i hi
        cases i with
        | zero => exact ⟨hp, by simpa using hcnt⟩
        | succ j =>
          have := ih (cur + 1) (cnt + 1) rest (by omega) hcnt1 h.2 j (by simpa using hi)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
      · split at h
        · rename_i hne hlt
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
          have hnp : ¬ cur.Prime := isPrimeFast_false cur (by omega) h.1
          have hcnt1 : Nat.count Nat.Prime (cur + 1) = cnt := by
            rw [Nat.count_succ, if_neg hnp, hcnt, Nat.add_zero]
          exact ih (cur + 1) cnt (p :: rest) (by omega) hcnt1 h.2
        · simp at h

private theorem primeList_ok : checkPrimeList 370 0 primeList = true := by decide +kernel

private theorem prime_eq_getD (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 72) :
    OMA.S_oeis_a387043.prime k = primeList.getD (k - 1) 0 := by
  have h := checkPrimeList_count 370 0 0 primeList (by omega) (by simp) primeList_ok (k - 1) (by
    change k - 1 < 72; omega)
  have hcnt : Nat.count Nat.Prime (primeList.getD (k - 1) 0) = k - 1 := by simpa using h.2
  unfold OMA.S_oeis_a387043.prime
  conv_lhs => rw [← hcnt]
  exact Nat.nth_count h.1

private def checkRow (n k : ℕ) : Bool :=
  let p1 := primeList.getD (k - 1) 0
  let p2 := primeList.getD k 0
  let p3 := primeList.getD (k + 1) 0
  let s3 := p1 + p2 + p3
  decide (2 ≤ k ∧ k ≤ 70 ∧ s3 % 2 = 1 ∧ s3 ≤ 2 * n + 1) &&
    isPrimeFast ((2 * n + 1 - s3) / 2)

private def checkList (n : ℕ) : List ℕ → Bool
  | [] => true
  | k :: rest => checkRow n k && checkList (n + 1) rest

private theorem checkList_sound (n : ℕ) (l : List ℕ) (h : checkList n l = true) :
    ∀ i, i < l.length → checkRow (n + i) (l.getD i 0) = true := by
  induction l generalizing n with
  | nil => intro i hi; simp at hi
  | cons k rest ih =>
    simp only [checkList, Bool.and_eq_true] at h
    intro i hi
    cases i with
    | zero => simpa using h.1
    | succ j =>
      have := ih (n + 1) h.2 j (by simpa using hi)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

private def ks0 : List ℕ := [
  8, 10, 2, 16, 7, 11, 3, 5, 20, 16, 4, 6, 13, 10, 21, 5, 7, 42, 2, 6, 15, 23, 3, 10, 7, 12, 4, 16, 9, 11, 8, 5, 2, 16, 17, 6, 3, 16, 2, 16,
  4, 11, 2, 10, 2, 5, 3, 12, 2, 6, 2, 5, 3, 42, 3, 5, 4, 5, 4, 6, 2, 5, 20, 5, 3, 6, 7, 6, 4, 28, 7, 12, 2, 5, 15, 23, 3, 6, 2, 10,
  4, 16, 3, 10, 2, 5, 4, 23, 3, 6, 13, 5, 4, 40, 7, 6, 13, 5, 20, 23, 7, 6, 2, 12, 2, 28, 3, 11, 3, 23, 4, 16, 4, 10, 14, 5, 15, 5, 9, 6,
  2, 6, 2, 16, 3
]
private theorem ks0_len : ks0.length = 125 := by decide +kernel
private theorem ok0 : checkList 1836 ks0 = true := by decide +kernel
private def ks1 : List ℕ := [
  10, 3, 16, 4, 16, 4, 11, 8, 5, 17, 5, 9, 6, 9, 6, 18, 50, 7, 10, 2, 10, 17, 43, 3, 11, 2, 11, 4, 33, 3, 12, 9, 5, 2, 23, 13, 6, 3, 5, 2,
  23, 4, 6, 2, 11, 2, 5, 3, 12, 2, 6, 4, 5, 3, 35, 7, 5, 2, 5, 9, 6, 3, 5, 2, 28, 4, 6, 3, 25, 15, 5, 4, 11, 2, 6, 2, 5, 3, 12, 3,
  6, 4, 28, 4, 10, 2, 5, 18, 5, 3, 6, 8, 6, 4, 40, 7, 11, 7, 5, 2, 55, 8, 6, 3, 10, 15, 23, 4, 42, 2, 11, 15, 5, 3, 10, 2, 6, 4, 16, 3,
  11, 7, 5, 4, 16
]
private theorem ks1_len : ks1.length = 125 := by decide +kernel
private theorem ok1 : checkList 1961 ks1 = true := by decide +kernel
private def ks2 : List ℕ := [
  17, 6, 2, 5, 2, 33, 3, 6, 2, 28, 2, 16, 3, 12, 3, 5, 4, 5, 4, 6, 2, 5, 15, 5, 3, 6, 7, 6, 4, 16, 7, 10, 2, 5, 2, 23, 3, 6, 3, 16,
  4, 23, 4, 10, 9, 5, 15, 5, 8, 6, 2, 6, 2, 16, 3, 11, 3, 11, 2, 23, 4, 10, 2, 5, 2, 5, 3, 6, 3, 6, 4, 5, 4, 10, 2, 5, 15, 5, 3, 6,
  7, 6, 2, 16, 7, 12, 3, 5, 17, 16, 4, 6, 8, 10, 17, 5, 7, 11, 9, 6, 2, 23, 8, 10, 3, 10, 15, 28, 4, 11, 8, 11, 18, 5, 14, 10, 9, 6, 17, 33,
  13, 11, 7, 10, 2
]
private theorem ks2_len : ks2.length = 125 := by decide +kernel
private theorem ok2 : checkList 2086 ks2 = true := by decide +kernel
private def ks3 : List ℕ := [
  33, 14, 12, 2, 11, 15, 16, 3, 25, 2, 12, 4, 5, 3, 35, 13, 5, 2, 16, 17, 6, 3, 5, 17, 51, 4, 6, 8, 12, 15, 5, 7, 29, 2, 6, 2, 16, 3, 25, 2,
  10, 4, 28, 3, 10, 8, 5, 2, 5, 18, 6, 3, 5, 20, 16, 4, 6, 7, 10, 21, 5, 7, 12, 2, 6, 2, 23, 3, 25, 2, 12, 4, 40, 3, 10, 8, 5, 2, 5, 20,
  6, 3, 5, 2, 23, 4, 6, 3, 10, 2, 5, 4, 12, 2, 6, 17, 5, 3, 35, 7, 6, 4, 5, 9, 10, 2, 5, 2, 40, 3, 6, 3, 11, 4, 16, 4, 11, 8, 5, 15,
  5, 8, 6, 9, 6
]
private theorem ks3_len : ks3.length = 125 := by decide +kernel
private theorem ok3 : checkList 2211 ks3 = true := by decide +kernel
private def ks4 : List ℕ := [
  17, 16, 7, 35, 2, 10, 18, 28, 3, 10, 2, 11, 2, 33, 3, 11, 3, 5, 2, 16, 4, 6, 2, 5, 15, 5, 3, 6, 2, 6, 4, 5, 3, 12, 7, 5, 4, 16, 8, 6,
  7, 5, 2, 16, 7, 6, 3, 16, 2, 23, 4, 10, 2, 10, 2, 5, 3, 11, 3, 6, 2, 5, 4, 10, 2, 5, 17, 5, 3, 6, 2, 6, 4, 5, 3, 11, 7, 5, 4, 23,
  8, 6, 2, 5, 15, 23, 3, 6, 2, 10, 4, 16, 3, 10, 2, 5, 4, 16, 3, 6, 13, 5, 4, 50, 7, 6, 13, 5, 2, 23, 7, 6, 2, 12, 15, 28, 3, 11, 2, 29,
  4, 5, 3, 10, 14
]
private theorem ks4_len : ks4.length = 125 := by decide +kernel
private theorem ok4 : checkList 2336 ks4 = true := by decide +kernel
private def ks5 : List ℕ := [
  5, 4, 16, 9, 6, 2, 5, 15, 16, 3, 6, 8, 23, 2, 16, 7, 11, 3, 5, 2, 23, 4, 6, 2, 10, 17, 5, 3, 10, 15, 6, 4, 5, 8, 10, 7, 5, 18, 33, 9,
  6, 7, 16, 17, 23, 7, 10, 8, 16, 2, 23, 8, 11, 3, 10, 15, 23, 4, 12, 15, 10, 18, 5, 13, 10, 15, 6, 2, 43, 14, 11, 3, 12, 17, 28, 4, 12, 2, 25, 17,
  5, 3, 25, 9, 6, 2, 28, 14, 25, 2, 5, 15, 16, 3, 6, 2, 11, 2, 5, 3, 25, 3, 5, 2, 49, 4, 6, 3, 5, 17, 5, 4, 6, 8, 6, 18, 5, 7, 10, 7,
  6, 15, 33, 8, 11
]
private theorem ks5_len : ks5.length = 125 := by decide +kernel
private theorem ok5 : checkList 2461 ks5 = true := by decide +kernel
private def ks6 : List ℕ := [
  2, 10, 20, 16, 3, 10, 8, 11, 4, 33, 13, 10, 2, 5, 2, 23, 3, 6, 3, 10, 4, 16, 4, 12, 14, 5, 34, 5, 8, 6, 2, 6, 15, 50, 3, 29, 7, 25, 2, 16,
  8, 10, 2, 5, 15, 28, 3, 6, 9, 16, 4, 5, 7, 10, 2, 5, 17, 16, 3, 6, 7, 11, 4, 33, 7, 12, 8, 5, 2, 23, 8, 6, 3, 33, 20, 43, 4, 11, 2, 10,
  2, 5, 3, 10, 2, 6, 4, 23, 3, 11, 7, 5, 2, 5, 14, 6, 3, 5, 2, 23, 4, 6, 3, 25, 2, 5, 4, 12, 2, 6, 2, 5, 3, 25, 2, 6, 4, 5, 3, 10,
  2, 5, 4, 5, 3
]
private theorem ks6_len : ks6.length = 125 := by decide +kernel
private theorem ok6 : checkList 2586 ks6 = true := by decide +kernel
private def ks7 : List ℕ := [
  6, 7, 5, 2, 28, 7, 6, 2, 5, 2, 28, 3, 6, 3, 10, 2, 5, 4, 25, 3, 5, 18, 5, 4, 6, 2, 6, 2, 5, 3, 10, 3, 6, 4, 16, 4, 10, 2, 5, 15,
  5, 3, 6, 8, 6, 2, 16, 7, 10, 2, 5, 15, 16, 3, 6, 8, 10, 4, 5, 7, 12, 9, 5, 2, 16, 8, 6, 3, 10, 17, 23, 4, 11, 2, 11, 15, 5, 3, 10, 9,
  6, 4, 16, 9, 11, 2, 5, 2, 16, 3, 6, 3, 11, 2, 16, 4, 11, 2, 5, 2, 5, 3, 6, 3, 6, 4, 5, 4, 35, 7, 5, 17, 5, 8, 6, 2, 6, 15, 33, 3,
  11, 7, 23, 4, 16
]
private theorem ks7_len : ks7.length = 125 := by decide +kernel
private theorem ok7 : checkList 2711 ks7 = true := by decide +kernel
private def ks8 : List ℕ := [
  8, 10, 8, 5, 2, 23, 9, 6, 2, 10, 15, 23, 3, 10, 2, 10, 4, 5, 3, 11, 13, 5, 2, 33, 9, 6, 3, 5, 2, 23, 4, 6, 2, 25, 15, 5, 3, 11, 9, 6,
  4, 5, 8, 12, 7, 5, 15, 16, 9, 6, 2, 11, 18, 16, 3, 10, 8, 12, 2, 28, 8, 11, 3, 5, 18, 23, 4, 6, 2, 10, 19, 5, 3, 10, 2, 6, 4, 28, 3, 11,
  2, 5, 4, 16, 3, 6, 8, 5, 2, 23, 7, 6, 3, 5, 15, 23, 4, 6, 2, 10, 15, 5, 3, 12, 15, 6, 4, 16, 8, 10, 2, 5, 19, 40, 3, 6, 8, 23, 4, 28,
  7, 10, 9, 5, 2
]
private theorem ks8_len : ks8.length = 125 := by decide +kernel
private theorem ok8 : checkList 2836 ks8 = true := by decide +kernel
private def ks9 : List ℕ := [
  28, 8, 6, 2, 10, 15, 23, 3, 12, 2, 11, 4, 5, 3, 10, 2, 5, 2, 33, 3, 6, 3, 5, 4, 23, 4, 6, 8, 5, 17, 5, 7, 6, 9, 6, 15, 28, 7, 12, 7,
  10, 17, 16, 8, 10, 2, 11, 2, 33, 3, 10, 3, 12, 4, 28, 4, 10, 2, 5, 17, 5, 3, 6, 14, 6, 2, 46, 7, 12, 2, 5, 15, 40, 3, 6, 8, 23, 4, 5, 7,
  47, 9, 5, 2, 33, 8, 6, 2, 10, 15, 23, 3, 11, 8, 11, 2, 5, 8, 10, 3, 5, 17, 33, 4, 6, 7, 10, 2, 5, 7, 10, 3, 6, 2, 49, 4, 11, 3, 12, 15,
  5, 4, 12, 8, 6
]
private theorem ks9_len : ks9.length = 125 := by decide +kernel
private theorem ok9 : checkList 2961 ks9 = true := by decide +kernel
private def ks10 : List ℕ := [
  2, 5, 13, 10, 2, 6, 17, 43, 3, 11, 2, 10, 4, 5, 3, 12, 8, 5, 4, 16, 13, 6, 7, 5, 18, 49, 7, 6, 8, 10, 2, 28, 7, 25, 3, 11, 18, 16, 4, 35,
  2, 10, 2, 5, 3, 10, 3, 6, 4, 16, 4, 10, 7, 5, 15, 5, 17, 6, 2, 6, 15, 16, 3, 12, 7, 25, 4, 16, 8, 35, 8, 5, 15, 46, 9, 6, 9, 11, 45, 16,
  7, 10, 15, 10, 2, 23, 8, 11, 2, 11, 2, 43, 3, 12, 3, 12, 4, 5, 4, 10, 13, 5, 2, 5, 14, 6, 3, 6, 2, 16, 4, 12, 2, 25, 15, 5, 3, 44, 8, 6,
  4, 5, 9, 42, 2
]
private theorem ks10_len : ks10.length = 125 := by decide +kernel
private theorem ok10 : checkList 3086 ks10 = true := by decide +kernel
private def ks11 : List ℕ := [
  5, 17, 23, 3, 6, 2, 10, 4, 40, 3, 11, 8, 5, 2, 28, 8, 6, 2, 5, 17, 28, 3, 6, 13, 10, 2, 5, 7, 10, 3, 5, 15, 23, 4, 6, 7, 12, 15, 5, 7,
  10, 8, 6, 21, 16, 8, 10, 2, 25, 2, 33, 3, 11, 2, 10, 2, 16, 3, 10, 3, 5, 4, 5, 4, 6, 26, 5, 2, 5, 7, 6, 3, 6, 17, 28, 4, 25, 7, 12, 18,
  5, 8, 29, 8, 6, 15, 23, 9, 10, 7, 10, 17, 16, 21, 10, 2, 10, 2, 43, 3, 11, 3, 11, 2, 16, 4, 12, 3, 5, 2, 5, 4, 6, 3, 6, 2, 5, 4, 47, 2,
  6, 15, 5, 3, 44
]
private theorem ks11_len : ks11.length = 125 := by decide +kernel
private theorem ok11 : checkList 3211 ks11 = true := by decide +kernel
private def ks12 : List ℕ := [
  2, 6, 2, 5, 3, 25, 3, 5, 4, 16, 4, 6, 7, 5, 2, 5, 7, 6, 2, 6, 18, 16, 3, 12, 7, 10, 4, 5, 8, 29, 2, 5, 2, 43, 3, 6, 3, 11, 4, 33,
  4, 10, 2, 5, 2, 5, 3, 6, 3, 6, 4, 16, 4, 12, 7, 5, 15, 5, 8, 6, 2, 6, 2, 16, 3, 11, 3, 12, 4, 16, 4, 10, 8, 5, 15, 5, 9, 6, 2, 6,
  17, 16, 3, 10, 2, 10, 4, 28, 3, 11, 8, 5, 4, 16, 9, 6, 9, 5, 19, 23, 7, 6, 13, 10, 2, 23, 7, 11, 3, 11, 18, 16, 4, 12, 15, 12, 15, 5, 9, 10,
  2, 6, 18, 16, 3
]
private theorem ks12_len : ks12.length = 125 := by decide +kernel
private theorem ok12 : checkList 3336 ks12 = true := by decide +kernel
private def ks13 : List ℕ := [
  10, 7, 23, 2, 23, 17, 11, 2, 5, 2, 28, 3, 6, 2, 16, 2, 5, 3, 25, 3, 5, 4, 5, 4, 6, 7, 5, 18, 5, 7, 6, 7, 6, 19, 23, 7, 10, 2, 16, 17,
  70, 3, 11, 8, 10, 2, 23, 9, 10, 3, 5, 15, 33, 4, 6, 22, 10, 2, 5, 7, 11, 3, 6, 2, 23, 4, 12, 3, 12, 21, 5, 4, 29, 2, 6, 2, 5, 3, 10, 2,
  6, 4, 16, 3, 11, 2, 5, 2, 5, 3, 6, 3, 5, 2, 16, 4, 6, 3, 5, 17, 5, 4, 6, 2, 6, 2, 5, 3, 46, 3, 6, 4, 33, 4, 10, 7, 5, 2, 5, 9,
  6, 3, 6, 17, 16
]
private theorem ks13_len : ks13.length = 125 := by decide +kernel
private theorem ok13 : checkList 3461 ks13 = true := by decide +kernel
private def ks14 : List ℕ := [
  4, 10, 2, 10, 2, 5, 3, 11, 3, 6, 4, 16, 4, 12, 2, 5, 20, 5, 3, 6, 8, 6, 4, 40, 7, 11, 7, 5, 2, 16, 8, 6, 3, 10, 2, 28, 4, 29, 2, 11,
  15, 5, 3, 10, 2, 6, 4, 5, 3, 11, 7, 5, 2, 40, 17, 6, 3, 5, 2, 16, 4, 6, 3, 25, 2, 5, 4, 12, 3, 6, 18, 5, 4, 46, 7, 6, 15, 5, 9, 10,
  2, 6, 20, 16, 3
]
private theorem ks14_len : ks14.length = 85 := by decide +kernel
private theorem ok14 : checkList 3586 ks14 = true := by decide +kernel

private theorem of_row (n k : ℕ) (hchk : checkRow n k = true) :
    ∃ p k' : ℕ, p.Prime ∧ 1 ≤ k' ∧
      2 * n + 1 = 2 * p + OMA.S_oeis_a387043.prime k' +
        OMA.S_oeis_a387043.prime (k' + 1) + OMA.S_oeis_a387043.prime (k' + 2) := by
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hk1, hk2, hodd, hle⟩, hpr⟩ := hchk
  have hp : ((2 * n + 1 - (primeList.getD (k - 1) 0 + primeList.getD k 0 + primeList.getD (k + 1) 0)) / 2).Prime :=
    isPrimeFast_sound _ hpr
  have hp1 : OMA.S_oeis_a387043.prime k = primeList.getD (k - 1) 0 := prime_eq_getD k (by omega) (by omega)
  have hp2 : OMA.S_oeis_a387043.prime (k + 1) = primeList.getD k 0 := by
    simpa using prime_eq_getD (k + 1) (by omega) (by omega)
  have hp3 : OMA.S_oeis_a387043.prime (k + 2) = primeList.getD (k + 1) 0 := by
    simpa using prime_eq_getD (k + 2) (by omega) (by omega)
  refine ⟨(2 * n + 1 - (primeList.getD (k - 1) 0 + primeList.getD k 0 + primeList.getD (k + 1) 0)) / 2, k, hp, by omega, ?_⟩
  rw [hp1, hp2, hp3]
  omega

theorem proved :
    ∀ n : ℕ, 1835 < n → n ≤ 3670 → ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧
      2 * n + 1 = 2 * p + OMA.S_oeis_a387043.prime k +
        OMA.S_oeis_a387043.prime (k + 1) + OMA.S_oeis_a387043.prime (k + 2) := by
  intro n hlo hhi
  exact
  if h0 : n < 1961 then
    have hchk := checkList_sound 1836 ks0 ok0 (n - 1836) (by rw [ks0_len]; omega)
    have hn : 1836 + (n - 1836) = n := by omega
    of_row n _ (hn ▸ hchk)
  else
  if h1 : n < 2086 then
    have hchk := checkList_sound 1961 ks1 ok1 (n - 1961) (by rw [ks1_len]; omega)
    have hn : 1961 + (n - 1961) = n := by omega
    of_row n _ (hn ▸ hchk)
  else
  if h2 : n < 2211 then
    have hchk := checkList_sound 2086 ks2 ok2 (n - 2086) (by rw [ks2_len]; omega)
    have hn : 2086 + (n - 2086) = n := by omega
    of_row n _ (hn ▸ hchk)
  else
  if h3 : n < 2336 then
    have hchk := checkList_sound 2211 ks3 ok3 (n - 2211) (by rw [ks3_len]; omega)
    have hn : 2211 + (n - 2211) = n := by omega
    of_row n _ (hn ▸ hchk)
  else
  if h4 : n < 2461 then
    have hchk := checkList_sound 2336 ks4 ok4 (n - 2336) (by rw [ks4_len]; omega)
    have hn : 2336 + (n - 2336) = n := by omega
    of_row n _ (hn ▸ hchk)
  else
  if h5 : n < 2586 then
    have hchk := checkList_sound 2461 ks5 ok5 (n - 2461) (by rw [ks5_len]; omega)
    have hn : 2461 + (n - 2461) = n := by omega
    of_row n _ (hn ▸ hchk)
  else
  if h6 : n < 2711 then
    have hchk := checkList_sound 2586 ks6 ok6 (n - 2586) (by rw [ks6_len]; omega)
    have hn : 2586 + (n - 2586) = n := by omega
    of_row n _ (hn ▸ hchk)
  else
  if h7 : n < 2836 then
    have hchk := checkList_sound 2711 ks7 ok7 (n - 2711) (by rw [ks7_len]; omega)
    have hn : 2711 + (n - 2711) = n := by omega
    of_row n _ (hn ▸ hchk)
  else
  if h8 : n < 2961 then
    have hchk := checkList_sound 2836 ks8 ok8 (n - 2836) (by rw [ks8_len]; omega)
    have hn : 2836 + (n - 2836) = n := by omega
    of_row n _ (hn ▸ hchk)
  else
  if h9 : n < 3086 then
    have hchk := checkList_sound 2961 ks9 ok9 (n - 2961) (by rw [ks9_len]; omega)
    have hn : 2961 + (n - 2961) = n := by omega
    of_row n _ (hn ▸ hchk)
  else
  if h10 : n < 3211 then
    have hchk := checkList_sound 3086 ks10 ok10 (n - 3086) (by rw [ks10_len]; omega)
    have hn : 3086 + (n - 3086) = n := by omega
    of_row n _ (hn ▸ hchk)
  else
  if h11 : n < 3336 then
    have hchk := checkList_sound 3211 ks11 ok11 (n - 3211) (by rw [ks11_len]; omega)
    have hn : 3211 + (n - 3211) = n := by omega
    of_row n _ (hn ▸ hchk)
  else
  if h12 : n < 3461 then
    have hchk := checkList_sound 3336 ks12 ok12 (n - 3336) (by rw [ks12_len]; omega)
    have hn : 3336 + (n - 3336) = n := by omega
    of_row n _ (hn ▸ hchk)
  else
  if h13 : n < 3586 then
    have hchk := checkList_sound 3461 ks13 ok13 (n - 3461) (by rw [ks13_len]; omega)
    have hn : 3461 + (n - 3461) = n := by omega
    of_row n _ (hn ▸ hchk)
  else
    have hchk := checkList_sound 3586 ks14 ok14 (n - 3586) (by rw [ks14_len]; omega)
    have hn : 3586 + (n - 3586) = n := by omega
    of_row n _ (hn ▸ hchk)

end A387043H1

theorem OMA.solution : OMA.R_oeis_a387043_R1_H2_R1_H2_R1_H2_R1.H1 :=
  A387043H1.proved
