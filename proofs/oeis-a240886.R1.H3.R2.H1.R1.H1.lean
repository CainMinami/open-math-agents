import OMAReductions.R_oeis_a240886_R1_H3_R2_H1_R1

/-!
Proof written by Claude Code (Claude Opus) agents.

The step only asks for the single value 442414. We compute the prime count
π(442414) = 37128 in the kernel. Below 662 we use trial division with the 121 primes
up to 661; from 662 on, n < 666 ^ 2 = 443556 is prime exactly when gcd(n, P) = 1, where P
is the product of those primes. The count runs in blocks of 65536 numbers so that
each kernel computation stays small. Then log 442414 < 13.01 follows from the bound
2.7182818283 < e, and 37128 * (13.01 - 1.1) ≤ 442414 closes the inequality.
-/

namespace A240886At442414

/-- The primes below 666. -/
def ps : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661]

/-- `tdL n l` is true when no `p` in `l` with `p * p ≤ n` divides `n`. -/
def tdL (n : ℕ) (l : List ℕ) : Bool :=
  List.rec true (fun p _ r => !(Nat.ble (p * p) n && Nat.beq (n % p) 0) && r) l

/-- Trial division by the primes below 666. -/
def td (n : ℕ) : Bool := Nat.ble 2 n && tdL n ps

theorem tdL_iff (n : ℕ) (l : List ℕ) :
    tdL n l = true ↔ ∀ p ∈ l, ¬(p * p ≤ n ∧ n % p = 0) := by
  induction l with
  | nil => simp [tdL]
  | cons p l ih =>
    show (!(Nat.ble (p * p) n && Nat.beq (n % p) 0) && tdL n l) = true ↔ _
    rw [Bool.and_eq_true, ih, List.forall_mem_cons]
    have e : (!(Nat.ble (p * p) n && Nat.beq (n % p) 0)) = true ↔ ¬(p * p ≤ n ∧ n % p = 0) := by
      rw [← Nat.ble_eq, ← Nat.beq_eq]
      cases Nat.ble (p * p) n <;> cases Nat.beq (n % p) 0 <;> decide
    rw [e]

theorem ps_ge_two : ∀ p ∈ ps, 2 ≤ p := by decide +kernel

theorem ps_complete : ∀ q < 666, td q = true → q ∈ ps := by decide +kernel

theorem td_of_prime {n : ℕ} (hn : n.Prime) : td n = true := by
  have h2 : 2 ≤ n := hn.two_le
  show (Nat.ble 2 n && tdL n ps) = true
  rw [Bool.and_eq_true, tdL_iff]
  refine ⟨by simpa [Nat.ble_eq] using h2, ?_⟩
  rintro p hp ⟨hpp, hmod⟩
  have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
  have hp2 := ps_ge_two p hp
  rcases hn.eq_one_or_self_of_dvd p hdvd with h | h
  · omega
  · subst h
    nlinarith

theorem prime_of_td {n : ℕ} (hlt : n < 443556) (h : td n = true) : n.Prime := by
  have h' : (Nat.ble 2 n && tdL n ps) = true := h
  rw [Bool.and_eq_true, tdL_iff] at h'
  obtain ⟨h2, hall⟩ := h'
  have h2 : 2 ≤ n := by simpa [Nat.ble_eq] using h2
  by_contra hnp
  have hq : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
  have hsq : Nat.minFac n ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hlt666 : Nat.minFac n < 666 := by nlinarith
  have hmem : Nat.minFac n ∈ ps := ps_complete _ hlt666 (td_of_prime hq)
  apply hall _ hmem
  refine ⟨by nlinarith, Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)⟩

/-- The product of the primes below 666. -/
def P : ℕ := 129150405245356758951128837939389870063162700601269812726926098829920304165120204220589959940818708176830946524771060295498039124201406810520856934647865088430953560875653428566985048570882677821329196481215292503014034401044680012107736697561649621856185162540641496254997701110

theorem P_eq : P = ps.prod := by decide +kernel

theorem ps_le : ∀ p ∈ ps, p ≤ 661 := by decide +kernel

/-- Primality test below 443556: trial division below 662, a gcd with `P` above. -/
def tg (n : ℕ) : Bool := if n < 662 then td n else Nat.beq (Nat.gcd n P) 1

theorem tg_iff {n : ℕ} (hlt : n < 443556) : tg n = true ↔ n.Prime := by
  by_cases hs : n < 662
  · show (if n < 662 then td n else Nat.beq (Nat.gcd n P) 1) = true ↔ _
    rw [if_pos hs]
    exact ⟨prime_of_td hlt, td_of_prime⟩
  · show (if n < 662 then td n else Nat.beq (Nat.gcd n P) 1) = true ↔ _
    rw [if_neg hs, Nat.beq_eq]
    constructor
    · intro hg
      by_contra hnp
      have hq : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
      have hsq : Nat.minFac n ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hlt666 : Nat.minFac n < 666 := by nlinarith
      have hmem : Nat.minFac n ∈ ps := ps_complete _ hlt666 (td_of_prime hq)
      have hdP : Nat.minFac n ∣ P := by
        rw [P_eq]
        exact List.dvd_prod hmem
      have hd : Nat.minFac n ∣ Nat.gcd n P := Nat.dvd_gcd (Nat.minFac_dvd n) hdP
      rw [hg] at hd
      exact hq.one_lt.ne' (Nat.dvd_one.mp hd)
    · intro hp
      show Nat.Coprime n P
      rw [P_eq, Nat.coprime_list_prod_right_iff]
      intro p hp'
      rw [hp.coprime_iff_not_dvd]
      intro hd
      have h1 := ps_le p hp'
      have h2 := ps_ge_two p hp'
      have h3 := Nat.le_of_dvd (by omega) hd
      omega

/-- `cb d a` counts the `k < 2 ^ d` with `tg (a + k)`. -/
def cb (d : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun a => bif tg a then 1 else 0)
    (fun d f a => f a + f (a + 2 ^ d)) d

theorem cb_eq (d a : ℕ) : cb d a = Nat.count (fun k => tg (a + k) = true) (2 ^ d) := by
  induction d generalizing a with
  | zero =>
    show (bif tg a then 1 else 0) = _
    rw [pow_zero, Nat.count_one]
    cases tg a <;> simp
  | succ d ih =>
    show cb d a + cb d (a + 2 ^ d) = _
    rw [pow_succ, Nat.mul_two, Nat.count_add, ih, ih]
    simp only [Nat.add_assoc]

theorem acc {a d c s a2 s2 : ℕ} (h : Nat.count (fun k => tg k = true) a = s) (hc : cb d a = c)
    (ha : a + 2 ^ d = a2) (hs : s + c = s2) : Nat.count (fun k => tg k = true) a2 = s2 := by
  rw [← ha, ← hs, Nat.count_add, ← cb_eq, hc, h]

theorem b0 : cb 16 0 = 6542 := by decide +kernel
theorem b1 : cb 16 65536 = 5709 := by decide +kernel
theorem b2 : cb 16 131072 = 5453 := by decide +kernel
theorem b3 : cb 16 196608 = 5296 := by decide +kernel
theorem b4 : cb 16 262144 = 5223 := by decide +kernel
theorem b5 : cb 16 327680 = 5112 := by decide +kernel
theorem b6 : cb 15 393216 = 2516 := by decide +kernel
theorem b7 : cb 14 425984 = 1275 := by decide +kernel
theorem b8 : cb 5 442368 = 2 := by decide +kernel
theorem b9 : cb 3 442400 = 0 := by decide +kernel
theorem b10 : cb 2 442408 = 0 := by decide +kernel
theorem b11 : cb 1 442412 = 0 := by decide +kernel
theorem b12 : cb 0 442414 = 0 := by decide +kernel

theorem s0 : Nat.count (fun k => tg k = true) 0 = 0 := Nat.count_zero _
theorem s1 : Nat.count (fun k => tg k = true) 65536 = 6542 := acc s0 b0 (by norm_num) (by norm_num)
theorem s2 : Nat.count (fun k => tg k = true) 131072 = 12251 := acc s1 b1 (by norm_num) (by norm_num)
theorem s3 : Nat.count (fun k => tg k = true) 196608 = 17704 := acc s2 b2 (by norm_num) (by norm_num)
theorem s4 : Nat.count (fun k => tg k = true) 262144 = 23000 := acc s3 b3 (by norm_num) (by norm_num)
theorem s5 : Nat.count (fun k => tg k = true) 327680 = 28223 := acc s4 b4 (by norm_num) (by norm_num)
theorem s6 : Nat.count (fun k => tg k = true) 393216 = 33335 := acc s5 b5 (by norm_num) (by norm_num)
theorem s7 : Nat.count (fun k => tg k = true) 425984 = 35851 := acc s6 b6 (by norm_num) (by norm_num)
theorem s8 : Nat.count (fun k => tg k = true) 442368 = 37126 := acc s7 b7 (by norm_num) (by norm_num)
theorem s9 : Nat.count (fun k => tg k = true) 442400 = 37128 := acc s8 b8 (by norm_num) (by norm_num)
theorem s10 : Nat.count (fun k => tg k = true) 442408 = 37128 := acc s9 b9 (by norm_num) (by norm_num)
theorem s11 : Nat.count (fun k => tg k = true) 442412 = 37128 := acc s10 b10 (by norm_num) (by norm_num)
theorem s12 : Nat.count (fun k => tg k = true) 442414 = 37128 := acc s11 b11 (by norm_num) (by norm_num)
theorem s13 : Nat.count (fun k => tg k = true) 442415 = 37128 := acc s12 b12 (by norm_num) (by norm_num)

theorem count_congr (n : ℕ) (hn : n ≤ 443556) :
    Nat.count Nat.Prime n = Nat.count (fun k => tg k = true) n := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  refine congrArg Finset.card (Finset.filter_congr ?_)
  intro x hx
  rw [Finset.mem_range] at hx
  exact (tg_iff (by omega)).symm

theorem pi_eq : Nat.primeCounting 442414 = 37128 := by
  have h := count_congr 442415 (by norm_num)
  rw [s13] at h
  exact h

theorem log_lt : Real.log (442414 : ℝ) < 1301 / 100 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h13 : (2.7182818283 : ℝ) ^ 13 < Real.exp 1 ^ 13 :=
    pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  have hsmall : (1 / 100 : ℝ) + 1 ≤ Real.exp (1 / 100) := Real.add_one_le_exp _
  have hsplit : Real.exp (1301 / 100) = Real.exp 1 ^ 13 * Real.exp (1 / 100) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    norm_num
  rw [hsplit]
  have hpos : (0 : ℝ) < Real.exp 1 ^ 13 := by positivity
  have key : (442414 : ℝ) < (2.7182818283 : ℝ) ^ 13 * ((1 / 100 : ℝ) + 1) := by norm_num
  calc (442414 : ℝ) < (2.7182818283 : ℝ) ^ 13 * ((1 / 100 : ℝ) + 1) := key
    _ ≤ Real.exp 1 ^ 13 * ((1 / 100 : ℝ) + 1) := by gcongr
    _ ≤ Real.exp 1 ^ 13 * Real.exp (1 / 100) := by gcongr

end A240886At442414

open A240886At442414 in
theorem OMA.solution : OMA.R_oeis_a240886_R1_H3_R2_H1_R1.H1 := by
  intro number _ _ h
  subst h
  rw [pi_eq]
  have hl := log_lt
  push_cast
  linarith
