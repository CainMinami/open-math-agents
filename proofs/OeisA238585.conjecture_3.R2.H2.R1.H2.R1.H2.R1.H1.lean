import OMAReductions.R_OeisA238585_conjecture_3_R2_H2_R1_H2_R1_H2_R1
import Mathlib

-- Proof of OeisA238585.conjecture_3.R2.H2.R1.H2.R1.H2.R1.H1:
-- Every n in (800, 1600] has an explicit prime p < n such that
-- prime(n)^2 + (prime(p) - 1)^2 is prime (at most 354785897), certified via
-- prime-count blocks up to 15000 and Lucas primality certificates.

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]

private def bigProd : ℕ := 31610054640417607788145206291543662493274686990

private lemma smallPrimes_prod : bigProd = smallPrimes.prod := by decide

private lemma dvd_bigProd {q : ℕ} (hq : q ∈ smallPrimes) : q ∣ bigProd := by
  rw [smallPrimes_prod]
  exact List.dvd_prod hq

private lemma prime_dvd_bigProd {p : ℕ} (hp : p.Prime) (h : p ∣ bigProd) :
    ∃ q ∈ smallPrimes, p = q := by
  have haux : ∀ l : List ℕ, p ∣ l.prod → ∃ q ∈ l, p ∣ q := by
    intro l; induction l with
    | nil => intro h; simp at h; have := hp.two_le; omega
    | cons a t ih =>
      intro h
      rw [List.prod_cons] at h
      rcases hp.dvd_mul.mp h with h1 | h2
      · exact ⟨a, by simp, h1⟩
      · obtain ⟨q, hq, hd⟩ := ih h2
        exact ⟨q, by simp [hq], hd⟩
  rw [smallPrimes_prod] at h
  obtain ⟨q, hq, hpq⟩ := haux smallPrimes h
  have hqprime : q.Prime := (by decide : ∀ r ∈ smallPrimes, r.Prime) q hq
  exact ⟨q, hq, (Nat.prime_dvd_prime_iff_eq hp hqprime).mp hpq⟩

private def isPrimeSmall (p : ℕ) : Bool :=
  if p ≤ 122 then smallPrimes.any (fun q => decide (p = q))
  else decide (p ≤ 15000) && decide (Nat.gcd p bigProd = 1)

private lemma isPrimeSmall_iff {p : ℕ} (hp : p ≤ 15000) : isPrimeSmall p = true ↔ p.Prime := by
  have hmem : ∀ q : ℕ, q ≤ 122 → (q ∈ smallPrimes ↔ q.Prime) := by
    intro q hq; interval_cases q <;> decide
  have hle122 : ∀ r ∈ smallPrimes, r ≤ 122 := by decide
  by_cases h122 : p ≤ 122
  · simp only [isPrimeSmall, if_pos h122, List.any_eq_true]
    constructor
    · rintro ⟨q, hq, hpq⟩
      simp only [decide_eq_true_eq] at hpq
      rw [hpq]; exact (hmem q (by omega)).mp hq
    · intro hpp
      exact ⟨p, (hmem p h122).mpr hpp, by simp⟩
  · simp only [isPrimeSmall, if_neg h122, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨-, h2⟩
      by_contra hnp
      have hm_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
      have hm_dvd : p.minFac ∣ p := Nat.minFac_dvd p
      have hm_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
      have hm_le : p.minFac ≤ 122 := by
        by_contra hgt
        have : (122 + 1) ^ 2 ≤ p.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      have hm_mem : p.minFac ∈ smallPrimes := (hmem _ hm_le).mpr hm_prime
      have hdvd : p.minFac ∣ bigProd := dvd_bigProd hm_mem
      have hg : p.minFac ∣ Nat.gcd p bigProd := Nat.dvd_gcd hm_dvd hdvd
      rw [h2] at hg
      have hle := Nat.le_of_dvd (by decide : 0 < 1) hg
      have := hm_prime.two_le
      omega
    · intro hpp
      refine ⟨by omega, ?_⟩
      have hdiv : Nat.gcd p bigProd ∣ p := Nat.gcd_dvd_left _ _
      rcases hpp.eq_one_or_self_of_dvd (Nat.gcd p bigProd) hdiv with h1 | h2
      · exact h1
      · exfalso
        obtain ⟨q, hq, hpq⟩ := prime_dvd_bigProd hpp (h2 ▸ Nat.gcd_dvd_right _ _)
        have := hle122 q hq
        omega


private def powMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | fuel + 1, b, n =>
    if n = 0 then 1 % m
    else
      let h := powMod m fuel ((b * b) % m) (n / 2)
      if n % 2 = 0 then h else (b * h) % m

private lemma powMod_eq (m : ℕ) :
    ∀ (fuel b n : ℕ), n < 2 ^ fuel → powMod m fuel b n = b ^ n % m
  | 0, b, n, hn => by
    have : n = 0 := by omega
    subst this; simp [powMod]
  | fuel + 1, b, n, hn => by
    unfold powMod
    split_ifs with h0 h2
    · subst h0; simp
    · have ih := powMod_eq m fuel ((b * b) % m) (n / 2) (by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega)
      rw [ih]; conv_rhs => rw [show n = 2 * (n / 2) by omega, pow_mul, sq]
      rw [Nat.pow_mod (b * b % m), Nat.mod_mod, ← Nat.pow_mod]
    · have ih := powMod_eq m fuel ((b * b) % m) (n / 2) (by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega)
      rw [ih]; conv_rhs => rw [show n = 2 * (n / 2) + 1 by omega, pow_succ', pow_mul, sq]
      dsimp only; rw [Nat.mul_mod b ((b * b) ^ (n / 2)), Nat.pow_mod (b * b) (n / 2), Nat.pow_mod (b * b % m) (n / 2), Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, Nat.mul_mod b, Nat.mod_mod, ← Nat.mul_mod]

private def prodList : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: r => p ^ e * prodList r

private lemma lucas_prime (p a : ℕ) (fs : List (ℕ × ℕ)) (hp2 : 2 ≤ p) (hp_lt : p < 2 ^ 29)
    (hprod : prodList fs = p - 1)
    (hf1 : powMod p 29 a (p - 1) = 1)
    (hqs : ∀ pe ∈ fs, pe.1.Prime ∧ powMod p 29 a ((p - 1) / pe.1) ≠ 1) : p.Prime := by
  have h1_lt : 1 < p := by omega
  have hne : NeZero p := ⟨by omega⟩
  have hpow_eq : ∀ k : ℕ, k ≤ p - 1 → powMod p 29 a k = a ^ k % p := fun k hk =>
    powMod_eq p 29 a k (by omega)
  have hfermat : (a : ZMod p) ^ (p - 1) = 1 := by
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, ← hpow_eq (p - 1) (le_refl _), hf1, Nat.cast_one]
  have hunit : IsUnit (a : ZMod p) := isUnit_iff_exists_inv.mpr ⟨(a : ZMod p) ^ (p - 2), by rw [← pow_succ', show p - 2 + 1 = p - 1 by omega, hfermat]⟩
  let u : (ZMod p)ˣ := hunit.unit
  have hu_val : (u : ZMod p) = (a : ZMod p) := IsUnit.unit_spec hunit
  have hu_pow : u ^ (p - 1) = 1 := Units.ext (by simp [hu_val, hfermat])
  have hdvd : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu_pow
  have hord_eq : orderOf u = p - 1 := by
    apply Nat.dvd_antisymm hdvd
    by_contra hnot
    have hlt : orderOf u < p - 1 := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) (fun he => hnot (he ▸ dvd_refl _))
    obtain ⟨d, hd⟩ := hdvd
    have hd1 : d ≠ 1 := by intro h1; rw [h1, mul_one] at hd; omega
    have hq_prime : d.minFac.Prime := Nat.minFac_prime hd1
    have hq_dvd_d : d.minFac ∣ d := Nat.minFac_dvd d
    have hq_dvd_prod : d.minFac ∣ prodList fs := hprod ▸ hd ▸ dvd_trans hq_dvd_d (dvd_mul_left d _)
    have hmem : ∃ pe ∈ fs, d.minFac ∣ pe.1 := by
      have haux : ∀ l : List (ℕ × ℕ), d.minFac ∣ prodList l → ∃ pe ∈ l, d.minFac ∣ pe.1 := by
        intro l; induction l with
        | nil => intro h; simp [prodList] at h; exact (hd1 h).elim
        | cons hd_l tl ih =>
          intro h; simp only [prodList] at h
          rcases hq_prime.dvd_mul.mp h with h1 | h2
          · exact ⟨hd_l, List.mem_cons_self, hq_prime.dvd_of_dvd_pow h1⟩
          · obtain ⟨pe, hm, hdvd_pe⟩ := ih h2
            exact ⟨pe, List.mem_cons_of_mem _ hm, hdvd_pe⟩
      exact haux fs hq_dvd_prod
    obtain ⟨pe, hpe_mem, hq_dvd_pe⟩ := hmem
    obtain ⟨hpe_prime, hpe_ne1⟩ := hqs pe hpe_mem
    have hq_eq : d.minFac = pe.1 := (Nat.prime_dvd_prime_iff_eq hq_prime hpe_prime).mp hq_dvd_pe
    rw [hq_eq] at hq_dvd_d
    obtain ⟨c, hc⟩ := hq_dvd_d
    have hord_dvd : orderOf u ∣ (p - 1) / pe.1 := by
      refine ⟨c, ?_⟩
      have : p - 1 = (orderOf u * c) * pe.1 := by rw [hd, hc]; ring
      rw [this, Nat.mul_div_cancel _ hpe_prime.pos]
    have hpow1_u : u ^ ((p - 1) / pe.1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd
    have hpow1_z : ((a ^ ((p - 1) / pe.1) % p : ℕ) : ZMod p) = (1 : ZMod p) := by
      rw [ZMod.natCast_mod, Nat.cast_pow, ← hu_val]
      have := congrArg (Units.val : (ZMod p)ˣ → ZMod p) hpow1_u
      simpa using this
    have hmod1 : a ^ ((p - 1) / pe.1) % p = 1 := by
      have h := (ZMod.natCast_eq_natCast_iff (a ^ ((p - 1) / pe.1) % p) 1 p).mp (by simpa using hpow1_z)
      rw [Nat.ModEq, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.mod_eq_of_lt h1_lt] at h
      exact h
    exact hpe_ne1 ((hpow_eq _ (Nat.div_le_self _ _)).trans hmod1)
  have hle_tot : p - 1 ≤ p.totient := by
    rw [← hord_eq, ← ZMod.card_units_eq_totient p]
    exact orderOf_le_card_univ
  have htot_lt : p.totient < p := Nat.totient_lt p (by omega)
  have htot_eq : p.totient = p - 1 := by omega
  exact (Nat.totient_eq_iff_prime (by omega)).mp htot_eq


private lemma pr_37984169 : Nat.Prime 37984169 := by
  refine lucas_prime 37984169 3 [(2,3), (809,1), (5869,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 809 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5869 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_38107529 : Nat.Prime 38107529 := by
  refine lucas_prime 38107529 3 [(2,3), (103,2), (449,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 103 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 449 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_38612501 : Nat.Prime 38612501 := by
  refine lucas_prime 38612501 2 [(2,2), (5,5), (3089,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3089 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_38701097 : Nat.Prime 38701097 := by
  refine lucas_prime 38701097 3 [(2,3), (7,1), (73,1), (9467,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 73 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 9467 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_39143837 : Nat.Prime 39143837 := by
  refine lucas_prime 39143837 2 [(2,2), (2647,1), (3697,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2647 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3697 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_39325697 : Nat.Prime 39325697 := by
  refine lucas_prime 39325697 3 [(2,12), (9601,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 9601 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_39853057 : Nat.Prime 39853057 := by
  refine lucas_prime 39853057 5 [(2,10), (3,1), (12973,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 12973 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_39904589 : Nat.Prime 39904589 := by
  refine lucas_prime 39904589 2 [(2,2), (977,1), (10211,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 977 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 10211 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_39933977 : Nat.Prime 39933977 := by
  refine lucas_prime 39933977 3 [(2,3), (349,1), (14303,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 349 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 14303 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_40336217 : Nat.Prime 40336217 := by
  refine lucas_prime 40336217 3 [(2,3), (29,1), (37,2), (127,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 127 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_40385273 : Nat.Prime 40385273 := by
  refine lucas_prime 40385273 3 [(2,3), (977,1), (5167,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 977 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5167 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_40538497 : Nat.Prime 40538497 := by
  refine lucas_prime 40538497 5 [(2,7), (3,1), (229,1), (461,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 229 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 461 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_40691657 : Nat.Prime 40691657 := by
  refine lucas_prime 40691657 3 [(2,3), (1223,1), (4159,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1223 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4159 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_41117437 : Nat.Prime 41117437 := by
  refine lucas_prime 41117437 6 [(2,2), (3,3), (317,1), (1201,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 317 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1201 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_41591201 : Nat.Prime 41591201 := by
  refine lucas_prime 41591201 3 [(2,5), (5,2), (7,2), (1061,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1061 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_42133097 : Nat.Prime 42133097 := by
  refine lucas_prime 42133097 3 [(2,3), (829,1), (6353,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 829 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6353 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_42523457 : Nat.Prime 42523457 := by
  refine lucas_prime 42523457 3 [(2,6), (227,1), (2927,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 227 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2927 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_42972109 : Nat.Prime 42972109 := by
  refine lucas_prime 42972109 2 [(2,2), (3,1), (1531,1), (2339,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1531 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2339 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_43052693 : Nat.Prime 43052693 := by
  refine lucas_prime 43052693 2 [(2,2), (1301,1), (8273,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1301 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8273 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_43176097 : Nat.Prime 43176097 := by
  refine lucas_prime 43176097 5 [(2,5), (3,2), (197,1), (761,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 197 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 761 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_43178141 : Nat.Prime 43178141 := by
  refine lucas_prime 43178141 2 [(2,2), (5,1), (157,1), (13751,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 157 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13751 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_43257653 : Nat.Prime 43257653 := by
  refine lucas_prime 43257653 2 [(2,2), (977,1), (11069,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 977 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11069 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_43385737 : Nat.Prime 43385737 := by
  refine lucas_prime 43385737 5 [(2,3), (3,1), (787,1), (2297,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 787 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2297 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_43864049 : Nat.Prime 43864049 := by
  refine lucas_prime 43864049 3 [(2,4), (829,1), (3307,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 829 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3307 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_44016353 : Nat.Prime 44016353 := by
  refine lucas_prime 44016353 3 [(2,5), (193,1), (7127,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 193 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7127 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_44209769 : Nat.Prime 44209769 := by
  refine lucas_prime 44209769 3 [(2,3), (1789,1), (3089,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1789 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3089 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_44394257 : Nat.Prime 44394257 := by
  refine lucas_prime 44394257 3 [(2,4), (491,1), (5651,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 491 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5651 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_44422409 : Nat.Prime 44422409 := by
  refine lucas_prime 44422409 3 [(2,3), (2017,1), (2753,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2017 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2753 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_44721737 : Nat.Prime 44721737 := by
  refine lucas_prime 44721737 3 [(2,3), (443,1), (12619,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 443 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 12619 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_44742977 : Nat.Prime 44742977 := by
  refine lucas_prime 44742977 3 [(2,6), (83,1), (8423,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 83 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8423 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_44981081 : Nat.Prime 44981081 := by
  refine lucas_prime 44981081 3 [(2,3), (5,1), (977,1), (1151,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 977 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1151 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_45577837 : Nat.Prime 45577837 := by
  refine lucas_prime 45577837 11 [(2,2), (3,3), (503,1), (839,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 503 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 839 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_45817637 : Nat.Prime 45817637 := by
  refine lucas_prime 45817637 2 [(2,2), (1091,1), (10499,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1091 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 10499 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_45941801 : Nat.Prime 45941801 := by
  refine lucas_prime 45941801 3 [(2,3), (5,2), (29,1), (89,2)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 89 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_46018673 : Nat.Prime 46018673 := by
  refine lucas_prime 46018673 3 [(2,4), (7,1), (641,2)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 641 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_46361417 : Nat.Prime 46361417 := by
  refine lucas_prime 46361417 3 [(2,3), (1259,1), (4603,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1259 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4603 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_46489337 : Nat.Prime 46489337 := by
  refine lucas_prime 46489337 3 [(2,3), (31,2), (6047,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6047 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_46751297 : Nat.Prime 46751297 := by
  refine lucas_prime 46751297 3 [(2,6), (107,1), (6827,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 107 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6827 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_46823617 : Nat.Prime 46823617 := by
  refine lucas_prime 46823617 5 [(2,6), (3,3), (7,3), (79,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 79 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_46893641 : Nat.Prime 46893641 := by
  refine lucas_prime 46893641 3 [(2,3), (5,1), (397,1), (2953,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 397 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2953 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_46901489 : Nat.Prime 46901489 := by
  refine lucas_prime 46901489 3 [(2,4), (47,2), (1327,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 47 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1327 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_46965533 : Nat.Prime 46965533 := by
  refine lucas_prime 46965533 2 [(2,2), (3329,1), (3527,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3329 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3527 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_47000957 : Nat.Prime 47000957 := by
  refine lucas_prime 47000957 2 [(2,2), (101,1), (317,1), (367,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 101 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 317 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 367 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_47014697 : Nat.Prime 47014697 := by
  refine lucas_prime 47014697 3 [(2,3), (1187,1), (4951,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1187 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4951 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_47411789 : Nat.Prime 47411789 := by
  refine lucas_prime 47411789 2 [(2,2), (139,1), (269,1), (317,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 139 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 269 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 317 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_47706749 : Nat.Prime 47706749 := by
  refine lucas_prime 47706749 2 [(2,2), (2267,1), (5261,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2267 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5261 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_47712433 : Nat.Prime 47712433 := by
  refine lucas_prime 47712433 7 [(2,4), (3,1), (997,2)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 997 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_48141377 : Nat.Prime 48141377 := by
  refine lucas_prime 48141377 3 [(2,6), (67,1), (103,1), (109,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 67 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 103 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 109 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_49042913 : Nat.Prime 49042913 := by
  refine lucas_prime 49042913 3 [(2,5), (653,1), (2347,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 653 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2347 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_49253537 : Nat.Prime 49253537 := by
  refine lucas_prime 49253537 3 [(2,5), (53,1), (113,1), (257,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 53 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 113 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 257 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_49547777 : Nat.Prime 49547777 := by
  refine lucas_prime 49547777 3 [(2,9), (29,1), (47,1), (71,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 47 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 71 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_49647617 : Nat.Prime 49647617 := by
  refine lucas_prime 49647617 3 [(2,12), (17,1), (23,1), (31,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_49800593 : Nat.Prime 49800593 := by
  refine lucas_prime 49800593 3 [(2,4), (1193,1), (2609,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1193 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2609 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_49827353 : Nat.Prime 49827353 := by
  refine lucas_prime 49827353 3 [(2,3), (947,1), (6577,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 947 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6577 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_50112497 : Nat.Prime 50112497 := by
  refine lucas_prime 50112497 5 [(2,4), (7,2), (41,1), (1559,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 41 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1559 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_50243273 : Nat.Prime 50243273 := by
  refine lucas_prime 50243273 3 [(2,3), (73,1), (227,1), (379,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 73 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 227 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 379 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_50400437 : Nat.Prime 50400437 := by
  refine lucas_prime 50400437 2 [(2,2), (173,2), (421,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 173 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 421 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_50800853 : Nat.Prime 50800853 := by
  refine lucas_prime 50800853 2 [(2,2), (37,2), (9277,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 9277 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_50812913 : Nat.Prime 50812913 := by
  refine lucas_prime 50812913 3 [(2,4), (677,1), (4691,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 677 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4691 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_50893541 : Nat.Prime 50893541 := by
  refine lucas_prime 50893541 3 [(2,2), (5,1), (503,1), (5059,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 503 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5059 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_50945977 : Nat.Prime 50945977 := by
  refine lucas_prime 50945977 5 [(2,3), (3,3), (163,1), (1447,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 163 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1447 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_51136817 : Nat.Prime 51136817 := by
  refine lucas_prime 51136817 3 [(2,4), (17,2), (11059,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11059 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_51767393 : Nat.Prime 51767393 := by
  refine lucas_prime 51767393 3 [(2,5), (733,1), (2207,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 733 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2207 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_51784637 : Nat.Prime 51784637 := by
  refine lucas_prime 51784637 2 [(2,2), (3163,1), (4093,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3163 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4093 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_51874049 : Nat.Prime 51874049 := by
  refine lucas_prime 51874049 3 [(2,8), (97,1), (2089,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 97 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2089 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_51997313 : Nat.Prime 51997313 := by
  refine lucas_prime 51997313 3 [(2,7), (271,1), (1499,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 271 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1499 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_52002877 : Nat.Prime 52002877 := by
  refine lucas_prime 52002877 19 [(2,2), (3,1), (971,1), (4463,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 971 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4463 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_52052513 : Nat.Prime 52052513 := by
  refine lucas_prime 52052513 3 [(2,5), (673,1), (2417,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 673 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2417 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_52247917 : Nat.Prime 52247917 := by
  refine lucas_prime 52247917 5 [(2,2), (3,5), (7,2), (1097,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1097 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_52258457 : Nat.Prime 52258457 := by
  refine lucas_prime 52258457 3 [(2,3), (61,1), (173,1), (619,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 61 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 173 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 619 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_52703909 : Nat.Prime 52703909 := by
  refine lucas_prime 52703909 2 [(2,2), (1571,1), (8387,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1571 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8387 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_52755737 : Nat.Prime 52755737 := by
  refine lucas_prime 52755737 3 [(2,3), (11,1), (487,1), (1231,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 487 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1231 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_52921853 : Nat.Prime 52921853 := by
  refine lucas_prime 52921853 2 [(2,2), (3079,1), (4297,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3079 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4297 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_52995857 : Nat.Prime 52995857 := by
  refine lucas_prime 52995857 3 [(2,4), (1367,1), (2423,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1367 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2423 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_53020217 : Nat.Prime 53020217 := by
  refine lucas_prime 53020217 3 [(2,3), (41,1), (109,1), (1483,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 41 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 109 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1483 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_53370113 : Nat.Prime 53370113 := by
  refine lucas_prime 53370113 3 [(2,8), (163,1), (1279,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 163 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1279 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_53399693 : Nat.Prime 53399693 := by
  refine lucas_prime 53399693 2 [(2,2), (2879,1), (4637,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2879 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4637 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_53508569 : Nat.Prime 53508569 := by
  refine lucas_prime 53508569 3 [(2,3), (1021,1), (6551,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1021 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6551 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_53650313 : Nat.Prime 53650313 := by
  refine lucas_prime 53650313 3 [(2,3), (47,1), (97,1), (1471,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 47 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 97 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1471 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_53682913 : Nat.Prime 53682913 := by
  refine lucas_prime 53682913 5 [(2,5), (3,4), (139,1), (149,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 139 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 149 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_53957789 : Nat.Prime 53957789 := by
  refine lucas_prime 53957789 2 [(2,2), (2729,1), (4943,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2729 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4943 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_54586097 : Nat.Prime 54586097 := by
  refine lucas_prime 54586097 3 [(2,4), (647,1), (5273,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 647 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5273 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_54670817 : Nat.Prime 54670817 := by
  refine lucas_prime 54670817 3 [(2,5), (23,1), (59,1), (1259,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 59 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1259 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_54779009 : Nat.Prime 54779009 := by
  refine lucas_prime 54779009 3 [(2,7), (23,2), (809,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 809 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_55223489 : Nat.Prime 55223489 := by
  refine lucas_prime 55223489 3 [(2,6), (283,1), (3049,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 283 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3049 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_55550633 : Nat.Prime 55550633 := by
  refine lucas_prime 55550633 3 [(2,3), (1093,1), (6353,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1093 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6353 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_55780817 : Nat.Prime 55780817 := by
  refine lucas_prime 55780817 3 [(2,4), (7,2), (13,2), (421,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 421 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_55818449 : Nat.Prime 55818449 := by
  refine lucas_prime 55818449 3 [(2,4), (7,4), (1453,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1453 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_55907129 : Nat.Prime 55907129 := by
  refine lucas_prime 55907129 3 [(2,3), (29,1), (397,1), (607,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 397 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 607 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_55975433 : Nat.Prime 55975433 := by
  refine lucas_prime 55975433 3 [(2,3), (1151,1), (6079,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1151 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6079 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_55983821 : Nat.Prime 55983821 := by
  refine lucas_prime 55983821 2 [(2,2), (5,1), (491,1), (5701,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 491 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5701 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_56018449 : Nat.Prime 56018449 := by
  refine lucas_prime 56018449 13 [(2,4), (3,2), (73,3)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 73 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_56101337 : Nat.Prime 56101337 := by
  refine lucas_prime 56101337 3 [(2,3), (113,1), (229,1), (271,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 113 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 229 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 271 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_56125361 : Nat.Prime 56125361 := by
  refine lucas_prime 56125361 3 [(2,4), (5,1), (167,1), (4201,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 167 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4201 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_56202281 : Nat.Prime 56202281 := by
  refine lucas_prime 56202281 13 [(2,3), (5,1), (67,2), (313,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 67 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 313 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_56942857 : Nat.Prime 56942857 := by
  refine lucas_prime 56942857 5 [(2,3), (3,2), (311,1), (2543,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 311 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2543 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_57622529 : Nat.Prime 57622529 := by
  refine lucas_prime 57622529 3 [(2,14), (3517,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3517 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_57623537 : Nat.Prime 57623537 := by
  refine lucas_prime 57623537 3 [(2,4), (719,1), (5009,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 719 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5009 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_57684401 : Nat.Prime 57684401 := by
  refine lucas_prime 57684401 3 [(2,4), (5,2), (17,2), (499,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 499 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_57772097 : Nat.Prime 57772097 := by
  refine lucas_prime 57772097 5 [(2,6), (31,1), (37,1), (787,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 787 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_57812333 : Nat.Prime 57812333 := by
  refine lucas_prime 57812333 2 [(2,2), (3037,1), (4759,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3037 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4759 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_58060313 : Nat.Prime 58060313 := by
  refine lucas_prime 58060313 3 [(2,3), (809,1), (8971,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 809 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8971 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_58211537 : Nat.Prime 58211537 := by
  refine lucas_prime 58211537 3 [(2,4), (17,2), (12589,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 12589 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_58226537 : Nat.Prime 58226537 := by
  refine lucas_prime 58226537 3 [(2,3), (1889,1), (3853,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1889 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3853 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_58379753 : Nat.Prime 58379753 := by
  refine lucas_prime 58379753 3 [(2,3), (1823,1), (4003,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1823 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4003 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_58405673 : Nat.Prime 58405673 := by
  refine lucas_prime 58405673 3 [(2,3), (13,1), (431,1), (1303,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 431 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1303 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_58912013 : Nat.Prime 58912013 := by
  refine lucas_prime 58912013 2 [(2,2), (2311,1), (6373,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2311 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6373 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_59552057 : Nat.Prime 59552057 := by
  refine lucas_prime 59552057 3 [(2,3), (821,1), (9067,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 821 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 9067 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_59638097 : Nat.Prime 59638097 := by
  refine lucas_prime 59638097 3 [(2,4), (7,3), (10867,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 10867 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_59693969 : Nat.Prime 59693969 := by
  refine lucas_prime 59693969 3 [(2,4), (461,1), (8093,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 461 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8093 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_60071657 : Nat.Prime 60071657 := by
  refine lucas_prime 60071657 3 [(2,3), (2371,1), (3167,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2371 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3167 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_60161033 : Nat.Prime 60161033 := by
  refine lucas_prime 60161033 3 [(2,3), (1109,1), (6781,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1109 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6781 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_60170557 : Nat.Prime 60170557 := by
  refine lucas_prime 60170557 2 [(2,2), (3,1), (67,2), (1117,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 67 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1117 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_60221233 : Nat.Prime 60221233 := by
  refine lucas_prime 60221233 5 [(2,4), (3,7), (1721,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1721 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_60276893 : Nat.Prime 60276893 := by
  refine lucas_prime 60276893 2 [(2,2), (13,3), (19,3)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_60458009 : Nat.Prime 60458009 := by
  refine lucas_prime 60458009 3 [(2,3), (13,1), (59,2), (167,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 59 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 167 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_60483833 : Nat.Prime 60483833 := by
  refine lucas_prime 60483833 3 [(2,3), (2521,1), (2999,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2521 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2999 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_60486893 : Nat.Prime 60486893 := by
  refine lucas_prime 60486893 2 [(2,2), (89,1), (131,1), (1297,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 89 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 131 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1297 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_60677377 : Nat.Prime 60677377 := by
  refine lucas_prime 60677377 5 [(2,8), (3,1), (41,2), (47,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 41 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 47 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_60969457 : Nat.Prime 60969457 := by
  refine lucas_prime 60969457 7 [(2,4), (3,3), (107,1), (1319,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 107 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1319 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_61092077 : Nat.Prime 61092077 := by
  refine lucas_prime 61092077 2 [(2,2), (1669,1), (9151,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1669 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 9151 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_61172777 : Nat.Prime 61172777 := by
  refine lucas_prime 61172777 3 [(2,3), (7,2), (113,1), (1381,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 113 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1381 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_61522193 : Nat.Prime 61522193 := by
  refine lucas_prime 61522193 3 [(2,4), (839,1), (4583,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 839 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4583 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_61610177 : Nat.Prime 61610177 := by
  refine lucas_prime 61610177 5 [(2,6), (17,2), (3331,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3331 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_61701293 : Nat.Prime 61701293 := by
  refine lucas_prime 61701293 2 [(2,2), (1721,1), (8963,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1721 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8963 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_61795313 : Nat.Prime 61795313 := by
  refine lucas_prime 61795313 3 [(2,4), (983,1), (3929,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 983 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3929 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_61860737 : Nat.Prime 61860737 := by
  refine lucas_prime 61860737 3 [(2,7), (7,3), (1409,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1409 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_61926857 : Nat.Prime 61926857 := by
  refine lucas_prime 61926857 3 [(2,3), (23,2), (14633,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 14633 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_62341277 : Nat.Prime 62341277 := by
  refine lucas_prime 62341277 2 [(2,2), (2729,1), (5711,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2729 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5711 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_62781473 : Nat.Prime 62781473 := by
  refine lucas_prime 62781473 3 [(2,5), (13,3), (19,1), (47,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 47 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_62962037 : Nat.Prime 62962037 := by
  refine lucas_prime 62962037 2 [(2,2), (149,2), (709,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 149 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 709 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_63022229 : Nat.Prime 63022229 := by
  refine lucas_prime 63022229 2 [(2,2), (3203,1), (4919,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3203 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4919 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_63075613 : Nat.Prime 63075613 := by
  refine lucas_prime 63075613 2 [(2,2), (3,1), (1039,1), (5059,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1039 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5059 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_63184897 : Nat.Prime 63184897 := by
  refine lucas_prime 63184897 5 [(2,13), (3,2), (857,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 857 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_63276001 : Nat.Prime 63276001 := by
  refine lucas_prime 63276001 11 [(2,5), (3,1), (5,3), (5273,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5273 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_63485777 : Nat.Prime 63485777 := by
  refine lucas_prime 63485777 3 [(2,4), (127,1), (157,1), (199,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 127 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 157 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 199 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_63486701 : Nat.Prime 63486701 := by
  refine lucas_prime 63486701 2 [(2,2), (5,2), (83,1), (7649,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 83 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7649 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_63662609 : Nat.Prime 63662609 := by
  refine lucas_prime 63662609 3 [(2,4), (1201,1), (3313,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1201 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3313 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_64076237 : Nat.Prime 64076237 := by
  refine lucas_prime 64076237 2 [(2,2), (7,1), (643,1), (3559,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 643 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3559 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_64151993 : Nat.Prime 64151993 := by
  refine lucas_prime 64151993 3 [(2,3), (47,1), (61,1), (2797,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 47 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 61 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2797 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_64191377 : Nat.Prime 64191377 := by
  refine lucas_prime 64191377 3 [(2,4), (491,1), (8171,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 491 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8171 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_64200457 : Nat.Prime 64200457 := by
  refine lucas_prime 64200457 5 [(2,3), (3,2), (79,1), (11287,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 79 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11287 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_64206173 : Nat.Prime 64206173 := by
  refine lucas_prime 64206173 2 [(2,2), (1667,1), (9629,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1667 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 9629 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_64363613 : Nat.Prime 64363613 := by
  refine lucas_prime 64363613 2 [(2,2), (173,1), (281,1), (331,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 173 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 281 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 331 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_64432289 : Nat.Prime 64432289 := by
  refine lucas_prime 64432289 3 [(2,5), (503,1), (4003,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 503 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4003 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_65180729 : Nat.Prime 65180729 := by
  refine lucas_prime 65180729 3 [(2,3), (47,1), (229,1), (757,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 47 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 229 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 757 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_65262833 : Nat.Prime 65262833 := by
  refine lucas_prime 65262833 3 [(2,4), (877,1), (4651,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 877 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4651 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_65279657 : Nat.Prime 65279657 := by
  refine lucas_prime 65279657 3 [(2,3), (13,1), (229,1), (2741,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 229 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2741 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_65297657 : Nat.Prime 65297657 := by
  refine lucas_prime 65297657 3 [(2,3), (31,1), (281,1), (937,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 281 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 937 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_65378737 : Nat.Prime 65378737 := by
  refine lucas_prime 65378737 5 [(2,4), (3,2), (17,2), (1571,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1571 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_65434049 : Nat.Prime 65434049 := by
  refine lucas_prime 65434049 3 [(2,6), (277,1), (3691,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 277 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3691 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_65608637 : Nat.Prime 65608637 := by
  refine lucas_prime 65608637 2 [(2,2), (2503,1), (6553,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2503 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6553 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_65817209 : Nat.Prime 65817209 := by
  refine lucas_prime 65817209 3 [(2,3), (1409,1), (5839,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1409 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5839 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_65940353 : Nat.Prime 65940353 := by
  refine lucas_prime 65940353 3 [(2,7), (79,1), (6521,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 79 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6521 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_66089729 : Nat.Prime 66089729 := by
  refine lucas_prime 66089729 3 [(2,8), (53,1), (4871,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 53 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4871 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_66140513 : Nat.Prime 66140513 := by
  refine lucas_prime 66140513 3 [(2,5), (1291,1), (1601,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1291 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1601 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_66234997 : Nat.Prime 66234997 := by
  refine lucas_prime 66234997 2 [(2,2), (3,5), (83,1), (821,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 83 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 821 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_66310529 : Nat.Prime 66310529 := by
  refine lucas_prime 66310529 3 [(2,7), (631,1), (821,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 631 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 821 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_66316073 : Nat.Prime 66316073 := by
  refine lucas_prime 66316073 3 [(2,3), (1171,1), (7079,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1171 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7079 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_66508193 : Nat.Prime 66508193 := by
  refine lucas_prime 66508193 3 [(2,5), (479,1), (4339,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 479 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4339 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_66557549 : Nat.Prime 66557549 := by
  refine lucas_prime 66557549 2 [(2,2), (1373,1), (12119,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1373 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 12119 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_66631673 : Nat.Prime 66631673 := by
  refine lucas_prime 66631673 3 [(2,3), (37,1), (229,1), (983,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 229 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 983 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_66670273 : Nat.Prime 66670273 := by
  refine lucas_prime 66670273 5 [(2,6), (3,2), (283,1), (409,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 283 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 409 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_67092737 : Nat.Prime 67092737 := by
  refine lucas_prime 67092737 3 [(2,8), (137,1), (1913,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 137 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1913 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_67331393 : Nat.Prime 67331393 := by
  refine lucas_prime 67331393 3 [(2,6), (773,1), (1361,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 773 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1361 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_67475209 : Nat.Prime 67475209 := by
  refine lucas_prime 67475209 11 [(2,3), (3,1), (991,1), (2837,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 991 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2837 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_67964297 : Nat.Prime 67964297 := by
  refine lucas_prime 67964297 3 [(2,3), (947,1), (8971,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 947 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8971 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_67979137 : Nat.Prime 67979137 := by
  refine lucas_prime 67979137 5 [(2,7), (3,1), (211,1), (839,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 211 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 839 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_67990457 : Nat.Prime 67990457 := by
  refine lucas_prime 67990457 3 [(2,3), (1009,1), (8423,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1009 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8423 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_68298557 : Nat.Prime 68298557 := by
  refine lucas_prime 68298557 2 [(2,2), (53,1), (113,1), (2851,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 53 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 113 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2851 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_68378273 : Nat.Prime 68378273 := by
  refine lucas_prime 68378273 3 [(2,5), (1117,1), (1913,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1117 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1913 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_68892073 : Nat.Prime 68892073 := by
  refine lucas_prime 68892073 7 [(2,3), (3,1), (607,1), (4729,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 607 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4729 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_68915129 : Nat.Prime 68915129 := by
  refine lucas_prime 68915129 3 [(2,3), (19,1), (67,2), (101,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 67 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 101 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_69270353 : Nat.Prime 69270353 := by
  refine lucas_prime 69270353 3 [(2,4), (19,1), (191,1), (1193,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 191 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1193 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_69387089 : Nat.Prime 69387089 := by
  refine lucas_prime 69387089 3 [(2,4), (19,2), (41,1), (293,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 41 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 293 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_69447593 : Nat.Prime 69447593 := by
  refine lucas_prime 69447593 3 [(2,3), (2729,1), (3181,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2729 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3181 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_69729329 : Nat.Prime 69729329 := by
  refine lucas_prime 69729329 3 [(2,4), (809,1), (5387,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 809 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5387 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_69929513 : Nat.Prime 69929513 := by
  refine lucas_prime 69929513 3 [(2,3), (1877,1), (4657,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1877 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4657 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_70040417 : Nat.Prime 70040417 := by
  refine lucas_prime 70040417 3 [(2,5), (593,1), (3691,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 593 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3691 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_70132289 : Nat.Prime 70132289 := by
  refine lucas_prime 70132289 3 [(2,6), (103,1), (10639,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 103 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 10639 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_70133621 : Nat.Prime 70133621 := by
  refine lucas_prime 70133621 3 [(2,2), (5,1), (1307,1), (2683,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1307 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2683 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_70172273 : Nat.Prime 70172273 := by
  refine lucas_prime 70172273 3 [(2,4), (73,2), (823,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 73 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 823 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_70192769 : Nat.Prime 70192769 := by
  refine lucas_prime 70192769 6 [(2,7), (83,1), (6607,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 83 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6607 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_70375337 : Nat.Prime 70375337 := by
  refine lucas_prime 70375337 3 [(2,3), (811,1), (10847,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 811 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 10847 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_70404353 : Nat.Prime 70404353 := by
  refine lucas_prime 70404353 3 [(2,8), (53,1), (5189,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 53 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5189 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_70814089 : Nat.Prime 70814089 := by
  refine lucas_prime 70814089 14 [(2,3), (3,5), (73,1), (499,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 73 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 499 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_70879577 : Nat.Prime 70879577 := by
  refine lucas_prime 70879577 3 [(2,3), (19,1), (353,1), (1321,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 353 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1321 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_70923577 : Nat.Prime 70923577 := by
  refine lucas_prime 70923577 10 [(2,3), (3,1), (929,1), (3181,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 929 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3181 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_70959677 : Nat.Prime 70959677 := by
  refine lucas_prime 70959677 2 [(2,2), (1553,1), (11423,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1553 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11423 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_71000717 : Nat.Prime 71000717 := by
  refine lucas_prime 71000717 2 [(2,2), (1583,1), (11213,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1583 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11213 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_71048297 : Nat.Prime 71048297 := by
  refine lucas_prime 71048297 3 [(2,3), (11,2), (19,1), (3863,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3863 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_71175817 : Nat.Prime 71175817 := by
  refine lucas_prime 71175817 7 [(2,3), (3,2), (409,1), (2417,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 409 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2417 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_71341849 : Nat.Prime 71341849 := by
  refine lucas_prime 71341849 11 [(2,3), (3,2), (839,1), (1181,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 839 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1181 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_72007829 : Nat.Prime 72007829 := by
  refine lucas_prime 72007829 2 [(2,2), (2857,1), (6301,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2857 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6301 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_72063977 : Nat.Prime 72063977 := by
  refine lucas_prime 72063977 3 [(2,3), (1279,1), (7043,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1279 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7043 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_72537629 : Nat.Prime 72537629 := by
  refine lucas_prime 72537629 2 [(2,2), (3889,1), (4663,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3889 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4663 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_72562037 : Nat.Prime 72562037 := by
  refine lucas_prime 72562037 2 [(2,2), (101,1), (293,1), (613,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 101 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 293 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 613 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_72610397 : Nat.Prime 72610397 := by
  refine lucas_prime 72610397 2 [(2,2), (2243,1), (8093,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2243 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8093 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_72872497 : Nat.Prime 72872497 := by
  refine lucas_prime 72872497 5 [(2,4), (3,2), (463,1), (1093,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 463 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1093 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_73420993 : Nat.Prime 73420993 := by
  refine lucas_prime 73420993 5 [(2,6), (3,5), (4721,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4721 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_73628081 : Nat.Prime 73628081 := by
  refine lucas_prime 73628081 11 [(2,4), (5,1), (229,1), (4019,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 229 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4019 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_73656329 : Nat.Prime 73656329 := by
  refine lucas_prime 73656329 3 [(2,3), (883,1), (10427,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 883 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 10427 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_73689689 : Nat.Prime 73689689 := by
  refine lucas_prime 73689689 3 [(2,3), (1669,1), (5519,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1669 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5519 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_73798273 : Nat.Prime 73798273 := by
  refine lucas_prime 73798273 7 [(2,7), (3,2), (29,1), (47,2)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 47 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_73879937 : Nat.Prime 73879937 := by
  refine lucas_prime 73879937 3 [(2,7), (13,1), (29,1), (1531,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1531 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_73991297 : Nat.Prime 73991297 := by
  refine lucas_prime 73991297 5 [(2,7), (29,1), (31,1), (643,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 643 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_74459897 : Nat.Prime 74459897 := by
  refine lucas_prime 74459897 3 [(2,3), (7,1), (367,1), (3623,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 367 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3623 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_74504609 : Nat.Prime 74504609 := by
  refine lucas_prime 74504609 3 [(2,5), (17,1), (151,1), (907,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 151 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 907 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_74516129 : Nat.Prime 74516129 := by
  refine lucas_prime 74516129 3 [(2,5), (587,1), (3967,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 587 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3967 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_74694461 : Nat.Prime 74694461 := by
  refine lucas_prime 74694461 2 [(2,2), (5,1), (751,1), (4973,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 751 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4973 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_74738561 : Nat.Prime 74738561 := by
  refine lucas_prime 74738561 3 [(2,7), (5,1), (13,2), (691,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 691 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_74943377 : Nat.Prime 74943377 := by
  refine lucas_prime 74943377 3 [(2,4), (547,1), (8563,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 547 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8563 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_74969309 : Nat.Prime 74969309 := by
  refine lucas_prime 74969309 2 [(2,2), (1657,1), (11311,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1657 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11311 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_75033473 : Nat.Prime 75033473 := by
  refine lucas_prime 75033473 3 [(2,7), (631,1), (929,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 631 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 929 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_75331769 : Nat.Prime 75331769 := by
  refine lucas_prime 75331769 3 [(2,3), (1187,1), (7933,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1187 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7933 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_75599933 : Nat.Prime 75599933 := by
  refine lucas_prime 75599933 2 [(2,2), (197,2), (487,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 197 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 487 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_76091693 : Nat.Prime 76091693 := by
  refine lucas_prime 76091693 2 [(2,2), (2063,1), (9221,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2063 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 9221 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_76165597 : Nat.Prime 76165597 := by
  refine lucas_prime 76165597 6 [(2,2), (3,4), (13,3), (107,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 107 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_76485037 : Nat.Prime 76485037 := by
  refine lucas_prime 76485037 2 [(2,2), (3,1), (1171,1), (5443,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1171 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5443 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_76694369 : Nat.Prime 76694369 := by
  refine lucas_prime 76694369 3 [(2,5), (641,1), (3739,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 641 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3739 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_76826609 : Nat.Prime 76826609 := by
  refine lucas_prime 76826609 3 [(2,4), (523,1), (9181,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 523 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 9181 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_76915121 : Nat.Prime 76915121 := by
  refine lucas_prime 76915121 3 [(2,4), (5,1), (739,1), (1301,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 739 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1301 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_76933477 : Nat.Prime 76933477 := by
  refine lucas_prime 76933477 17 [(2,2), (3,4), (367,1), (647,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 367 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 647 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_77080097 : Nat.Prime 77080097 := by
  refine lucas_prime 77080097 3 [(2,5), (293,1), (8221,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 293 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8221 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_77127497 : Nat.Prime 77127497 := by
  refine lucas_prime 77127497 3 [(2,3), (2111,1), (4567,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2111 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4567 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_77524493 : Nat.Prime 77524493 := by
  refine lucas_prime 77524493 2 [(2,2), (3877,1), (4999,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3877 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4999 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_77564849 : Nat.Prime 77564849 := by
  refine lucas_prime 77564849 3 [(2,4), (1237,1), (3919,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1237 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3919 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_77838217 : Nat.Prime 77838217 := by
  refine lucas_prime 77838217 10 [(2,3), (3,1), (883,1), (3673,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 883 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3673 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_78153473 : Nat.Prime 78153473 := by
  refine lucas_prime 78153473 3 [(2,8), (37,2), (223,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 223 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_78202757 : Nat.Prime 78202757 := by
  refine lucas_prime 78202757 2 [(2,2), (37,2), (14281,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 14281 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_78232853 : Nat.Prime 78232853 := by
  refine lucas_prime 78232853 2 [(2,2), (2543,1), (7691,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2543 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7691 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_78423197 : Nat.Prime 78423197 := by
  refine lucas_prime 78423197 2 [(2,2), (2371,1), (8269,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2371 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8269 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_78777577 : Nat.Prime 78777577 := by
  refine lucas_prime 78777577 5 [(2,3), (3,3), (23,1), (101,1), (157,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 101 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 157 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_78826493 : Nat.Prime 78826493 := by
  refine lucas_prime 78826493 2 [(2,2), (1877,1), (10499,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1877 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 10499 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_78938417 : Nat.Prime 78938417 := by
  refine lucas_prime 78938417 3 [(2,4), (971,1), (5081,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 971 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5081 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_78943961 : Nat.Prime 78943961 := by
  refine lucas_prime 78943961 6 [(2,3), (5,1), (383,1), (5153,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 383 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5153 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_79085081 : Nat.Prime 79085081 := by
  refine lucas_prime 79085081 3 [(2,3), (5,1), (251,1), (7877,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 251 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7877 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_79256237 : Nat.Prime 79256237 := by
  refine lucas_prime 79256237 2 [(2,2), (2153,1), (9203,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2153 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 9203 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_79256273 : Nat.Prime 79256273 := by
  refine lucas_prime 79256273 3 [(2,4), (739,1), (6703,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 739 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6703 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_79467593 : Nat.Prime 79467593 := by
  refine lucas_prime 79467593 3 [(2,3), (2671,1), (3719,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2671 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3719 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_79468577 : Nat.Prime 79468577 := by
  refine lucas_prime 79468577 3 [(2,5), (11,1), (401,1), (563,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 401 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 563 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_79554173 : Nat.Prime 79554173 := by
  refine lucas_prime 79554173 2 [(2,2), (83,2), (2887,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 83 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2887 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_79607201 : Nat.Prime 79607201 := by
  refine lucas_prime 79607201 6 [(2,5), (5,2), (151,1), (659,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 151 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 659 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_80459273 : Nat.Prime 80459273 := by
  refine lucas_prime 80459273 3 [(2,3), (2069,1), (4861,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2069 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4861 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_80641889 : Nat.Prime 80641889 := by
  refine lucas_prime 80641889 3 [(2,5), (509,1), (4951,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 509 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4951 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_80885249 : Nat.Prime 80885249 := by
  refine lucas_prime 80885249 3 [(2,9), (239,1), (661,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 239 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 661 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_81337001 : Nat.Prime 81337001 := by
  refine lucas_prime 81337001 3 [(2,3), (5,3), (163,1), (499,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 163 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 499 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_81539873 : Nat.Prime 81539873 := by
  refine lucas_prime 81539873 3 [(2,5), (593,1), (4297,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 593 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4297 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_81807533 : Nat.Prime 81807533 := by
  refine lucas_prime 81807533 2 [(2,2), (1913,1), (10691,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1913 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 10691 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_82444937 : Nat.Prime 82444937 := by
  refine lucas_prime 82444937 3 [(2,3), (7,1), (373,1), (3947,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 373 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3947 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_82711229 : Nat.Prime 82711229 := by
  refine lucas_prime 82711229 2 [(2,2), (2143,1), (9649,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2143 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 9649 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_83053697 : Nat.Prime 83053697 := by
  refine lucas_prime 83053697 3 [(2,7), (11,1), (61,1), (967,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 61 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 967 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_83131277 : Nat.Prime 83131277 := by
  refine lucas_prime 83131277 2 [(2,2), (193,1), (257,1), (419,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 193 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 257 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 419 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_83244233 : Nat.Prime 83244233 := by
  refine lucas_prime 83244233 3 [(2,3), (2551,1), (4079,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2551 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4079 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_83380373 : Nat.Prime 83380373 := by
  refine lucas_prime 83380373 2 [(2,2), (3181,1), (6553,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3181 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6553 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_83633393 : Nat.Prime 83633393 := by
  refine lucas_prime 83633393 3 [(2,4), (1907,1), (2741,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1907 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2741 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_83698457 : Nat.Prime 83698457 := by
  refine lucas_prime 83698457 3 [(2,3), (2671,1), (3917,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2671 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3917 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_83885537 : Nat.Prime 83885537 := by
  refine lucas_prime 83885537 3 [(2,5), (7,1), (181,1), (2069,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 181 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2069 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_83950337 : Nat.Prime 83950337 := by
  refine lucas_prime 83950337 3 [(2,8), (37,1), (8863,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8863 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_84171797 : Nat.Prime 84171797 := by
  refine lucas_prime 84171797 2 [(2,2), (197,1), (223,1), (479,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 197 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 223 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 479 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_84291017 : Nat.Prime 84291017 := by
  refine lucas_prime 84291017 3 [(2,3), (941,1), (11197,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 941 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11197 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_84515357 : Nat.Prime 84515357 := by
  refine lucas_prime 84515357 2 [(2,2), (1867,1), (11317,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1867 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11317 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_84749849 : Nat.Prime 84749849 := by
  refine lucas_prime 84749849 3 [(2,3), (23,1), (359,1), (1283,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 359 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1283 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_84984437 : Nat.Prime 84984437 := by
  refine lucas_prime 84984437 2 [(2,2), (2687,1), (7907,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2687 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7907 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_85309409 : Nat.Prime 85309409 := by
  refine lucas_prime 85309409 3 [(2,5), (641,1), (4159,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 641 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4159 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_85452449 : Nat.Prime 85452449 := by
  refine lucas_prime 85452449 3 [(2,5), (251,1), (10639,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 251 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 10639 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_85570721 : Nat.Prime 85570721 := by
  refine lucas_prime 85570721 3 [(2,5), (5,1), (257,1), (2081,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 257 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2081 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_85782889 : Nat.Prime 85782889 := by
  refine lucas_prime 85782889 7 [(2,3), (3,7), (4903,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4903 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_85852049 : Nat.Prime 85852049 := by
  refine lucas_prime 85852049 3 [(2,4), (1217,1), (4409,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1217 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4409 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_86035073 : Nat.Prime 86035073 := by
  refine lucas_prime 86035073 3 [(2,7), (241,1), (2789,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 241 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2789 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_86163457 : Nat.Prime 86163457 := by
  refine lucas_prime 86163457 5 [(2,14), (3,1), (1753,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1753 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_86175689 : Nat.Prime 86175689 := by
  refine lucas_prime 86175689 3 [(2,3), (2029,1), (5309,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2029 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5309 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_86898569 : Nat.Prime 86898569 := by
  refine lucas_prime 86898569 3 [(2,3), (1621,1), (6701,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1621 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6701 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_87080153 : Nat.Prime 87080153 := by
  refine lucas_prime 87080153 3 [(2,3), (863,1), (12613,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 863 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 12613 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_87405401 : Nat.Prime 87405401 := by
  refine lucas_prime 87405401 6 [(2,3), (5,2), (101,1), (4327,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 101 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4327 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_87978929 : Nat.Prime 87978929 := by
  refine lucas_prime 87978929 3 [(2,4), (1637,1), (3359,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1637 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3359 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_88296449 : Nat.Prime 88296449 := by
  refine lucas_prime 88296449 3 [(2,10), (23,2), (163,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 163 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_88387001 : Nat.Prime 88387001 := by
  refine lucas_prime 88387001 3 [(2,3), (5,3), (13,2), (523,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 523 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_88416413 : Nat.Prime 88416413 := by
  refine lucas_prime 88416413 2 [(2,2), (7,1), (1777,2)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1777 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_88708889 : Nat.Prime 88708889 := by
  refine lucas_prime 88708889 3 [(2,3), (3313,1), (3347,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3313 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3347 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_88948001 : Nat.Prime 88948001 := by
  refine lucas_prime 88948001 3 [(2,5), (5,3), (37,1), (601,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 601 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_89193089 : Nat.Prime 89193089 := by
  refine lucas_prime 89193089 3 [(2,7), (37,2), (509,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 509 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_89294297 : Nat.Prime 89294297 := by
  refine lucas_prime 89294297 3 [(2,3), (7,1), (13,1), (173,1), (709,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 173 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 709 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_89404817 : Nat.Prime 89404817 := by
  refine lucas_prime 89404817 3 [(2,4), (1451,1), (3851,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1451 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3851 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_89563697 : Nat.Prime 89563697 := by
  refine lucas_prime 89563697 3 [(2,4), (2351,1), (2381,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2351 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2381 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_89666273 : Nat.Prime 89666273 := by
  refine lucas_prime 89666273 3 [(2,5), (257,1), (10903,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 257 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 10903 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_89851457 : Nat.Prime 89851457 := by
  refine lucas_prime 89851457 3 [(2,6), (19,2), (3889,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3889 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_89875001 : Nat.Prime 89875001 := by
  refine lucas_prime 89875001 3 [(2,3), (5,6), (719,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 719 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_89911313 : Nat.Prime 89911313 := by
  refine lucas_prime 89911313 3 [(2,4), (1667,1), (3371,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1667 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3371 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_89978753 : Nat.Prime 89978753 := by
  refine lucas_prime 89978753 3 [(2,7), (97,1), (7247,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 97 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7247 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_90155257 : Nat.Prime 90155257 := by
  refine lucas_prime 90155257 5 [(2,3), (3,1), (1049,1), (3581,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1049 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3581 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_90158561 : Nat.Prime 90158561 := by
  refine lucas_prime 90158561 3 [(2,5), (5,1), (163,1), (3457,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 163 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3457 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_90286073 : Nat.Prime 90286073 := by
  refine lucas_prime 90286073 3 [(2,3), (83,1), (227,1), (599,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 83 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 227 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 599 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_90573377 : Nat.Prime 90573377 := by
  refine lucas_prime 90573377 3 [(2,6), (269,1), (5261,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 269 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5261 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_90893273 : Nat.Prime 90893273 := by
  refine lucas_prime 90893273 3 [(2,3), (67,2), (2531,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 67 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2531 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_91001993 : Nat.Prime 91001993 := by
  refine lucas_prime 91001993 3 [(2,3), (3251,1), (3499,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3251 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3499 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_91068697 : Nat.Prime 91068697 := by
  refine lucas_prime 91068697 5 [(2,3), (3,2), (373,1), (3391,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 373 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3391 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_91283057 : Nat.Prime 91283057 := by
  refine lucas_prime 91283057 3 [(2,4), (41,1), (227,1), (613,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 41 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 227 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 613 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_91490977 : Nat.Prime 91490977 := by
  refine lucas_prime 91490977 5 [(2,5), (3,2), (491,1), (647,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 491 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 647 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_91564997 : Nat.Prime 91564997 := by
  refine lucas_prime 91564997 2 [(2,2), (4201,1), (5449,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4201 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5449 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_91758593 : Nat.Prime 91758593 := by
  refine lucas_prime 91758593 3 [(2,13), (23,1), (487,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 487 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_91932257 : Nat.Prime 91932257 := by
  refine lucas_prime 91932257 3 [(2,5), (13,1), (383,1), (577,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 383 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 577 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_92024249 : Nat.Prime 92024249 := by
  refine lucas_prime 92024249 3 [(2,3), (821,1), (14011,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 821 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 14011 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_92127617 : Nat.Prime 92127617 := by
  refine lucas_prime 92127617 3 [(2,7), (7,1), (229,1), (449,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 229 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 449 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_92230169 : Nat.Prime 92230169 := by
  refine lucas_prime 92230169 3 [(2,3), (17,1), (47,2), (307,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 47 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 307 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_92526089 : Nat.Prime 92526089 := by
  refine lucas_prime 92526089 3 [(2,3), (1109,1), (10429,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1109 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 10429 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_92558657 : Nat.Prime 92558657 := by
  refine lucas_prime 92558657 3 [(2,6), (449,1), (3221,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 449 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3221 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_92825297 : Nat.Prime 92825297 := by
  refine lucas_prime 92825297 3 [(2,4), (1381,1), (4201,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1381 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4201 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_93134417 : Nat.Prime 93134417 := by
  refine lucas_prime 93134417 3 [(2,4), (31,1), (179,1), (1049,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 179 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1049 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_93383369 : Nat.Prime 93383369 := by
  refine lucas_prime 93383369 3 [(2,3), (13,1), (419,1), (2143,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 419 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2143 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_93482657 : Nat.Prime 93482657 := by
  refine lucas_prime 93482657 3 [(2,5), (1229,1), (2377,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1229 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2377 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_94523777 : Nat.Prime 94523777 := by
  refine lucas_prime 94523777 3 [(2,7), (619,1), (1193,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 619 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1193 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_94592297 : Nat.Prime 94592297 := by
  refine lucas_prime 94592297 3 [(2,3), (2843,1), (4159,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2843 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4159 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_94942889 : Nat.Prime 94942889 := by
  refine lucas_prime 94942889 3 [(2,3), (37,2), (8669,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8669 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_95231453 : Nat.Prime 95231453 := by
  refine lucas_prime 95231453 2 [(2,2), (4597,1), (5179,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4597 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5179 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_95729897 : Nat.Prime 95729897 := by
  refine lucas_prime 95729897 3 [(2,3), (173,1), (263,2)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 173 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 263 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_96043433 : Nat.Prime 96043433 := by
  refine lucas_prime 96043433 3 [(2,3), (3187,1), (3767,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3187 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3767 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_96138577 : Nat.Prime 96138577 := by
  refine lucas_prime 96138577 5 [(2,4), (3,5), (79,1), (313,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 79 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 313 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_96222713 : Nat.Prime 96222713 := by
  refine lucas_prime 96222713 3 [(2,3), (1831,1), (6569,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1831 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6569 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_96236969 : Nat.Prime 96236969 := by
  refine lucas_prime 96236969 3 [(2,3), (23,1), (563,1), (929,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 563 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 929 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_96293489 : Nat.Prime 96293489 := by
  refine lucas_prime 96293489 3 [(2,4), (991,1), (6073,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 991 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6073 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_96348089 : Nat.Prime 96348089 := by
  refine lucas_prime 96348089 6 [(2,3), (19,1), (271,1), (2339,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 271 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2339 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_96524717 : Nat.Prime 96524717 := by
  refine lucas_prime 96524717 2 [(2,2), (3307,1), (7297,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3307 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7297 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_96527737 : Nat.Prime 96527737 := by
  refine lucas_prime 96527737 7 [(2,3), (3,2), (199,1), (6737,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 199 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6737 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_96540413 : Nat.Prime 96540413 := by
  refine lucas_prime 96540413 2 [(2,2), (3943,1), (6121,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3943 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6121 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_96860837 : Nat.Prime 96860837 := by
  refine lucas_prime 96860837 2 [(2,2), (89,1), (157,1), (1733,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 89 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 157 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1733 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_97145857 : Nat.Prime 97145857 := by
  refine lucas_prime 97145857 5 [(2,10), (3,2), (83,1), (127,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 83 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 127 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_97320449 : Nat.Prime 97320449 := by
  refine lucas_prime 97320449 3 [(2,9), (67,1), (2837,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 67 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2837 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_97522961 : Nat.Prime 97522961 := by
  refine lucas_prime 97522961 15 [(2,4), (5,1), (937,1), (1301,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 937 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1301 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_97680413 : Nat.Prime 97680413 := by
  refine lucas_prime 97680413 2 [(2,2), (131,2), (1423,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 131 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1423 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_97897337 : Nat.Prime 97897337 := by
  refine lucas_prime 97897337 3 [(2,3), (2503,1), (4889,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2503 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4889 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_97988249 : Nat.Prime 97988249 := by
  refine lucas_prime 97988249 3 [(2,3), (1193,1), (10267,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1193 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 10267 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_98105977 : Nat.Prime 98105977 := by
  refine lucas_prime 98105977 5 [(2,3), (3,2), (127,1), (10729,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 127 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 10729 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_98383133 : Nat.Prime 98383133 := by
  refine lucas_prime 98383133 2 [(2,2), (2557,1), (9619,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2557 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 9619 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_98670353 : Nat.Prime 98670353 := by
  refine lucas_prime 98670353 3 [(2,4), (11,1), (211,1), (2657,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 211 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2657 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_99051857 : Nat.Prime 99051857 := by
  refine lucas_prime 99051857 3 [(2,4), (631,1), (9811,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 631 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 9811 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_99143857 : Nat.Prime 99143857 := by
  refine lucas_prime 99143857 5 [(2,4), (3,2), (7,2), (14051,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 14051 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_99437873 : Nat.Prime 99437873 := by
  refine lucas_prime 99437873 3 [(2,4), (577,1), (10771,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 577 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 10771 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_99481373 : Nat.Prime 99481373 := by
  refine lucas_prime 99481373 2 [(2,2), (4889,1), (5087,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4889 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5087 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_99498233 : Nat.Prime 99498233 := by
  refine lucas_prime 99498233 3 [(2,3), (1567,1), (7937,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1567 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7937 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_99616217 : Nat.Prime 99616217 := by
  refine lucas_prime 99616217 3 [(2,3), (7,2), (199,1), (1277,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 199 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1277 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_99696209 : Nat.Prime 99696209 := by
  refine lucas_prime 99696209 3 [(2,4), (499,1), (12487,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 499 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 12487 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_99767777 : Nat.Prime 99767777 := by
  refine lucas_prime 99767777 3 [(2,5), (461,1), (6763,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 461 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6763 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_100199273 : Nat.Prime 100199273 := by
  refine lucas_prime 100199273 3 [(2,3), (101,1), (269,1), (461,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 101 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 269 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 461 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_100425629 : Nat.Prime 100425629 := by
  refine lucas_prime 100425629 2 [(2,2), (2609,1), (9623,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2609 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 9623 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_100680557 : Nat.Prime 100680557 := by
  refine lucas_prime 100680557 2 [(2,2), (71,1), (461,1), (769,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 71 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 461 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 769 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_101488169 : Nat.Prime 101488169 := by
  refine lucas_prime 101488169 3 [(2,3), (29,1), (293,1), (1493,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 293 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1493 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_101499157 : Nat.Prime 101499157 := by
  refine lucas_prime 101499157 2 [(2,2), (3,5), (11,2), (863,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 863 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_101585417 : Nat.Prime 101585417 := by
  refine lucas_prime 101585417 3 [(2,3), (1021,1), (12437,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1021 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 12437 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_101764217 : Nat.Prime 101764217 := by
  refine lucas_prime 101764217 3 [(2,3), (1489,1), (8543,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1489 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8543 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_101768633 : Nat.Prime 101768633 := by
  refine lucas_prime 101768633 3 [(2,3), (7,1), (1187,1), (1531,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1187 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1531 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_101903297 : Nat.Prime 101903297 := by
  refine lucas_prime 101903297 3 [(2,6), (11,2), (13159,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13159 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_101971097 : Nat.Prime 101971097 := by
  refine lucas_prime 101971097 3 [(2,3), (1619,1), (7873,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1619 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7873 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_102156877 : Nat.Prime 102156877 := by
  refine lucas_prime 102156877 5 [(2,2), (3,4), (17,2), (1091,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1091 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_102195953 : Nat.Prime 102195953 := by
  refine lucas_prime 102195953 3 [(2,4), (1187,1), (5381,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1187 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5381 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_102371197 : Nat.Prime 102371197 := by
  refine lucas_prime 102371197 5 [(2,2), (3,1), (53,2), (3037,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 53 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3037 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_102756113 : Nat.Prime 102756113 := by
  refine lucas_prime 102756113 3 [(2,4), (1439,1), (4463,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1439 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4463 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_102996833 : Nat.Prime 102996833 := by
  refine lucas_prime 102996833 3 [(2,5), (457,1), (7043,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 457 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7043 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_103021169 : Nat.Prime 103021169 := by
  refine lucas_prime 103021169 3 [(2,4), (1933,1), (3331,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1933 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3331 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_103250513 : Nat.Prime 103250513 := by
  refine lucas_prime 103250513 3 [(2,4), (1459,1), (4423,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1459 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4423 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_103254401 : Nat.Prime 103254401 := by
  refine lucas_prime 103254401 6 [(2,7), (5,2), (41,1), (787,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 41 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 787 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_103281457 : Nat.Prime 103281457 := by
  refine lucas_prime 103281457 5 [(2,4), (3,1), (1031,1), (2087,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1031 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2087 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_103306937 : Nat.Prime 103306937 := by
  refine lucas_prime 103306937 3 [(2,3), (1543,1), (8369,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1543 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8369 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_103710977 : Nat.Prime 103710977 := by
  refine lucas_prime 103710977 3 [(2,8), (41,2), (241,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 41 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 241 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_103717721 : Nat.Prime 103717721 := by
  refine lucas_prime 103717721 3 [(2,3), (5,1), (43,1), (47,1), (1283,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 43 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 47 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1283 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_103787129 : Nat.Prime 103787129 := by
  refine lucas_prime 103787129 3 [(2,3), (1451,1), (8941,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1451 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8941 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_103954849 : Nat.Prime 103954849 := by
  refine lucas_prime 103954849 7 [(2,5), (3,1), (23,3), (89,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 89 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_104032217 : Nat.Prime 104032217 := by
  refine lucas_prime 104032217 3 [(2,3), (53,1), (109,1), (2251,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 53 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 109 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2251 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_104047673 : Nat.Prime 104047673 := by
  refine lucas_prime 104047673 3 [(2,3), (1187,1), (10957,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1187 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 10957 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_104130497 : Nat.Prime 104130497 := by
  refine lucas_prime 104130497 3 [(2,6), (233,1), (6983,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 233 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6983 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_104318177 : Nat.Prime 104318177 := by
  refine lucas_prime 104318177 3 [(2,5), (503,1), (6481,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 503 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6481 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_104554433 : Nat.Prime 104554433 := by
  refine lucas_prime 104554433 3 [(2,6), (1129,1), (1447,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1129 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1447 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_104645477 : Nat.Prime 104645477 := by
  refine lucas_prime 104645477 2 [(2,2), (13,2), (283,1), (547,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 283 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 547 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_104715617 : Nat.Prime 104715617 := by
  refine lucas_prime 104715617 3 [(2,5), (1637,1), (1999,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1637 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1999 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_104829953 : Nat.Prime 104829953 := by
  refine lucas_prime 104829953 3 [(2,10), (23,1), (4451,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4451 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_105010993 : Nat.Prime 105010993 := by
  refine lucas_prime 105010993 5 [(2,4), (3,7), (3001,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3001 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_105058609 : Nat.Prime 105058609 := by
  refine lucas_prime 105058609 7 [(2,4), (3,1), (521,1), (4201,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 521 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4201 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_105495041 : Nat.Prime 105495041 := by
  refine lucas_prime 105495041 3 [(2,9), (5,1), (7,2), (29,2)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_105586697 : Nat.Prime 105586697 := by
  refine lucas_prime 105586697 3 [(2,3), (1753,1), (7529,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1753 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7529 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_106153409 : Nat.Prime 106153409 := by
  refine lucas_prime 106153409 3 [(2,6), (229,1), (7243,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 229 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7243 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_106969673 : Nat.Prime 106969673 := by
  refine lucas_prime 106969673 3 [(2,3), (2137,1), (6257,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2137 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6257 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_107084801 : Nat.Prime 107084801 := by
  refine lucas_prime 107084801 3 [(2,10), (5,2), (47,1), (89,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 47 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 89 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_107210297 : Nat.Prime 107210297 := by
  refine lucas_prime 107210297 3 [(2,3), (17,1), (241,1), (3271,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 241 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3271 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_107525513 : Nat.Prime 107525513 := by
  refine lucas_prime 107525513 3 [(2,3), (2309,1), (5821,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2309 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5821 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_107648537 : Nat.Prime 107648537 := by
  refine lucas_prime 107648537 3 [(2,3), (1609,1), (8363,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1609 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8363 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_107734961 : Nat.Prime 107734961 := by
  refine lucas_prime 107734961 3 [(2,4), (5,1), (719,1), (1873,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 719 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1873 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_107810113 : Nat.Prime 107810113 := by
  refine lucas_prime 107810113 5 [(2,6), (3,1), (487,1), (1153,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 487 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1153 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_108443693 : Nat.Prime 108443693 := by
  refine lucas_prime 108443693 2 [(2,2), (7,1), (1523,1), (2543,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1523 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2543 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_108606497 : Nat.Prime 108606497 := by
  refine lucas_prime 108606497 3 [(2,5), (83,1), (103,1), (397,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 83 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 103 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 397 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_108888457 : Nat.Prime 108888457 := by
  refine lucas_prime 108888457 5 [(2,3), (3,1), (41,2), (2699,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 41 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2699 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_109140049 : Nat.Prime 109140049 := by
  refine lucas_prime 109140049 13 [(2,4), (3,7), (3119,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3119 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_109928921 : Nat.Prime 109928921 := by
  refine lucas_prime 109928921 3 [(2,3), (5,1), (571,1), (4813,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 571 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4813 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_109944833 : Nat.Prime 109944833 := by
  refine lucas_prime 109944833 3 [(2,13), (13421,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13421 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_110066273 : Nat.Prime 110066273 := by
  refine lucas_prime 110066273 3 [(2,5), (419,1), (8209,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 419 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8209 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_110229101 : Nat.Prime 110229101 := by
  refine lucas_prime 110229101 3 [(2,2), (5,2), (47,2), (499,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 47 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 499 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_110614397 : Nat.Prime 110614397 := by
  refine lucas_prime 110614397 2 [(2,2), (3187,1), (8677,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3187 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8677 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_110681513 : Nat.Prime 110681513 := by
  refine lucas_prime 110681513 3 [(2,3), (1979,1), (6991,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1979 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6991 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_110869337 : Nat.Prime 110869337 := by
  refine lucas_prime 110869337 3 [(2,3), (2917,1), (4751,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2917 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4751 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_110901977 : Nat.Prime 110901977 := by
  refine lucas_prime 110901977 3 [(2,3), (1367,1), (10141,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1367 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 10141 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_110991773 : Nat.Prime 110991773 := by
  refine lucas_prime 110991773 2 [(2,2), (43,3), (349,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 43 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 349 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_111651377 : Nat.Prime 111651377 := by
  refine lucas_prime 111651377 3 [(2,4), (17,1), (601,1), (683,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 601 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 683 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_111781673 : Nat.Prime 111781673 := by
  refine lucas_prime 111781673 3 [(2,3), (2111,1), (6619,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2111 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6619 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_111946169 : Nat.Prime 111946169 := by
  refine lucas_prime 111946169 3 [(2,3), (103,2), (1319,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 103 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1319 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_111947657 : Nat.Prime 111947657 := by
  refine lucas_prime 111947657 3 [(2,3), (29,1), (499,1), (967,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 499 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 967 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_112338497 : Nat.Prime 112338497 := by
  refine lucas_prime 112338497 3 [(2,6), (383,1), (4583,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 383 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4583 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_112573793 : Nat.Prime 112573793 := by
  refine lucas_prime 112573793 3 [(2,5), (61,1), (101,1), (571,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 61 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 101 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 571 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_113088329 : Nat.Prime 113088329 := by
  refine lucas_prime 113088329 3 [(2,3), (1031,1), (13711,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1031 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13711 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_113148577 : Nat.Prime 113148577 := by
  refine lucas_prime 113148577 7 [(2,5), (3,5), (14551,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 14551 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_113397617 : Nat.Prime 113397617 := by
  refine lucas_prime 113397617 3 [(2,4), (17,1), (73,1), (5711,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 73 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5711 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_113553773 : Nat.Prime 113553773 := by
  refine lucas_prime 113553773 2 [(2,2), (53,1), (229,1), (2339,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 53 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 229 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2339 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_114269777 : Nat.Prime 114269777 := by
  refine lucas_prime 114269777 3 [(2,4), (653,1), (10937,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 653 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 10937 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_114386729 : Nat.Prime 114386729 := by
  refine lucas_prime 114386729 3 [(2,3), (23,2), (151,1), (179,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 151 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 179 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_115106633 : Nat.Prime 115106633 := by
  refine lucas_prime 115106633 3 [(2,3), (991,1), (14519,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 991 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 14519 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_115225001 : Nat.Prime 115225001 := by
  refine lucas_prime 115225001 6 [(2,3), (5,5), (11,1), (419,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 419 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_115316717 : Nat.Prime 115316717 := by
  refine lucas_prime 115316717 2 [(2,2), (37,1), (389,1), (2003,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 389 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2003 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_115359137 : Nat.Prime 115359137 := by
  refine lucas_prime 115359137 3 [(2,5), (607,1), (5939,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 607 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5939 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_115434113 : Nat.Prime 115434113 := by
  refine lucas_prime 115434113 3 [(2,7), (101,1), (8929,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 101 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8929 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_115788161 : Nat.Prime 115788161 := by
  refine lucas_prime 115788161 3 [(2,7), (5,1), (227,1), (797,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 227 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 797 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_116017633 : Nat.Prime 116017633 := by
  refine lucas_prime 116017633 10 [(2,5), (3,2), (29,2), (479,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 479 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_116257937 : Nat.Prime 116257937 := by
  refine lucas_prime 116257937 3 [(2,4), (31,2), (7561,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7561 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_116539433 : Nat.Prime 116539433 := by
  refine lucas_prime 116539433 3 [(2,3), (2293,1), (6353,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2293 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6353 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_116815289 : Nat.Prime 116815289 := by
  refine lucas_prime 116815289 3 [(2,3), (2377,1), (6143,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2377 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6143 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_117174817 : Nat.Prime 117174817 := by
  refine lucas_prime 117174817 13 [(2,5), (3,3), (11,1), (12329,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 12329 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_117179753 : Nat.Prime 117179753 := by
  refine lucas_prime 117179753 3 [(2,3), (31,1), (79,1), (5981,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 79 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5981 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_117458417 : Nat.Prime 117458417 := by
  refine lucas_prime 117458417 3 [(2,4), (1153,1), (6367,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1153 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6367 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_117487277 : Nat.Prime 117487277 := by
  refine lucas_prime 117487277 2 [(2,2), (4729,1), (6211,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4729 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6211 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_117623057 : Nat.Prime 117623057 := by
  refine lucas_prime 117623057 3 [(2,4), (67,1), (113,1), (971,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 67 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 113 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 971 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_117819293 : Nat.Prime 117819293 := by
  refine lucas_prime 117819293 2 [(2,2), (3301,1), (8923,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3301 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8923 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_117867713 : Nat.Prime 117867713 := by
  refine lucas_prime 117867713 3 [(2,6), (397,1), (4639,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 397 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4639 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_117881177 : Nat.Prime 117881177 := by
  refine lucas_prime 117881177 3 [(2,3), (7,1), (709,1), (2969,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 709 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2969 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_118471049 : Nat.Prime 118471049 := by
  refine lucas_prime 118471049 3 [(2,3), (2531,1), (5851,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2531 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5851 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_119117497 : Nat.Prime 119117497 := by
  refine lucas_prime 119117497 10 [(2,3), (3,1), (727,1), (6827,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 727 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6827 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_119208737 : Nat.Prime 119208737 := by
  refine lucas_prime 119208737 3 [(2,5), (19,1), (89,1), (2203,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 89 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2203 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_119381257 : Nat.Prime 119381257 := by
  refine lucas_prime 119381257 5 [(2,3), (3,3), (19,2), (1531,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1531 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_119425433 : Nat.Prime 119425433 := by
  refine lucas_prime 119425433 3 [(2,3), (7,1), (239,1), (8923,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 239 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8923 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_119504897 : Nat.Prime 119504897 := by
  refine lucas_prime 119504897 3 [(2,15), (7,1), (521,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 521 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_119517473 : Nat.Prime 119517473 := by
  refine lucas_prime 119517473 3 [(2,5), (577,1), (6473,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 577 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6473 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_119661977 : Nat.Prime 119661977 := by
  refine lucas_prime 119661977 3 [(2,3), (7,1), (1117,1), (1913,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1117 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1913 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_120031097 : Nat.Prime 120031097 := by
  refine lucas_prime 120031097 3 [(2,3), (89,1), (263,1), (641,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 89 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 263 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 641 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_120530633 : Nat.Prime 120530633 := by
  refine lucas_prime 120530633 3 [(2,3), (61,2), (4049,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 61 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4049 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_120573977 : Nat.Prime 120573977 := by
  refine lucas_prime 120573977 3 [(2,3), (1973,1), (7639,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1973 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7639 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_120697793 : Nat.Prime 120697793 := by
  refine lucas_prime 120697793 3 [(2,6), (401,1), (4703,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 401 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4703 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_121626413 : Nat.Prime 121626413 := by
  refine lucas_prime 121626413 2 [(2,2), (47,1), (199,1), (3251,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 47 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 199 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3251 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_121661993 : Nat.Prime 121661993 := by
  refine lucas_prime 121661993 3 [(2,3), (1699,1), (8951,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1699 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8951 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_121752461 : Nat.Prime 121752461 := by
  refine lucas_prime 121752461 3 [(2,2), (5,1), (97,2), (647,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 97 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 647 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_121983809 : Nat.Prime 121983809 := by
  refine lucas_prime 121983809 3 [(2,6), (397,1), (4801,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 397 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4801 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_122037809 : Nat.Prime 122037809 := by
  refine lucas_prime 122037809 3 [(2,4), (577,1), (13219,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 577 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13219 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_122095433 : Nat.Prime 122095433 := by
  refine lucas_prime 122095433 3 [(2,3), (2539,1), (6011,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2539 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6011 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_122544673 : Nat.Prime 122544673 := by
  refine lucas_prime 122544673 7 [(2,5), (3,1), (449,1), (2843,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 449 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2843 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_122946497 : Nat.Prime 122946497 := by
  refine lucas_prime 122946497 3 [(2,6), (31,2), (1999,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1999 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_123030653 : Nat.Prime 123030653 := by
  refine lucas_prime 123030653 2 [(2,2), (2129,1), (14447,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2129 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 14447 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_123147617 : Nat.Prime 123147617 := by
  refine lucas_prime 123147617 3 [(2,5), (1619,1), (2377,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1619 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2377 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_123153533 : Nat.Prime 123153533 := by
  refine lucas_prime 123153533 2 [(2,2), (59,1), (631,1), (827,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 59 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 631 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 827 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_123227789 : Nat.Prime 123227789 := by
  refine lucas_prime 123227789 2 [(2,2), (3911,1), (7877,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3911 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7877 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_123377729 : Nat.Prime 123377729 := by
  refine lucas_prime 123377729 3 [(2,6), (557,1), (3461,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 557 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3461 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_123404033 : Nat.Prime 123404033 := by
  refine lucas_prime 123404033 3 [(2,8), (179,1), (2693,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 179 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2693 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_123477437 : Nat.Prime 123477437 := by
  refine lucas_prime 123477437 2 [(2,2), (37,1), (881,1), (947,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 881 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 947 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_123987401 : Nat.Prime 123987401 := by
  refine lucas_prime 123987401 3 [(2,3), (5,2), (227,1), (2731,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 227 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2731 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_124504217 : Nat.Prime 124504217 := by
  refine lucas_prime 124504217 3 [(2,3), (1907,1), (8161,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1907 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8161 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_124532777 : Nat.Prime 124532777 := by
  refine lucas_prime 124532777 3 [(2,3), (1823,1), (8539,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1823 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8539 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_124679657 : Nat.Prime 124679657 := by
  refine lucas_prime 124679657 3 [(2,3), (3361,1), (4637,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3361 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4637 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_124791497 : Nat.Prime 124791497 := by
  refine lucas_prime 124791497 3 [(2,3), (83,1), (163,1), (1153,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 83 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 163 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1153 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_124925429 : Nat.Prime 124925429 := by
  refine lucas_prime 124925429 2 [(2,2), (4273,1), (7309,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4273 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7309 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_125367713 : Nat.Prime 125367713 := by
  refine lucas_prime 125367713 3 [(2,5), (479,1), (8179,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 479 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8179 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_125584409 : Nat.Prime 125584409 := by
  refine lucas_prime 125584409 3 [(2,3), (1439,1), (10909,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1439 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 10909 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_125765177 : Nat.Prime 125765177 := by
  refine lucas_prime 125765177 3 [(2,3), (2399,1), (6553,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2399 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6553 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_126520253 : Nat.Prime 126520253 := by
  refine lucas_prime 126520253 2 [(2,2), (3019,1), (10477,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3019 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 10477 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_126978113 : Nat.Prime 126978113 := by
  refine lucas_prime 126978113 3 [(2,6), (211,1), (9403,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 211 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 9403 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_127159289 : Nat.Prime 127159289 := by
  refine lucas_prime 127159289 3 [(2,3), (1831,1), (8681,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1831 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8681 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_127265753 : Nat.Prime 127265753 := by
  refine lucas_prime 127265753 3 [(2,3), (3881,1), (4099,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3881 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4099 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_128512313 : Nat.Prime 128512313 := by
  refine lucas_prime 128512313 3 [(2,3), (4003,1), (4013,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4003 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4013 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_128670473 : Nat.Prime 128670473 := by
  refine lucas_prime 128670473 5 [(2,3), (7,2), (61,1), (5381,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 61 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5381 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_128979857 : Nat.Prime 128979857 := by
  refine lucas_prime 128979857 3 [(2,4), (787,1), (10243,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 787 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 10243 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_129150937 : Nat.Prime 129150937 := by
  refine lucas_prime 129150937 10 [(2,3), (3,4), (241,1), (827,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 241 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 827 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_129222889 : Nat.Prime 129222889 := by
  refine lucas_prime 129222889 7 [(2,3), (3,1), (61,2), (1447,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 61 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1447 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_129486593 : Nat.Prime 129486593 := by
  refine lucas_prime 129486593 3 [(2,8), (59,1), (8573,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 59 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8573 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_129579413 : Nat.Prime 129579413 := by
  refine lucas_prime 129579413 2 [(2,2), (3701,1), (8753,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3701 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8753 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_129612577 : Nat.Prime 129612577 := by
  refine lucas_prime 129612577 5 [(2,5), (3,1), (1033,1), (1307,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1033 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1307 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_130210937 : Nat.Prime 130210937 := by
  refine lucas_prime 130210937 3 [(2,3), (2477,1), (6571,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2477 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6571 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_130277633 : Nat.Prime 130277633 := by
  refine lucas_prime 130277633 3 [(2,8), (179,1), (2843,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 179 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2843 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_130300433 : Nat.Prime 130300433 := by
  refine lucas_prime 130300433 3 [(2,4), (971,1), (8387,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 971 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8387 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_130445921 : Nat.Prime 130445921 := by
  refine lucas_prime 130445921 3 [(2,5), (5,1), (11,1), (137,1), (541,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 137 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 541 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_130808333 : Nat.Prime 130808333 := by
  refine lucas_prime 130808333 2 [(2,2), (47,1), (83,2), (101,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 47 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 83 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 101 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_130891357 : Nat.Prime 130891357 := by
  refine lucas_prime 130891357 5 [(2,2), (3,3), (757,1), (1601,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 757 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1601 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_131238209 : Nat.Prime 131238209 := by
  refine lucas_prime 131238209 3 [(2,6), (467,1), (4391,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 467 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4391 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_131511113 : Nat.Prime 131511113 := by
  refine lucas_prime 131511113 3 [(2,3), (1117,1), (14717,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1117 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 14717 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_131979521 : Nat.Prime 131979521 := by
  refine lucas_prime 131979521 3 [(2,8), (5,1), (23,1), (4483,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4483 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_132184373 : Nat.Prime 132184373 := by
  refine lucas_prime 132184373 2 [(2,2), (31,1), (827,1), (1289,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 827 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1289 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_132455377 : Nat.Prime 132455377 := by
  refine lucas_prime 132455377 5 [(2,4), (3,2), (587,1), (1567,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 587 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1567 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_132761017 : Nat.Prime 132761017 := by
  refine lucas_prime 132761017 5 [(2,3), (3,2), (761,1), (2423,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 761 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2423 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_132900697 : Nat.Prime 132900697 := by
  refine lucas_prime 132900697 5 [(2,3), (3,3), (17,2), (2129,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2129 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_133042537 : Nat.Prime 133042537 := by
  refine lucas_prime 133042537 5 [(2,3), (3,2), (11,1), (173,1), (971,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 173 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 971 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_133129793 : Nat.Prime 133129793 := by
  refine lucas_prime 133129793 3 [(2,6), (571,1), (3643,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 571 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3643 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_133344917 : Nat.Prime 133344917 := by
  refine lucas_prime 133344917 2 [(2,2), (4789,1), (6961,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4789 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6961 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_133427201 : Nat.Prime 133427201 := by
  refine lucas_prime 133427201 3 [(2,12), (5,2), (1303,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1303 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_133609013 : Nat.Prime 133609013 := by
  refine lucas_prime 133609013 2 [(2,2), (3541,1), (9433,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3541 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 9433 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_134069297 : Nat.Prime 134069297 := by
  refine lucas_prime 134069297 3 [(2,4), (31,1), (137,1), (1973,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 137 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1973 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_134166017 : Nat.Prime 134166017 := by
  refine lucas_prime 134166017 3 [(2,9), (31,1), (79,1), (107,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 79 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 107 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_134258141 : Nat.Prime 134258141 := by
  refine lucas_prime 134258141 2 [(2,2), (5,1), (983,1), (6829,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 983 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6829 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_134301473 : Nat.Prime 134301473 := by
  refine lucas_prime 134301473 3 [(2,5), (389,1), (10789,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 389 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 10789 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_134500733 : Nat.Prime 134500733 := by
  refine lucas_prime 134500733 2 [(2,2), (43,1), (757,1), (1033,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 43 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 757 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1033 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_135748889 : Nat.Prime 135748889 := by
  refine lucas_prime 135748889 3 [(2,3), (11,1), (883,1), (1747,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 883 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1747 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_136116217 : Nat.Prime 136116217 := by
  refine lucas_prime 136116217 5 [(2,3), (3,2), (883,1), (2141,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 883 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2141 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_136472873 : Nat.Prime 136472873 := by
  refine lucas_prime 136472873 3 [(2,3), (17,1), (37,2), (733,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 733 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_136586393 : Nat.Prime 136586393 := by
  refine lucas_prime 136586393 3 [(2,3), (71,1), (191,1), (1259,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 71 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 191 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1259 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_136755929 : Nat.Prime 136755929 := by
  refine lucas_prime 136755929 3 [(2,3), (1471,1), (11621,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1471 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11621 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_137263417 : Nat.Prime 137263417 := by
  refine lucas_prime 137263417 5 [(2,3), (3,1), (727,1), (7867,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 727 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7867 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_137457977 : Nat.Prime 137457977 := by
  refine lucas_prime 137457977 3 [(2,3), (1321,1), (13007,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1321 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13007 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_138357641 : Nat.Prime 138357641 := by
  refine lucas_prime 138357641 3 [(2,3), (5,1), (653,1), (5297,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 653 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5297 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_138576833 : Nat.Prime 138576833 := by
  refine lucas_prime 138576833 3 [(2,6), (1433,1), (1511,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1433 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1511 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_138816677 : Nat.Prime 138816677 := by
  refine lucas_prime 138816677 2 [(2,2), (2777,1), (12497,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2777 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 12497 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_138973529 : Nat.Prime 138973529 := by
  refine lucas_prime 138973529 3 [(2,3), (2719,1), (6389,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2719 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6389 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_139004317 : Nat.Prime 139004317 := by
  refine lucas_prime 139004317 5 [(2,2), (3,3), (11,3), (967,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 967 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_139016513 : Nat.Prime 139016513 := by
  refine lucas_prime 139016513 3 [(2,6), (241,1), (9013,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 241 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 9013 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_139049357 : Nat.Prime 139049357 := by
  refine lucas_prime 139049357 2 [(2,2), (2389,1), (14551,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2389 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 14551 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_139152317 : Nat.Prime 139152317 := by
  refine lucas_prime 139152317 2 [(2,2), (4289,1), (8111,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4289 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8111 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_139263617 : Nat.Prime 139263617 := by
  refine lucas_prime 139263617 5 [(2,7), (19,1), (173,1), (331,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 173 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 331 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_139635557 : Nat.Prime 139635557 := by
  refine lucas_prime 139635557 2 [(2,2), (5393,1), (6473,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5393 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6473 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_139948553 : Nat.Prime 139948553 := by
  refine lucas_prime 139948553 3 [(2,3), (1171,1), (14939,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1171 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 14939 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_139984337 : Nat.Prime 139984337 := by
  refine lucas_prime 139984337 3 [(2,4), (739,1), (11839,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 739 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11839 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_140274857 : Nat.Prime 140274857 := by
  refine lucas_prime 140274857 3 [(2,3), (29,1), (373,1), (1621,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 373 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1621 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_140346821 : Nat.Prime 140346821 := by
  refine lucas_prime 140346821 2 [(2,2), (5,1), (2477,1), (2833,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2477 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2833 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_141553793 : Nat.Prime 141553793 := by
  refine lucas_prime 141553793 3 [(2,7), (347,1), (3187,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 347 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3187 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_141580169 : Nat.Prime 141580169 := by
  refine lucas_prime 141580169 3 [(2,3), (47,1), (193,1), (1951,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 47 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 193 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1951 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_141693257 : Nat.Prime 141693257 := by
  refine lucas_prime 141693257 3 [(2,3), (43,1), (277,1), (1487,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 43 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 277 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1487 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_141793649 : Nat.Prime 141793649 := by
  refine lucas_prime 141793649 3 [(2,4), (1949,1), (4547,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1949 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4547 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_142194029 : Nat.Prime 142194029 := by
  refine lucas_prime 142194029 2 [(2,2), (163,1), (467,2)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 163 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 467 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_142464929 : Nat.Prime 142464929 := by
  refine lucas_prime 142464929 3 [(2,5), (1759,1), (2531,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1759 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2531 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_142539977 : Nat.Prime 142539977 := by
  refine lucas_prime 142539977 3 [(2,3), (19,1), (349,1), (2687,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 349 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2687 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_142729289 : Nat.Prime 142729289 := by
  refine lucas_prime 142729289 3 [(2,3), (13,2), (229,1), (461,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 229 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 461 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_142754093 : Nat.Prime 142754093 := by
  refine lucas_prime 142754093 2 [(2,2), (13,1), (443,1), (6197,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 443 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6197 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_142878077 : Nat.Prime 142878077 := by
  refine lucas_prime 142878077 2 [(2,2), (11,1), (997,1), (3257,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 997 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3257 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_142925837 : Nat.Prime 142925837 := by
  refine lucas_prime 142925837 2 [(2,2), (41,1), (457,1), (1907,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 41 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 457 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1907 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_143129969 : Nat.Prime 143129969 := by
  refine lucas_prime 143129969 3 [(2,4), (139,2), (463,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 139 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 463 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_143361077 : Nat.Prime 143361077 := by
  refine lucas_prime 143361077 2 [(2,2), (4787,1), (7487,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4787 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7487 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_143648237 : Nat.Prime 143648237 := by
  refine lucas_prime 143648237 2 [(2,2), (3109,1), (11551,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3109 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11551 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_144153953 : Nat.Prime 144153953 := by
  refine lucas_prime 144153953 3 [(2,5), (1013,1), (4447,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1013 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4447 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_144298961 : Nat.Prime 144298961 := by
  refine lucas_prime 144298961 3 [(2,4), (5,1), (13,3), (821,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 821 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_144985697 : Nat.Prime 144985697 := by
  refine lucas_prime 144985697 3 [(2,5), (109,1), (197,1), (211,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 109 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 197 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 211 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_145161697 : Nat.Prime 145161697 := by
  refine lucas_prime 145161697 5 [(2,5), (3,1), (1021,1), (1481,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1021 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1481 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_145442057 : Nat.Prime 145442057 := by
  refine lucas_prime 145442057 3 [(2,3), (61,1), (491,1), (607,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 61 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 491 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 607 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_145684289 : Nat.Prime 145684289 := by
  refine lucas_prime 145684289 3 [(2,6), (17,1), (293,1), (457,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 293 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 457 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_146143409 : Nat.Prime 146143409 := by
  refine lucas_prime 146143409 3 [(2,4), (2729,1), (3347,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2729 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3347 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_146370233 : Nat.Prime 146370233 := by
  refine lucas_prime 146370233 3 [(2,3), (61,1), (307,1), (977,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 61 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 307 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 977 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_146692157 : Nat.Prime 146692157 := by
  refine lucas_prime 146692157 3 [(2,2), (13,1), (269,1), (10487,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 269 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 10487 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_146848673 : Nat.Prime 146848673 := by
  refine lucas_prime 146848673 3 [(2,5), (1201,1), (3821,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1201 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3821 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_146979257 : Nat.Prime 146979257 := by
  refine lucas_prime 146979257 3 [(2,3), (61,1), (349,1), (863,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 61 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 349 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 863 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_147118793 : Nat.Prime 147118793 := by
  refine lucas_prime 147118793 3 [(2,3), (4093,1), (4493,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4093 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4493 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_147229133 : Nat.Prime 147229133 := by
  refine lucas_prime 147229133 2 [(2,2), (197,1), (257,1), (727,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 197 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 257 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 727 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_147488681 : Nat.Prime 147488681 := by
  refine lucas_prime 147488681 11 [(2,3), (5,1), (1117,1), (3301,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1117 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3301 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_147554921 : Nat.Prime 147554921 := by
  refine lucas_prime 147554921 3 [(2,3), (5,1), (1021,1), (3613,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1021 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3613 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_147558353 : Nat.Prime 147558353 := by
  refine lucas_prime 147558353 3 [(2,4), (2039,1), (4523,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2039 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4523 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_148003433 : Nat.Prime 148003433 := by
  refine lucas_prime 148003433 3 [(2,3), (2027,1), (9127,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2027 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 9127 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_148932713 : Nat.Prime 148932713 := by
  refine lucas_prime 148932713 3 [(2,3), (157,1), (283,1), (419,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 157 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 283 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 419 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_148935797 : Nat.Prime 148935797 := by
  refine lucas_prime 148935797 2 [(2,2), (5419,1), (6871,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5419 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6871 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_149730769 : Nat.Prime 149730769 := by
  refine lucas_prime 149730769 7 [(2,4), (3,7), (11,1), (389,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 389 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_149817457 : Nat.Prime 149817457 := by
  refine lucas_prime 149817457 5 [(2,4), (3,2), (1019,1), (1021,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1019 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1021 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_150002081 : Nat.Prime 150002081 := by
  refine lucas_prime 150002081 3 [(2,5), (5,1), (877,1), (1069,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 877 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1069 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_150503033 : Nat.Prime 150503033 := by
  refine lucas_prime 150503033 3 [(2,3), (1327,1), (14177,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1327 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 14177 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_150528377 : Nat.Prime 150528377 := by
  refine lucas_prime 150528377 3 [(2,3), (23,1), (199,1), (4111,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 199 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4111 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_150720617 : Nat.Prime 150720617 := by
  refine lucas_prime 150720617 3 [(2,3), (19,1), (761,1), (1303,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 761 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1303 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_151702877 : Nat.Prime 151702877 := by
  refine lucas_prime 151702877 2 [(2,2), (13,1), (463,1), (6301,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 463 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6301 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_152450009 : Nat.Prime 152450009 := by
  refine lucas_prime 152450009 3 [(2,3), (4099,1), (4649,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4099 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4649 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_152576561 : Nat.Prime 152576561 := by
  refine lucas_prime 152576561 13 [(2,4), (5,1), (1151,1), (1657,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1151 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1657 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_152596273 : Nat.Prime 152596273 := by
  refine lucas_prime 152596273 5 [(2,4), (3,1), (1783,2)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1783 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_152992601 : Nat.Prime 152992601 := by
  refine lucas_prime 152992601 3 [(2,3), (5,2), (479,1), (1597,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 479 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1597 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_154060337 : Nat.Prime 154060337 := by
  refine lucas_prime 154060337 3 [(2,4), (67,1), (137,1), (1049,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 67 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 137 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1049 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_154203233 : Nat.Prime 154203233 := by
  refine lucas_prime 154203233 3 [(2,5), (1019,1), (4729,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1019 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4729 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_154226273 : Nat.Prime 154226273 := by
  refine lucas_prime 154226273 3 [(2,5), (1289,1), (3739,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1289 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3739 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_154311713 : Nat.Prime 154311713 := by
  refine lucas_prime 154311713 3 [(2,5), (131,2), (281,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 131 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 281 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_154486049 : Nat.Prime 154486049 := by
  refine lucas_prime 154486049 3 [(2,5), (1663,1), (2903,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1663 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2903 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_154791089 : Nat.Prime 154791089 := by
  refine lucas_prime 154791089 3 [(2,4), (1097,1), (8819,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1097 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8819 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_155407613 : Nat.Prime 155407613 := by
  refine lucas_prime 155407613 2 [(2,2), (19,2), (281,1), (383,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 281 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 383 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_155437057 : Nat.Prime 155437057 := by
  refine lucas_prime 155437057 5 [(2,11), (3,4), (937,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 937 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_155759897 : Nat.Prime 155759897 := by
  refine lucas_prime 155759897 3 [(2,3), (103,1), (421,1), (449,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 103 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 421 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 449 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_156162761 : Nat.Prime 156162761 := by
  refine lucas_prime 156162761 3 [(2,3), (5,1), (13,3), (1777,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1777 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_156328577 : Nat.Prime 156328577 := by
  refine lucas_prime 156328577 3 [(2,7), (179,1), (6823,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 179 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6823 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_156391649 : Nat.Prime 156391649 := by
  refine lucas_prime 156391649 6 [(2,5), (7,1), (241,1), (2897,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 241 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2897 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_156612917 : Nat.Prime 156612917 := by
  refine lucas_prime 156612917 2 [(2,2), (5147,1), (7607,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5147 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7607 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_156784241 : Nat.Prime 156784241 := by
  refine lucas_prime 156784241 3 [(2,4), (5,1), (59,2), (563,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 59 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 563 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_156856577 : Nat.Prime 156856577 := by
  refine lucas_prime 156856577 3 [(2,8), (199,1), (3079,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 199 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3079 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_157116769 : Nat.Prime 157116769 := by
  refine lucas_prime 157116769 7 [(2,5), (3,1), (827,1), (1979,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 827 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1979 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_157276937 : Nat.Prime 157276937 := by
  refine lucas_prime 157276937 3 [(2,3), (37,1), (719,1), (739,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 719 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 739 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_157303297 : Nat.Prime 157303297 := by
  refine lucas_prime 157303297 5 [(2,9), (3,4), (3793,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3793 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_157979777 : Nat.Prime 157979777 := by
  refine lucas_prime 157979777 3 [(2,7), (17,1), (79,1), (919,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 79 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 919 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_158003777 : Nat.Prime 158003777 := by
  refine lucas_prime 158003777 5 [(2,6), (7,1), (31,2), (367,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 367 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_158069657 : Nat.Prime 158069657 := by
  refine lucas_prime 158069657 3 [(2,3), (2203,1), (8969,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2203 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8969 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_158401721 : Nat.Prime 158401721 := by
  refine lucas_prime 158401721 3 [(2,3), (5,1), (1783,1), (2221,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1783 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2221 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_159038921 : Nat.Prime 159038921 := by
  refine lucas_prime 159038921 3 [(2,3), (5,1), (1223,1), (3251,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1223 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3251 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_159233273 : Nat.Prime 159233273 := by
  refine lucas_prime 159233273 3 [(2,3), (11,1), (67,1), (113,1), (239,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 67 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 113 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 239 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_159236969 : Nat.Prime 159236969 := by
  refine lucas_prime 159236969 3 [(2,3), (11,2), (179,1), (919,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 179 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 919 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_159250297 : Nat.Prime 159250297 := by
  refine lucas_prime 159250297 7 [(2,3), (3,1), (2281,1), (2909,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2281 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2909 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_159702889 : Nat.Prime 159702889 := by
  refine lucas_prime 159702889 7 [(2,3), (3,1), (661,1), (10067,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 661 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 10067 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_160067569 : Nat.Prime 160067569 := by
  refine lucas_prime 160067569 11 [(2,4), (3,1), (89,2), (421,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 89 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 421 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_160250297 : Nat.Prime 160250297 := by
  refine lucas_prime 160250297 3 [(2,3), (17,1), (379,1), (3109,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 379 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3109 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_160278113 : Nat.Prime 160278113 := by
  refine lucas_prime 160278113 3 [(2,5), (101,2), (491,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 101 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 491 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_160408097 : Nat.Prime 160408097 := by
  refine lucas_prime 160408097 3 [(2,5), (1301,1), (3853,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1301 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3853 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_160572353 : Nat.Prime 160572353 := by
  refine lucas_prime 160572353 3 [(2,6), (1069,1), (2347,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1069 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2347 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_161173913 : Nat.Prime 161173913 := by
  refine lucas_prime 161173913 3 [(2,3), (3847,1), (5237,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3847 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5237 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_161425409 : Nat.Prime 161425409 := by
  refine lucas_prime 161425409 3 [(2,11), (23,2), (149,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 149 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_161805041 : Nat.Prime 161805041 := by
  refine lucas_prime 161805041 3 [(2,4), (5,1), (503,1), (4021,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 503 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4021 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_161824097 : Nat.Prime 161824097 := by
  refine lucas_prime 161824097 3 [(2,5), (7,1), (557,1), (1297,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 557 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1297 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_161836673 : Nat.Prime 161836673 := by
  refine lucas_prime 161836673 3 [(2,7), (811,1), (1559,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 811 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1559 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_162063233 : Nat.Prime 162063233 := by
  refine lucas_prime 162063233 3 [(2,7), (197,1), (6427,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 197 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6427 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_162890921 : Nat.Prime 162890921 := by
  refine lucas_prime 162890921 3 [(2,3), (5,1), (641,1), (6353,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 641 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6353 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_163054169 : Nat.Prime 163054169 := by
  refine lucas_prime 163054169 3 [(2,3), (4157,1), (4903,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4157 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4903 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_164196533 : Nat.Prime 164196533 := by
  refine lucas_prime 164196533 2 [(2,2), (43,1), (787,1), (1213,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 43 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 787 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1213 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_164228873 : Nat.Prime 164228873 := by
  refine lucas_prime 164228873 3 [(2,3), (1697,1), (12097,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1697 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 12097 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_164230481 : Nat.Prime 164230481 := by
  refine lucas_prime 164230481 3 [(2,4), (5,1), (29,2), (2441,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2441 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_165301901 : Nat.Prime 165301901 := by
  refine lucas_prime 165301901 2 [(2,2), (5,2), (19,3), (241,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 241 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_165759017 : Nat.Prime 165759017 := by
  refine lucas_prime 165759017 3 [(2,3), (131,1), (277,1), (571,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 131 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 277 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 571 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_166026089 : Nat.Prime 166026089 := by
  refine lucas_prime 166026089 3 [(2,3), (4219,1), (4919,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4219 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4919 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_166263197 : Nat.Prime 166263197 := by
  refine lucas_prime 166263197 2 [(2,2), (11,4), (17,1), (167,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 167 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_166487513 : Nat.Prime 166487513 := by
  refine lucas_prime 166487513 3 [(2,3), (1483,1), (14033,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1483 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 14033 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_166576129 : Nat.Prime 166576129 := by
  refine lucas_prime 166576129 7 [(2,14), (3,1), (3389,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3389 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_167085461 : Nat.Prime 167085461 := by
  refine lucas_prime 167085461 3 [(2,2), (5,1), (823,1), (10151,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 823 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 10151 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_167329121 : Nat.Prime 167329121 := by
  refine lucas_prime 167329121 3 [(2,5), (5,1), (7,3), (3049,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3049 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_167537213 : Nat.Prime 167537213 := by
  refine lucas_prime 167537213 2 [(2,2), (19,2), (157,1), (739,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 157 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 739 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_167924921 : Nat.Prime 167924921 := by
  refine lucas_prime 167924921 6 [(2,3), (5,1), (823,1), (5101,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 823 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5101 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_168103097 : Nat.Prime 168103097 := by
  refine lucas_prime 168103097 3 [(2,3), (7,1), (653,1), (4597,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 653 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4597 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_168172577 : Nat.Prime 168172577 := by
  refine lucas_prime 168172577 3 [(2,5), (11,2), (13,2), (257,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 257 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_168319169 : Nat.Prime 168319169 := by
  refine lucas_prime 168319169 3 [(2,6), (421,1), (6247,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 421 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6247 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_168412697 : Nat.Prime 168412697 := by
  refine lucas_prime 168412697 3 [(2,3), (2137,1), (9851,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2137 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 9851 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_168573113 : Nat.Prime 168573113 := by
  refine lucas_prime 168573113 3 [(2,3), (3049,1), (6911,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3049 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6911 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_168909641 : Nat.Prime 168909641 := by
  refine lucas_prime 168909641 3 [(2,3), (5,1), (439,1), (9619,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 439 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 9619 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_168941057 : Nat.Prime 168941057 := by
  refine lucas_prime 168941057 3 [(2,9), (181,1), (1823,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 181 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1823 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_169017677 : Nat.Prime 169017677 := by
  refine lucas_prime 169017677 2 [(2,2), (3109,1), (13591,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3109 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13591 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_169233353 : Nat.Prime 169233353 := by
  refine lucas_prime 169233353 3 [(2,3), (3259,1), (6491,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3259 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6491 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_170464949 : Nat.Prime 170464949 := by
  refine lucas_prime 170464949 2 [(2,2), (157,1), (521,2)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 157 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 521 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_170483009 : Nat.Prime 170483009 := by
  refine lucas_prime 170483009 3 [(2,6), (751,1), (3547,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 751 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3547 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_170654153 : Nat.Prime 170654153 := by
  refine lucas_prime 170654153 3 [(2,3), (1811,1), (11779,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1811 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11779 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_171175289 : Nat.Prime 171175289 := by
  refine lucas_prime 171175289 3 [(2,3), (103,1), (293,1), (709,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 103 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 293 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 709 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_171329057 : Nat.Prime 171329057 := by
  refine lucas_prime 171329057 3 [(2,5), (1619,1), (3307,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1619 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3307 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_171644237 : Nat.Prime 171644237 := by
  refine lucas_prime 171644237 2 [(2,2), (3467,1), (12377,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3467 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 12377 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_172176517 : Nat.Prime 172176517 := by
  refine lucas_prime 172176517 2 [(2,2), (3,4), (223,1), (2383,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 223 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2383 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_172478129 : Nat.Prime 172478129 := by
  refine lucas_prime 172478129 3 [(2,4), (1063,1), (10141,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1063 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 10141 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_173099573 : Nat.Prime 173099573 := by
  refine lucas_prime 173099573 2 [(2,2), (5903,1), (7331,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5903 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7331 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_173201213 : Nat.Prime 173201213 := by
  refine lucas_prime 173201213 2 [(2,2), (3329,1), (13007,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3329 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13007 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_173264669 : Nat.Prime 173264669 := by
  refine lucas_prime 173264669 2 [(2,2), (5021,1), (8627,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5021 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8627 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_173644993 : Nat.Prime 173644993 := by
  refine lucas_prime 173644993 5 [(2,6), (3,3), (317,2)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 317 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_173772737 : Nat.Prime 173772737 := by
  refine lucas_prime 173772737 3 [(2,6), (1459,1), (1861,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1459 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1861 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_173792897 : Nat.Prime 173792897 := by
  refine lucas_prime 173792897 3 [(2,7), (127,1), (10691,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 127 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 10691 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_174268673 : Nat.Prime 174268673 := by
  refine lucas_prime 174268673 3 [(2,8), (179,1), (3803,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 179 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3803 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_174308921 : Nat.Prime 174308921 := by
  refine lucas_prime 174308921 3 [(2,3), (5,1), (1741,1), (2503,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1741 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2503 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_174653441 : Nat.Prime 174653441 := by
  refine lucas_prime 174653441 6 [(2,16), (5,1), (13,1), (41,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 41 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_175089977 : Nat.Prime 175089977 := by
  refine lucas_prime 175089977 3 [(2,3), (71,1), (281,1), (1097,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 71 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 281 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1097 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_175400257 : Nat.Prime 175400257 := by
  refine lucas_prime 175400257 5 [(2,6), (3,1), (457,1), (1999,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 457 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1999 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_175461569 : Nat.Prime 175461569 := by
  refine lucas_prime 175461569 3 [(2,6), (983,1), (2789,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 983 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2789 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_175773817 : Nat.Prime 175773817 := by
  refine lucas_prime 175773817 10 [(2,3), (3,2), (691,1), (3533,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 691 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3533 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_176138597 : Nat.Prime 176138597 := by
  refine lucas_prime 176138597 2 [(2,2), (4013,1), (10973,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4013 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 10973 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_176221481 : Nat.Prime 176221481 := by
  refine lucas_prime 176221481 3 [(2,3), (5,1), (1013,1), (4349,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1013 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4349 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_176830177 : Nat.Prime 176830177 := by
  refine lucas_prime 176830177 5 [(2,5), (3,1), (1289,1), (1429,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1289 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1429 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_177014657 : Nat.Prime 177014657 := by
  refine lucas_prime 177014657 3 [(2,7), (7,2), (13,2), (167,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 167 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_177106301 : Nat.Prime 177106301 := by
  refine lucas_prime 177106301 10 [(2,2), (5,2), (7,1), (503,2)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 503 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_177129737 : Nat.Prime 177129737 := by
  refine lucas_prime 177129737 3 [(2,3), (7,1), (419,1), (7549,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 419 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7549 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_177279737 : Nat.Prime 177279737 := by
  refine lucas_prime 177279737 3 [(2,3), (41,1), (227,1), (2381,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 41 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 227 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2381 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_177331793 : Nat.Prime 177331793 := by
  refine lucas_prime 177331793 5 [(2,4), (11,4), (757,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 757 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_177359873 : Nat.Prime 177359873 := by
  refine lucas_prime 177359873 3 [(2,10), (379,1), (457,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 379 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 457 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_177483521 : Nat.Prime 177483521 := by
  refine lucas_prime 177483521 6 [(2,8), (5,1), (313,1), (443,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 313 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 443 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_177534073 : Nat.Prime 177534073 := by
  refine lucas_prime 177534073 5 [(2,3), (3,3), (431,1), (1907,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 431 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1907 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_177931757 : Nat.Prime 177931757 := by
  refine lucas_prime 177931757 2 [(2,2), (97,1), (151,1), (3037,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 97 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 151 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3037 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_178321601 : Nat.Prime 178321601 := by
  refine lucas_prime 178321601 3 [(2,6), (5,2), (59,1), (1889,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 59 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1889 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_178344833 : Nat.Prime 178344833 := by
  refine lucas_prime 178344833 3 [(2,7), (937,1), (1487,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 937 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1487 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_178673849 : Nat.Prime 178673849 := by
  refine lucas_prime 178673849 3 [(2,3), (101,1), (251,1), (881,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 101 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 251 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 881 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_179057777 : Nat.Prime 179057777 := by
  refine lucas_prime 179057777 3 [(2,4), (2897,1), (3863,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2897 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3863 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_179332397 : Nat.Prime 179332397 := by
  refine lucas_prime 179332397 2 [(2,2), (31,1), (449,1), (3221,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 449 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3221 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_179669033 : Nat.Prime 179669033 := by
  refine lucas_prime 179669033 3 [(2,3), (163,1), (211,1), (653,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 163 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 211 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 653 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_179690257 : Nat.Prime 179690257 := by
  refine lucas_prime 179690257 5 [(2,4), (3,2), (173,1), (7213,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 173 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7213 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_179744801 : Nat.Prime 179744801 := by
  refine lucas_prime 179744801 3 [(2,5), (5,2), (83,1), (2707,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 83 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2707 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_180175889 : Nat.Prime 180175889 := by
  refine lucas_prime 180175889 3 [(2,4), (2309,1), (4877,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2309 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4877 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_180929417 : Nat.Prime 180929417 := by
  refine lucas_prime 180929417 3 [(2,3), (61,1), (499,1), (743,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 61 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 499 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 743 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_180931753 : Nat.Prime 180931753 := by
  refine lucas_prime 180931753 5 [(2,3), (3,3), (797,1), (1051,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 797 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1051 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_180980897 : Nat.Prime 180980897 := by
  refine lucas_prime 180980897 3 [(2,5), (631,1), (8963,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 631 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8963 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_181195577 : Nat.Prime 181195577 := by
  refine lucas_prime 181195577 3 [(2,3), (2689,1), (8423,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2689 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8423 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_181557473 : Nat.Prime 181557473 := by
  refine lucas_prime 181557473 3 [(2,5), (61,1), (281,1), (331,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 61 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 281 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 331 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_182245913 : Nat.Prime 182245913 := by
  refine lucas_prime 182245913 3 [(2,3), (4027,1), (5657,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4027 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5657 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_182503121 : Nat.Prime 182503121 := by
  refine lucas_prime 182503121 3 [(2,4), (5,1), (401,1), (5689,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 401 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5689 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_182665937 : Nat.Prime 182665937 := by
  refine lucas_prime 182665937 3 [(2,4), (137,1), (167,1), (499,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 137 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 167 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 499 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_183026969 : Nat.Prime 183026969 := by
  refine lucas_prime 183026969 3 [(2,3), (59,1), (241,1), (1609,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 59 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 241 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1609 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_183090353 : Nat.Prime 183090353 := by
  refine lucas_prime 183090353 3 [(2,4), (109,1), (277,1), (379,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 109 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 277 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 379 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_183590249 : Nat.Prime 183590249 := by
  refine lucas_prime 183590249 3 [(2,3), (4721,1), (4861,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4721 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4861 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_183820513 : Nat.Prime 183820513 := by
  refine lucas_prime 183820513 5 [(2,5), (3,1), (593,1), (3229,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 593 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3229 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_184406017 : Nat.Prime 184406017 := by
  refine lucas_prime 184406017 10 [(2,12), (3,1), (43,1), (349,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 43 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 349 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_184470149 : Nat.Prime 184470149 := by
  refine lucas_prime 184470149 2 [(2,2), (6779,1), (6803,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6779 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6803 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_184772297 : Nat.Prime 184772297 := by
  refine lucas_prime 184772297 3 [(2,3), (199,1), (277,1), (419,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 199 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 277 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 419 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_185412797 : Nat.Prime 185412797 := by
  refine lucas_prime 185412797 2 [(2,2), (6421,1), (7219,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6421 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7219 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_185573429 : Nat.Prime 185573429 := by
  refine lucas_prime 185573429 2 [(2,2), (17,1), (1151,1), (2371,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1151 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2371 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_185691977 : Nat.Prime 185691977 := by
  refine lucas_prime 185691977 3 [(2,3), (131,1), (167,1), (1061,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 131 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 167 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1061 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_185740361 : Nat.Prime 185740361 := by
  refine lucas_prime 185740361 3 [(2,3), (5,1), (13,1), (29,1), (109,1), (113,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 109 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 113 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_186180769 : Nat.Prime 186180769 := by
  refine lucas_prime 186180769 13 [(2,5), (3,6), (23,1), (347,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 347 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_186522209 : Nat.Prime 186522209 := by
  refine lucas_prime 186522209 3 [(2,5), (499,1), (11681,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 499 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11681 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_186547133 : Nat.Prime 186547133 := by
  refine lucas_prime 186547133 2 [(2,2), (5867,1), (7949,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5867 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7949 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_186861953 : Nat.Prime 186861953 := by
  refine lucas_prime 186861953 3 [(2,7), (563,1), (2593,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 563 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2593 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_186928241 : Nat.Prime 186928241 := by
  refine lucas_prime 186928241 6 [(2,4), (5,1), (787,1), (2969,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 787 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2969 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_187256129 : Nat.Prime 187256129 := by
  refine lucas_prime 187256129 3 [(2,6), (419,1), (6983,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 419 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6983 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_187608749 : Nat.Prime 187608749 := by
  refine lucas_prime 187608749 2 [(2,2), (5657,1), (8291,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5657 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8291 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_187687013 : Nat.Prime 187687013 := by
  refine lucas_prime 187687013 2 [(2,2), (41,2), (103,1), (271,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 41 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 103 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 271 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_187892513 : Nat.Prime 187892513 := by
  refine lucas_prime 187892513 5 [(2,5), (37,2), (4289,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4289 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_187937273 : Nat.Prime 187937273 := by
  refine lucas_prime 187937273 3 [(2,3), (2551,1), (9209,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2551 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 9209 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_188121833 : Nat.Prime 188121833 := by
  refine lucas_prime 188121833 3 [(2,3), (3583,1), (6563,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3583 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6563 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_188614409 : Nat.Prime 188614409 := by
  refine lucas_prime 188614409 3 [(2,3), (1933,1), (12197,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1933 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 12197 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_189439373 : Nat.Prime 189439373 := by
  refine lucas_prime 189439373 2 [(2,2), (3881,1), (12203,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3881 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 12203 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_189894317 : Nat.Prime 189894317 := by
  refine lucas_prime 189894317 2 [(2,2), (73,1), (89,1), (7307,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 73 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 89 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7307 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_189901697 : Nat.Prime 189901697 := by
  refine lucas_prime 189901697 3 [(2,7), (17,1), (197,1), (443,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 197 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 443 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_190159577 : Nat.Prime 190159577 := by
  refine lucas_prime 190159577 3 [(2,3), (37,2), (97,1), (179,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 97 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 179 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_190392737 : Nat.Prime 190392737 := by
  refine lucas_prime 190392737 3 [(2,5), (137,2), (317,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 137 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 317 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_190651997 : Nat.Prime 190651997 := by
  refine lucas_prime 190651997 2 [(2,2), (83,1), (151,1), (3803,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 83 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 151 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3803 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_192889553 : Nat.Prime 192889553 := by
  refine lucas_prime 192889553 3 [(2,4), (2383,1), (5059,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2383 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5059 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_192981653 : Nat.Prime 192981653 := by
  refine lucas_prime 192981653 2 [(2,2), (4643,1), (10391,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4643 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 10391 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_193408001 : Nat.Prime 193408001 := by
  refine lucas_prime 193408001 3 [(2,10), (5,3), (1511,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1511 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_193446593 : Nat.Prime 193446593 := by
  refine lucas_prime 193446593 3 [(2,6), (431,1), (7013,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 431 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7013 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_194051777 : Nat.Prime 194051777 := by
  refine lucas_prime 194051777 3 [(2,6), (43,1), (107,1), (659,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 43 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 107 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 659 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_194223097 : Nat.Prime 194223097 := by
  refine lucas_prime 194223097 5 [(2,3), (3,7), (17,1), (653,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 653 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_194226401 : Nat.Prime 194226401 := by
  refine lucas_prime 194226401 3 [(2,5), (5,2), (107,1), (2269,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 107 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2269 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_195214073 : Nat.Prime 195214073 := by
  refine lucas_prime 195214073 3 [(2,3), (37,1), (281,1), (2347,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 281 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2347 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_195355649 : Nat.Prime 195355649 := by
  refine lucas_prime 195355649 3 [(2,10), (71,1), (2687,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 71 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2687 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_196115957 : Nat.Prime 196115957 := by
  refine lucas_prime 196115957 2 [(2,2), (41,1), (359,1), (3331,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 41 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 359 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3331 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_196551917 : Nat.Prime 196551917 := by
  refine lucas_prime 196551917 2 [(2,2), (11,2), (73,1), (5563,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 73 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5563 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_197866577 : Nat.Prime 197866577 := by
  refine lucas_prime 197866577 3 [(2,4), (1049,1), (11789,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1049 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11789 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_199259129 : Nat.Prime 199259129 := by
  refine lucas_prime 199259129 3 [(2,3), (4337,1), (5743,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4337 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5743 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_199912913 : Nat.Prime 199912913 := by
  refine lucas_prime 199912913 3 [(2,4), (2293,1), (5449,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2293 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5449 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_201588053 : Nat.Prime 201588053 := by
  refine lucas_prime 201588053 2 [(2,2), (4363,1), (11551,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4363 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11551 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_202687489 : Nat.Prime 202687489 := by
  refine lucas_prime 202687489 31 [(2,10), (3,3), (7331,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7331 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_202873313 : Nat.Prime 202873313 := by
  refine lucas_prime 202873313 3 [(2,5), (43,1), (61,1), (2417,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 43 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 61 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2417 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_203129321 : Nat.Prime 203129321 := by
  refine lucas_prime 203129321 3 [(2,3), (5,1), (1759,1), (2887,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1759 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2887 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_203302637 : Nat.Prime 203302637 := by
  refine lucas_prime 203302637 3 [(2,2), (47,1), (103,1), (10499,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 47 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 103 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 10499 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_205933433 : Nat.Prime 205933433 := by
  refine lucas_prime 205933433 3 [(2,3), (2851,1), (9029,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2851 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 9029 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_206142593 : Nat.Prime 206142593 := by
  refine lucas_prime 206142593 3 [(2,7), (673,1), (2393,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 673 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2393 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_206394953 : Nat.Prime 206394953 := by
  refine lucas_prime 206394953 3 [(2,3), (113,1), (229,1), (997,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 113 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 229 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 997 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_206403833 : Nat.Prime 206403833 := by
  refine lucas_prime 206403833 3 [(2,3), (3359,1), (7681,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3359 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7681 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_206799797 : Nat.Prime 206799797 := by
  refine lucas_prime 206799797 2 [(2,2), (7,2), (359,1), (2939,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 359 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2939 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_207215633 : Nat.Prime 207215633 := by
  refine lucas_prime 207215633 3 [(2,4), (13,2), (197,1), (389,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 197 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 389 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_207449393 : Nat.Prime 207449393 := by
  refine lucas_prime 207449393 3 [(2,4), (1861,1), (6967,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1861 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6967 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_207998513 : Nat.Prime 207998513 := by
  refine lucas_prime 207998513 3 [(2,4), (1579,1), (8233,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1579 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8233 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_211090877 : Nat.Prime 211090877 := by
  refine lucas_prime 211090877 2 [(2,2), (6703,1), (7873,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6703 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7873 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_214244873 : Nat.Prime 214244873 := by
  refine lucas_prime 214244873 3 [(2,3), (5171,1), (5179,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5171 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5179 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_214759913 : Nat.Prime 214759913 := by
  refine lucas_prime 214759913 3 [(2,3), (17,1), (271,1), (5827,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 271 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5827 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_216007777 : Nat.Prime 216007777 := by
  refine lucas_prime 216007777 7 [(2,5), (3,3), (29,1), (37,1), (233,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 233 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_216692417 : Nat.Prime 216692417 := by
  refine lucas_prime 216692417 3 [(2,6), (19,2), (83,1), (113,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 83 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 113 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_219968513 : Nat.Prime 219968513 := by
  refine lucas_prime 219968513 3 [(2,10), (113,1), (1901,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 113 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1901 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_223075009 : Nat.Prime 223075009 := by
  refine lucas_prime 223075009 19 [(2,6), (3,2), (13,1), (31,3)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_223399997 : Nat.Prime 223399997 := by
  refine lucas_prime 223399997 2 [(2,2), (103,1), (337,1), (1609,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 103 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 337 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1609 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_223767773 : Nat.Prime 223767773 := by
  refine lucas_prime 223767773 2 [(2,2), (4799,1), (11657,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4799 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11657 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_224453633 : Nat.Prime 224453633 := by
  refine lucas_prime 224453633 3 [(2,10), (13,2), (1297,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1297 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_224818289 : Nat.Prime 224818289 := by
  refine lucas_prime 224818289 3 [(2,4), (1667,1), (8429,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1667 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8429 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_225180353 : Nat.Prime 225180353 := by
  refine lucas_prime 225180353 3 [(2,6), (457,1), (7699,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 457 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7699 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_225970637 : Nat.Prime 225970637 := by
  refine lucas_prime 225970637 2 [(2,2), (4297,1), (13147,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4297 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13147 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_226358201 : Nat.Prime 226358201 := by
  refine lucas_prime 226358201 3 [(2,3), (5,2), (809,1), (1399,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 809 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1399 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_226574597 : Nat.Prime 226574597 := by
  refine lucas_prime 226574597 2 [(2,2), (307,2), (601,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 307 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 601 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_226900001 : Nat.Prime 226900001 := by
  refine lucas_prime 226900001 6 [(2,5), (5,5), (2269,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2269 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_228423113 : Nat.Prime 228423113 := by
  refine lucas_prime 228423113 3 [(2,3), (3491,1), (8179,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3491 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8179 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_229119593 : Nat.Prime 229119593 := by
  refine lucas_prime 229119593 3 [(2,3), (13,1), (79,2), (353,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 79 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 353 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_231221129 : Nat.Prime 231221129 := by
  refine lucas_prime 231221129 3 [(2,3), (2143,1), (13487,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2143 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13487 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_231519917 : Nat.Prime 231519917 := by
  refine lucas_prime 231519917 2 [(2,2), (197,1), (229,1), (1283,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 197 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 229 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1283 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_231629417 : Nat.Prime 231629417 := by
  refine lucas_prime 231629417 3 [(2,3), (3119,1), (9283,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3119 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 9283 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_231759613 : Nat.Prime 231759613 := by
  refine lucas_prime 231759613 6 [(2,2), (3,2), (7,3), (137,2)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 137 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_232553873 : Nat.Prime 232553873 := by
  refine lucas_prime 232553873 3 [(2,4), (1759,1), (8263,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1759 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8263 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_232742593 : Nat.Prime 232742593 := by
  refine lucas_prime 232742593 5 [(2,6), (3,3), (367,2)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 367 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_233570717 : Nat.Prime 233570717 := by
  refine lucas_prime 233570717 2 [(2,2), (7333,1), (7963,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7333 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7963 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_237715337 : Nat.Prime 237715337 := by
  refine lucas_prime 237715337 3 [(2,3), (4219,1), (7043,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4219 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7043 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_238627073 : Nat.Prime 238627073 := by
  refine lucas_prime 238627073 3 [(2,8), (73,1), (113,2)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 73 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 113 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_240657773 : Nat.Prime 240657773 := by
  refine lucas_prime 240657773 2 [(2,2), (5179,1), (11617,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5179 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11617 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_241320293 : Nat.Prime 241320293 := by
  refine lucas_prime 241320293 2 [(2,2), (19,1), (683,1), (4649,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 683 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4649 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_243047993 : Nat.Prime 243047993 := by
  refine lucas_prime 243047993 3 [(2,3), (11,1), (23,3), (227,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 227 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_246067313 : Nat.Prime 246067313 := by
  refine lucas_prime 246067313 3 [(2,4), (1399,1), (10993,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1399 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 10993 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_246163613 : Nat.Prime 246163613 := by
  refine lucas_prime 246163613 2 [(2,2), (6883,1), (8941,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6883 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8941 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_247556273 : Nat.Prime 247556273 := by
  refine lucas_prime 247556273 3 [(2,4), (1741,1), (8887,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1741 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8887 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_247572557 : Nat.Prime 247572557 := by
  refine lucas_prime 247572557 2 [(2,2), (7,1), (11,1), (227,1), (3541,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 227 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3541 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_250955681 : Nat.Prime 250955681 := by
  refine lucas_prime 250955681 3 [(2,5), (5,1), (743,1), (2111,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 743 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2111 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_251020877 : Nat.Prime 251020877 := by
  refine lucas_prime 251020877 2 [(2,2), (37,1), (263,1), (6449,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 263 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6449 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_251841449 : Nat.Prime 251841449 := by
  refine lucas_prime 251841449 3 [(2,3), (109,1), (337,1), (857,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 109 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 337 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 857 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_253143197 : Nat.Prime 253143197 := by
  refine lucas_prime 253143197 2 [(2,2), (37,1), (379,1), (4513,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 379 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4513 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_254484353 : Nat.Prime 254484353 := by
  refine lucas_prime 254484353 3 [(2,7), (877,1), (2267,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 877 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2267 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_255755993 : Nat.Prime 255755993 := by
  refine lucas_prime 255755993 3 [(2,3), (4349,1), (7351,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4349 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7351 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_259539193 : Nat.Prime 259539193 := by
  refine lucas_prime 259539193 5 [(2,3), (3,2), (11,2), (31,3)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_260872553 : Nat.Prime 260872553 := by
  refine lucas_prime 260872553 3 [(2,3), (3541,1), (9209,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3541 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 9209 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_260935469 : Nat.Prime 260935469 := by
  refine lucas_prime 260935469 2 [(2,2), (4493,1), (14519,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4493 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 14519 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_260936813 : Nat.Prime 260936813 := by
  refine lucas_prime 260936813 2 [(2,2), (7937,1), (8219,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7937 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8219 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_264629917 : Nat.Prime 264629917 := by
  refine lucas_prime 264629917 5 [(2,2), (3,6), (151,1), (601,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 151 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 601 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_265053377 : Nat.Prime 265053377 := by
  refine lucas_prime 265053377 3 [(2,6), (7,1), (43,1), (13759,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 43 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13759 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_267367169 : Nat.Prime 267367169 := by
  refine lucas_prime 267367169 3 [(2,8), (1013,1), (1031,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1013 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1031 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_268147073 : Nat.Prime 268147073 := by
  refine lucas_prime 268147073 3 [(2,7), (331,1), (6329,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 331 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6329 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_269751077 : Nat.Prime 269751077 := by
  refine lucas_prime 269751077 2 [(2,2), (7,2), (307,1), (4483,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 307 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4483 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_272591513 : Nat.Prime 272591513 := by
  refine lucas_prime 272591513 3 [(2,3), (4091,1), (8329,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4091 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8329 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_274090913 : Nat.Prime 274090913 := by
  refine lucas_prime 274090913 3 [(2,5), (1493,1), (5737,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1493 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5737 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_274555277 : Nat.Prime 274555277 := by
  refine lucas_prime 274555277 2 [(2,2), (7309,1), (9391,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7309 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 9391 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_286028153 : Nat.Prime 286028153 := by
  refine lucas_prime 286028153 3 [(2,3), (5387,1), (6637,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5387 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6637 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_287672117 : Nat.Prime 287672117 := by
  refine lucas_prime 287672117 2 [(2,2), (6263,1), (11483,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6263 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11483 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_289714673 : Nat.Prime 289714673 := by
  refine lucas_prime 289714673 3 [(2,4), (13,2), (307,1), (349,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 307 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 349 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_294785237 : Nat.Prime 294785237 := by
  refine lucas_prime 294785237 2 [(2,2), (17,1), (1117,1), (3881,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1117 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3881 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_297376193 : Nat.Prime 297376193 := by
  refine lucas_prime 297376193 3 [(2,6), (773,1), (6011,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 773 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6011 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_299284493 : Nat.Prime 299284493 := by
  refine lucas_prime 299284493 2 [(2,2), (13,1), (757,1), (7603,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 757 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7603 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_300098017 : Nat.Prime 300098017 := by
  refine lucas_prime 300098017 5 [(2,5), (3,2), (193,1), (5399,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 193 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5399 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_306992033 : Nat.Prime 306992033 := by
  refine lucas_prime 306992033 3 [(2,5), (2887,1), (3323,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2887 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3323 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_311130593 : Nat.Prime 311130593 := by
  refine lucas_prime 311130593 3 [(2,5), (673,1), (14447,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 673 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 14447 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_318854813 : Nat.Prime 318854813 := by
  refine lucas_prime 318854813 2 [(2,2), (113,1), (827,1), (853,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 113 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 827 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 853 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_319945037 : Nat.Prime 319945037 := by
  refine lucas_prime 319945037 2 [(2,2), (113,1), (199,1), (3557,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 113 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 199 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3557 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_320492033 : Nat.Prime 320492033 := by
  refine lucas_prime 320492033 5 [(2,9), (7,1), (223,1), (401,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 223 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 401 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_350597777 : Nat.Prime 350597777 := by
  refine lucas_prime 350597777 3 [(2,4), (4493,1), (4877,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4493 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4877 ≤ 15000)).mp (by decide), by decide⟩
private lemma pr_354785897 : Nat.Prime 354785897 := by
  refine lucas_prime 354785897 3 [(2,3), (37,1), (787,1), (1523,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 787 ≤ 15000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1523 ≤ 15000)).mp (by decide), by decide⟩

private lemma count_add_eq (lo len : ℕ) (hhi : lo + len ≤ 15000) :
    Nat.count Nat.Prime (lo + len) = Nat.count Nat.Prime lo + (List.range' lo len).countP isPrimeSmall := by
  induction len generalizing lo with
  | zero => simp
  | succ k ih =>
    rw [List.range'_succ, List.countP_cons, show lo + (k + 1) = (lo + 1) + k by omega, ih (lo + 1) (by omega), Nat.count_succ]
    by_cases hp : isPrimeSmall lo = true
    · have hpr : lo.Prime := (isPrimeSmall_iff (by omega)).mp hp
      simp [hp, hpr]; omega
    · have hnp : ¬ lo.Prime := fun hpr => hp ((isPrimeSmall_iff (by omega)).mpr hpr)
      simp [hp, hnp]

private lemma step_pc (lo len c : ℕ) (hc : (List.range' lo len).countP isPrimeSmall = c)
    (hhi : lo + len ≤ 15000) :
    Nat.count Nat.Prime (lo + len) = Nat.count Nat.Prime lo + c := by rw [count_add_eq lo len hhi, hc]

private lemma pc_0 : (List.range' 0 100).countP isPrimeSmall = 25 := by decide
private lemma pc_1 : (List.range' 100 100).countP isPrimeSmall = 21 := by decide
private lemma pc_2 : (List.range' 200 100).countP isPrimeSmall = 16 := by decide
private lemma pc_3 : (List.range' 300 100).countP isPrimeSmall = 16 := by decide
private lemma pc_4 : (List.range' 400 100).countP isPrimeSmall = 17 := by decide
private lemma pc_5 : (List.range' 500 100).countP isPrimeSmall = 14 := by decide
private lemma pc_6 : (List.range' 600 100).countP isPrimeSmall = 16 := by decide
private lemma pc_7 : (List.range' 700 100).countP isPrimeSmall = 14 := by decide
private lemma pc_8 : (List.range' 800 100).countP isPrimeSmall = 15 := by decide
private lemma pc_9 : (List.range' 900 100).countP isPrimeSmall = 14 := by decide
private lemma pc_10 : (List.range' 1000 100).countP isPrimeSmall = 16 := by decide
private lemma pc_11 : (List.range' 1100 100).countP isPrimeSmall = 12 := by decide
private lemma pc_12 : (List.range' 1200 100).countP isPrimeSmall = 15 := by decide
private lemma pc_13 : (List.range' 1300 100).countP isPrimeSmall = 11 := by decide
private lemma pc_14 : (List.range' 1400 100).countP isPrimeSmall = 17 := by decide
private lemma pc_15 : (List.range' 1500 100).countP isPrimeSmall = 12 := by decide
private lemma pc_16 : (List.range' 1600 100).countP isPrimeSmall = 15 := by decide
private lemma pc_17 : (List.range' 1700 100).countP isPrimeSmall = 12 := by decide
private lemma pc_18 : (List.range' 1800 100).countP isPrimeSmall = 12 := by decide
private lemma pc_19 : (List.range' 1900 100).countP isPrimeSmall = 13 := by decide
private lemma pc_20 : (List.range' 2000 100).countP isPrimeSmall = 14 := by decide
private lemma pc_21 : (List.range' 2100 100).countP isPrimeSmall = 10 := by decide
private lemma pc_22 : (List.range' 2200 100).countP isPrimeSmall = 15 := by decide
private lemma pc_23 : (List.range' 2300 100).countP isPrimeSmall = 15 := by decide
private lemma pc_24 : (List.range' 2400 100).countP isPrimeSmall = 10 := by decide
private lemma pc_25 : (List.range' 2500 100).countP isPrimeSmall = 11 := by decide
private lemma pc_26 : (List.range' 2600 100).countP isPrimeSmall = 15 := by decide
private lemma pc_27 : (List.range' 2700 100).countP isPrimeSmall = 14 := by decide
private lemma pc_28 : (List.range' 2800 100).countP isPrimeSmall = 12 := by decide
private lemma pc_29 : (List.range' 2900 100).countP isPrimeSmall = 11 := by decide
private lemma pc_30 : (List.range' 3000 100).countP isPrimeSmall = 12 := by decide
private lemma pc_31 : (List.range' 3100 100).countP isPrimeSmall = 10 := by decide
private lemma pc_32 : (List.range' 3200 100).countP isPrimeSmall = 11 := by decide
private lemma pc_33 : (List.range' 3300 100).countP isPrimeSmall = 15 := by decide
private lemma pc_34 : (List.range' 3400 100).countP isPrimeSmall = 11 := by decide
private lemma pc_35 : (List.range' 3500 100).countP isPrimeSmall = 14 := by decide
private lemma pc_36 : (List.range' 3600 100).countP isPrimeSmall = 13 := by decide
private lemma pc_37 : (List.range' 3700 100).countP isPrimeSmall = 12 := by decide
private lemma pc_38 : (List.range' 3800 100).countP isPrimeSmall = 11 := by decide
private lemma pc_39 : (List.range' 3900 100).countP isPrimeSmall = 11 := by decide
private lemma pc_40 : (List.range' 4000 100).countP isPrimeSmall = 15 := by decide
private lemma pc_41 : (List.range' 4100 100).countP isPrimeSmall = 9 := by decide
private lemma pc_42 : (List.range' 4200 100).countP isPrimeSmall = 16 := by decide
private lemma pc_43 : (List.range' 4300 100).countP isPrimeSmall = 9 := by decide
private lemma pc_44 : (List.range' 4400 100).countP isPrimeSmall = 11 := by decide
private lemma pc_45 : (List.range' 4500 100).countP isPrimeSmall = 12 := by decide
private lemma pc_46 : (List.range' 4600 100).countP isPrimeSmall = 12 := by decide
private lemma pc_47 : (List.range' 4700 100).countP isPrimeSmall = 12 := by decide
private lemma pc_48 : (List.range' 4800 100).countP isPrimeSmall = 8 := by decide
private lemma pc_49 : (List.range' 4900 100).countP isPrimeSmall = 15 := by decide
private lemma pc_50 : (List.range' 5000 100).countP isPrimeSmall = 12 := by decide
private lemma pc_51 : (List.range' 5100 100).countP isPrimeSmall = 11 := by decide
private lemma pc_52 : (List.range' 5200 100).countP isPrimeSmall = 10 := by decide
private lemma pc_53 : (List.range' 5300 100).countP isPrimeSmall = 10 := by decide
private lemma pc_54 : (List.range' 5400 100).countP isPrimeSmall = 13 := by decide
private lemma pc_55 : (List.range' 5500 100).countP isPrimeSmall = 13 := by decide
private lemma pc_56 : (List.range' 5600 100).countP isPrimeSmall = 12 := by decide
private lemma pc_57 : (List.range' 5700 100).countP isPrimeSmall = 10 := by decide
private lemma pc_58 : (List.range' 5800 100).countP isPrimeSmall = 16 := by decide
private lemma pc_59 : (List.range' 5900 100).countP isPrimeSmall = 7 := by decide
private lemma pc_60 : (List.range' 6000 100).countP isPrimeSmall = 12 := by decide
private lemma pc_61 : (List.range' 6100 100).countP isPrimeSmall = 11 := by decide
private lemma pc_62 : (List.range' 6200 100).countP isPrimeSmall = 13 := by decide
private lemma pc_63 : (List.range' 6300 100).countP isPrimeSmall = 15 := by decide
private lemma pc_64 : (List.range' 6400 100).countP isPrimeSmall = 8 := by decide
private lemma pc_65 : (List.range' 6500 100).countP isPrimeSmall = 11 := by decide
private lemma pc_66 : (List.range' 6600 100).countP isPrimeSmall = 10 := by decide
private lemma pc_67 : (List.range' 6700 100).countP isPrimeSmall = 12 := by decide
private lemma pc_68 : (List.range' 6800 100).countP isPrimeSmall = 12 := by decide
private lemma pc_69 : (List.range' 6900 100).countP isPrimeSmall = 13 := by decide
private lemma pc_70 : (List.range' 7000 100).countP isPrimeSmall = 9 := by decide
private lemma pc_71 : (List.range' 7100 100).countP isPrimeSmall = 10 := by decide
private lemma pc_72 : (List.range' 7200 100).countP isPrimeSmall = 11 := by decide
private lemma pc_73 : (List.range' 7300 100).countP isPrimeSmall = 9 := by decide
private lemma pc_74 : (List.range' 7400 100).countP isPrimeSmall = 11 := by decide
private lemma pc_75 : (List.range' 7500 100).countP isPrimeSmall = 15 := by decide
private lemma pc_76 : (List.range' 7600 100).countP isPrimeSmall = 12 := by decide
private lemma pc_77 : (List.range' 7700 100).countP isPrimeSmall = 10 := by decide
private lemma pc_78 : (List.range' 7800 100).countP isPrimeSmall = 10 := by decide
private lemma pc_79 : (List.range' 7900 100).countP isPrimeSmall = 10 := by decide
private lemma pc_80 : (List.range' 8000 100).countP isPrimeSmall = 11 := by decide
private lemma pc_81 : (List.range' 8100 100).countP isPrimeSmall = 10 := by decide
private lemma pc_82 : (List.range' 8200 100).countP isPrimeSmall = 14 := by decide
private lemma pc_83 : (List.range' 8300 100).countP isPrimeSmall = 9 := by decide
private lemma pc_84 : (List.range' 8400 100).countP isPrimeSmall = 8 := by decide
private lemma pc_85 : (List.range' 8500 100).countP isPrimeSmall = 12 := by decide
private lemma pc_86 : (List.range' 8600 100).countP isPrimeSmall = 13 := by decide
private lemma pc_87 : (List.range' 8700 100).countP isPrimeSmall = 11 := by decide
private lemma pc_88 : (List.range' 8800 100).countP isPrimeSmall = 13 := by decide
private lemma pc_89 : (List.range' 8900 100).countP isPrimeSmall = 9 := by decide
private lemma pc_90 : (List.range' 9000 100).countP isPrimeSmall = 11 := by decide
private lemma pc_91 : (List.range' 9100 100).countP isPrimeSmall = 12 := by decide
private lemma pc_92 : (List.range' 9200 100).countP isPrimeSmall = 11 := by decide
private lemma pc_93 : (List.range' 9300 100).countP isPrimeSmall = 11 := by decide
private lemma pc_94 : (List.range' 9400 100).countP isPrimeSmall = 15 := by decide
private lemma pc_95 : (List.range' 9500 100).countP isPrimeSmall = 7 := by decide
private lemma pc_96 : (List.range' 9600 100).countP isPrimeSmall = 13 := by decide
private lemma pc_97 : (List.range' 9700 100).countP isPrimeSmall = 11 := by decide
private lemma pc_98 : (List.range' 9800 100).countP isPrimeSmall = 12 := by decide
private lemma pc_99 : (List.range' 9900 100).countP isPrimeSmall = 9 := by decide
private lemma pc_100 : (List.range' 10000 100).countP isPrimeSmall = 11 := by decide
private lemma pc_101 : (List.range' 10100 100).countP isPrimeSmall = 12 := by decide
private lemma pc_102 : (List.range' 10200 100).countP isPrimeSmall = 10 := by decide
private lemma pc_103 : (List.range' 10300 100).countP isPrimeSmall = 12 := by decide
private lemma pc_104 : (List.range' 10400 100).countP isPrimeSmall = 10 := by decide
private lemma pc_105 : (List.range' 10500 100).countP isPrimeSmall = 8 := by decide
private lemma pc_106 : (List.range' 10600 100).countP isPrimeSmall = 12 := by decide
private lemma pc_107 : (List.range' 10700 100).countP isPrimeSmall = 11 := by decide
private lemma pc_108 : (List.range' 10800 100).countP isPrimeSmall = 10 := by decide
private lemma pc_109 : (List.range' 10900 100).countP isPrimeSmall = 10 := by decide
private lemma pc_110 : (List.range' 11000 100).countP isPrimeSmall = 10 := by decide
private lemma pc_111 : (List.range' 11100 100).countP isPrimeSmall = 11 := by decide
private lemma pc_112 : (List.range' 11200 100).countP isPrimeSmall = 10 := by decide
private lemma pc_113 : (List.range' 11300 100).countP isPrimeSmall = 10 := by decide
private lemma pc_114 : (List.range' 11400 100).countP isPrimeSmall = 11 := by decide
private lemma pc_115 : (List.range' 11500 100).countP isPrimeSmall = 9 := by decide
private lemma pc_116 : (List.range' 11600 100).countP isPrimeSmall = 8 := by decide
private lemma pc_117 : (List.range' 11700 100).countP isPrimeSmall = 9 := by decide
private lemma pc_118 : (List.range' 11800 100).countP isPrimeSmall = 12 := by decide
private lemma pc_119 : (List.range' 11900 100).countP isPrimeSmall = 13 := by decide
private lemma pc_120 : (List.range' 12000 100).countP isPrimeSmall = 9 := by decide
private lemma pc_121 : (List.range' 12100 100).countP isPrimeSmall = 11 := by decide
private lemma pc_122 : (List.range' 12200 100).countP isPrimeSmall = 12 := by decide
private lemma pc_123 : (List.range' 12300 100).countP isPrimeSmall = 9 := by decide
private lemma pc_124 : (List.range' 12400 100).countP isPrimeSmall = 13 := by decide
private lemma pc_125 : (List.range' 12500 100).countP isPrimeSmall = 12 := by decide
private lemma pc_126 : (List.range' 12600 100).countP isPrimeSmall = 12 := by decide
private lemma pc_127 : (List.range' 12700 100).countP isPrimeSmall = 10 := by decide
private lemma pc_128 : (List.range' 12800 100).countP isPrimeSmall = 9 := by decide
private lemma pc_129 : (List.range' 12900 100).countP isPrimeSmall = 12 := by decide
private lemma pc_130 : (List.range' 13000 100).countP isPrimeSmall = 11 := by decide
private lemma pc_131 : (List.range' 13100 100).countP isPrimeSmall = 12 := by decide
private lemma pc_132 : (List.range' 13200 100).countP isPrimeSmall = 9 := by decide
private lemma pc_133 : (List.range' 13300 100).countP isPrimeSmall = 10 := by decide
private lemma pc_134 : (List.range' 13400 100).countP isPrimeSmall = 11 := by decide
private lemma pc_135 : (List.range' 13500 100).countP isPrimeSmall = 8 := by decide
private lemma pc_136 : (List.range' 13600 100).countP isPrimeSmall = 12 := by decide
private lemma pc_137 : (List.range' 13700 100).countP isPrimeSmall = 12 := by decide
private lemma pc_138 : (List.range' 13800 100).countP isPrimeSmall = 9 := by decide
private lemma pc_139 : (List.range' 13900 100).countP isPrimeSmall = 11 := by decide
private lemma pc_140 : (List.range' 14000 100).countP isPrimeSmall = 10 := by decide
private lemma pc_141 : (List.range' 14100 100).countP isPrimeSmall = 8 := by decide
private lemma pc_142 : (List.range' 14200 100).countP isPrimeSmall = 7 := by decide
private lemma pc_143 : (List.range' 14300 100).countP isPrimeSmall = 9 := by decide
private lemma pc_144 : (List.range' 14400 100).countP isPrimeSmall = 12 := by decide
private lemma pc_145 : (List.range' 14500 100).countP isPrimeSmall = 12 := by decide
private lemma pc_146 : (List.range' 14600 100).countP isPrimeSmall = 10 := by decide
private lemma pc_147 : (List.range' 14700 100).countP isPrimeSmall = 14 := by decide
private lemma pc_148 : (List.range' 14800 100).countP isPrimeSmall = 12 := by decide
private lemma pc_149 : (List.range' 14900 100).countP isPrimeSmall = 8 := by decide

private lemma count_0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero Nat.Prime
private lemma count_100 : Nat.count Nat.Prime 100 = 25 := by rw [step_pc 0 100 25 pc_0 (by omega), count_0]
private lemma count_200 : Nat.count Nat.Prime 200 = 46 := by rw [step_pc 100 100 21 pc_1 (by omega), count_100]
private lemma count_300 : Nat.count Nat.Prime 300 = 62 := by rw [step_pc 200 100 16 pc_2 (by omega), count_200]
private lemma count_400 : Nat.count Nat.Prime 400 = 78 := by rw [step_pc 300 100 16 pc_3 (by omega), count_300]
private lemma count_500 : Nat.count Nat.Prime 500 = 95 := by rw [step_pc 400 100 17 pc_4 (by omega), count_400]
private lemma count_600 : Nat.count Nat.Prime 600 = 109 := by rw [step_pc 500 100 14 pc_5 (by omega), count_500]
private lemma count_700 : Nat.count Nat.Prime 700 = 125 := by rw [step_pc 600 100 16 pc_6 (by omega), count_600]
private lemma count_800 : Nat.count Nat.Prime 800 = 139 := by rw [step_pc 700 100 14 pc_7 (by omega), count_700]
private lemma count_900 : Nat.count Nat.Prime 900 = 154 := by rw [step_pc 800 100 15 pc_8 (by omega), count_800]
private lemma count_1000 : Nat.count Nat.Prime 1000 = 168 := by rw [step_pc 900 100 14 pc_9 (by omega), count_900]
private lemma count_1100 : Nat.count Nat.Prime 1100 = 184 := by rw [step_pc 1000 100 16 pc_10 (by omega), count_1000]
private lemma count_1200 : Nat.count Nat.Prime 1200 = 196 := by rw [step_pc 1100 100 12 pc_11 (by omega), count_1100]
private lemma count_1300 : Nat.count Nat.Prime 1300 = 211 := by rw [step_pc 1200 100 15 pc_12 (by omega), count_1200]
private lemma count_1400 : Nat.count Nat.Prime 1400 = 222 := by rw [step_pc 1300 100 11 pc_13 (by omega), count_1300]
private lemma count_1500 : Nat.count Nat.Prime 1500 = 239 := by rw [step_pc 1400 100 17 pc_14 (by omega), count_1400]
private lemma count_1600 : Nat.count Nat.Prime 1600 = 251 := by rw [step_pc 1500 100 12 pc_15 (by omega), count_1500]
private lemma count_1700 : Nat.count Nat.Prime 1700 = 266 := by rw [step_pc 1600 100 15 pc_16 (by omega), count_1600]
private lemma count_1800 : Nat.count Nat.Prime 1800 = 278 := by rw [step_pc 1700 100 12 pc_17 (by omega), count_1700]
private lemma count_1900 : Nat.count Nat.Prime 1900 = 290 := by rw [step_pc 1800 100 12 pc_18 (by omega), count_1800]
private lemma count_2000 : Nat.count Nat.Prime 2000 = 303 := by rw [step_pc 1900 100 13 pc_19 (by omega), count_1900]
private lemma count_2100 : Nat.count Nat.Prime 2100 = 317 := by rw [step_pc 2000 100 14 pc_20 (by omega), count_2000]
private lemma count_2200 : Nat.count Nat.Prime 2200 = 327 := by rw [step_pc 2100 100 10 pc_21 (by omega), count_2100]
private lemma count_2300 : Nat.count Nat.Prime 2300 = 342 := by rw [step_pc 2200 100 15 pc_22 (by omega), count_2200]
private lemma count_2400 : Nat.count Nat.Prime 2400 = 357 := by rw [step_pc 2300 100 15 pc_23 (by omega), count_2300]
private lemma count_2500 : Nat.count Nat.Prime 2500 = 367 := by rw [step_pc 2400 100 10 pc_24 (by omega), count_2400]
private lemma count_2600 : Nat.count Nat.Prime 2600 = 378 := by rw [step_pc 2500 100 11 pc_25 (by omega), count_2500]
private lemma count_2700 : Nat.count Nat.Prime 2700 = 393 := by rw [step_pc 2600 100 15 pc_26 (by omega), count_2600]
private lemma count_2800 : Nat.count Nat.Prime 2800 = 407 := by rw [step_pc 2700 100 14 pc_27 (by omega), count_2700]
private lemma count_2900 : Nat.count Nat.Prime 2900 = 419 := by rw [step_pc 2800 100 12 pc_28 (by omega), count_2800]
private lemma count_3000 : Nat.count Nat.Prime 3000 = 430 := by rw [step_pc 2900 100 11 pc_29 (by omega), count_2900]
private lemma count_3100 : Nat.count Nat.Prime 3100 = 442 := by rw [step_pc 3000 100 12 pc_30 (by omega), count_3000]
private lemma count_3200 : Nat.count Nat.Prime 3200 = 452 := by rw [step_pc 3100 100 10 pc_31 (by omega), count_3100]
private lemma count_3300 : Nat.count Nat.Prime 3300 = 463 := by rw [step_pc 3200 100 11 pc_32 (by omega), count_3200]
private lemma count_3400 : Nat.count Nat.Prime 3400 = 478 := by rw [step_pc 3300 100 15 pc_33 (by omega), count_3300]
private lemma count_3500 : Nat.count Nat.Prime 3500 = 489 := by rw [step_pc 3400 100 11 pc_34 (by omega), count_3400]
private lemma count_3600 : Nat.count Nat.Prime 3600 = 503 := by rw [step_pc 3500 100 14 pc_35 (by omega), count_3500]
private lemma count_3700 : Nat.count Nat.Prime 3700 = 516 := by rw [step_pc 3600 100 13 pc_36 (by omega), count_3600]
private lemma count_3800 : Nat.count Nat.Prime 3800 = 528 := by rw [step_pc 3700 100 12 pc_37 (by omega), count_3700]
private lemma count_3900 : Nat.count Nat.Prime 3900 = 539 := by rw [step_pc 3800 100 11 pc_38 (by omega), count_3800]
private lemma count_4000 : Nat.count Nat.Prime 4000 = 550 := by rw [step_pc 3900 100 11 pc_39 (by omega), count_3900]
private lemma count_4100 : Nat.count Nat.Prime 4100 = 565 := by rw [step_pc 4000 100 15 pc_40 (by omega), count_4000]
private lemma count_4200 : Nat.count Nat.Prime 4200 = 574 := by rw [step_pc 4100 100 9 pc_41 (by omega), count_4100]
private lemma count_4300 : Nat.count Nat.Prime 4300 = 590 := by rw [step_pc 4200 100 16 pc_42 (by omega), count_4200]
private lemma count_4400 : Nat.count Nat.Prime 4400 = 599 := by rw [step_pc 4300 100 9 pc_43 (by omega), count_4300]
private lemma count_4500 : Nat.count Nat.Prime 4500 = 610 := by rw [step_pc 4400 100 11 pc_44 (by omega), count_4400]
private lemma count_4600 : Nat.count Nat.Prime 4600 = 622 := by rw [step_pc 4500 100 12 pc_45 (by omega), count_4500]
private lemma count_4700 : Nat.count Nat.Prime 4700 = 634 := by rw [step_pc 4600 100 12 pc_46 (by omega), count_4600]
private lemma count_4800 : Nat.count Nat.Prime 4800 = 646 := by rw [step_pc 4700 100 12 pc_47 (by omega), count_4700]
private lemma count_4900 : Nat.count Nat.Prime 4900 = 654 := by rw [step_pc 4800 100 8 pc_48 (by omega), count_4800]
private lemma count_5000 : Nat.count Nat.Prime 5000 = 669 := by rw [step_pc 4900 100 15 pc_49 (by omega), count_4900]
private lemma count_5100 : Nat.count Nat.Prime 5100 = 681 := by rw [step_pc 5000 100 12 pc_50 (by omega), count_5000]
private lemma count_5200 : Nat.count Nat.Prime 5200 = 692 := by rw [step_pc 5100 100 11 pc_51 (by omega), count_5100]
private lemma count_5300 : Nat.count Nat.Prime 5300 = 702 := by rw [step_pc 5200 100 10 pc_52 (by omega), count_5200]
private lemma count_5400 : Nat.count Nat.Prime 5400 = 712 := by rw [step_pc 5300 100 10 pc_53 (by omega), count_5300]
private lemma count_5500 : Nat.count Nat.Prime 5500 = 725 := by rw [step_pc 5400 100 13 pc_54 (by omega), count_5400]
private lemma count_5600 : Nat.count Nat.Prime 5600 = 738 := by rw [step_pc 5500 100 13 pc_55 (by omega), count_5500]
private lemma count_5700 : Nat.count Nat.Prime 5700 = 750 := by rw [step_pc 5600 100 12 pc_56 (by omega), count_5600]
private lemma count_5800 : Nat.count Nat.Prime 5800 = 760 := by rw [step_pc 5700 100 10 pc_57 (by omega), count_5700]
private lemma count_5900 : Nat.count Nat.Prime 5900 = 776 := by rw [step_pc 5800 100 16 pc_58 (by omega), count_5800]
private lemma count_6000 : Nat.count Nat.Prime 6000 = 783 := by rw [step_pc 5900 100 7 pc_59 (by omega), count_5900]
private lemma count_6100 : Nat.count Nat.Prime 6100 = 795 := by rw [step_pc 6000 100 12 pc_60 (by omega), count_6000]
private lemma count_6200 : Nat.count Nat.Prime 6200 = 806 := by rw [step_pc 6100 100 11 pc_61 (by omega), count_6100]
private lemma count_6300 : Nat.count Nat.Prime 6300 = 819 := by rw [step_pc 6200 100 13 pc_62 (by omega), count_6200]
private lemma count_6400 : Nat.count Nat.Prime 6400 = 834 := by rw [step_pc 6300 100 15 pc_63 (by omega), count_6300]
private lemma count_6500 : Nat.count Nat.Prime 6500 = 842 := by rw [step_pc 6400 100 8 pc_64 (by omega), count_6400]
private lemma count_6600 : Nat.count Nat.Prime 6600 = 853 := by rw [step_pc 6500 100 11 pc_65 (by omega), count_6500]
private lemma count_6700 : Nat.count Nat.Prime 6700 = 863 := by rw [step_pc 6600 100 10 pc_66 (by omega), count_6600]
private lemma count_6800 : Nat.count Nat.Prime 6800 = 875 := by rw [step_pc 6700 100 12 pc_67 (by omega), count_6700]
private lemma count_6900 : Nat.count Nat.Prime 6900 = 887 := by rw [step_pc 6800 100 12 pc_68 (by omega), count_6800]
private lemma count_7000 : Nat.count Nat.Prime 7000 = 900 := by rw [step_pc 6900 100 13 pc_69 (by omega), count_6900]
private lemma count_7100 : Nat.count Nat.Prime 7100 = 909 := by rw [step_pc 7000 100 9 pc_70 (by omega), count_7000]
private lemma count_7200 : Nat.count Nat.Prime 7200 = 919 := by rw [step_pc 7100 100 10 pc_71 (by omega), count_7100]
private lemma count_7300 : Nat.count Nat.Prime 7300 = 930 := by rw [step_pc 7200 100 11 pc_72 (by omega), count_7200]
private lemma count_7400 : Nat.count Nat.Prime 7400 = 939 := by rw [step_pc 7300 100 9 pc_73 (by omega), count_7300]
private lemma count_7500 : Nat.count Nat.Prime 7500 = 950 := by rw [step_pc 7400 100 11 pc_74 (by omega), count_7400]
private lemma count_7600 : Nat.count Nat.Prime 7600 = 965 := by rw [step_pc 7500 100 15 pc_75 (by omega), count_7500]
private lemma count_7700 : Nat.count Nat.Prime 7700 = 977 := by rw [step_pc 7600 100 12 pc_76 (by omega), count_7600]
private lemma count_7800 : Nat.count Nat.Prime 7800 = 987 := by rw [step_pc 7700 100 10 pc_77 (by omega), count_7700]
private lemma count_7900 : Nat.count Nat.Prime 7900 = 997 := by rw [step_pc 7800 100 10 pc_78 (by omega), count_7800]
private lemma count_8000 : Nat.count Nat.Prime 8000 = 1007 := by rw [step_pc 7900 100 10 pc_79 (by omega), count_7900]
private lemma count_8100 : Nat.count Nat.Prime 8100 = 1018 := by rw [step_pc 8000 100 11 pc_80 (by omega), count_8000]
private lemma count_8200 : Nat.count Nat.Prime 8200 = 1028 := by rw [step_pc 8100 100 10 pc_81 (by omega), count_8100]
private lemma count_8300 : Nat.count Nat.Prime 8300 = 1042 := by rw [step_pc 8200 100 14 pc_82 (by omega), count_8200]
private lemma count_8400 : Nat.count Nat.Prime 8400 = 1051 := by rw [step_pc 8300 100 9 pc_83 (by omega), count_8300]
private lemma count_8500 : Nat.count Nat.Prime 8500 = 1059 := by rw [step_pc 8400 100 8 pc_84 (by omega), count_8400]
private lemma count_8600 : Nat.count Nat.Prime 8600 = 1071 := by rw [step_pc 8500 100 12 pc_85 (by omega), count_8500]
private lemma count_8700 : Nat.count Nat.Prime 8700 = 1084 := by rw [step_pc 8600 100 13 pc_86 (by omega), count_8600]
private lemma count_8800 : Nat.count Nat.Prime 8800 = 1095 := by rw [step_pc 8700 100 11 pc_87 (by omega), count_8700]
private lemma count_8900 : Nat.count Nat.Prime 8900 = 1108 := by rw [step_pc 8800 100 13 pc_88 (by omega), count_8800]
private lemma count_9000 : Nat.count Nat.Prime 9000 = 1117 := by rw [step_pc 8900 100 9 pc_89 (by omega), count_8900]
private lemma count_9100 : Nat.count Nat.Prime 9100 = 1128 := by rw [step_pc 9000 100 11 pc_90 (by omega), count_9000]
private lemma count_9200 : Nat.count Nat.Prime 9200 = 1140 := by rw [step_pc 9100 100 12 pc_91 (by omega), count_9100]
private lemma count_9300 : Nat.count Nat.Prime 9300 = 1151 := by rw [step_pc 9200 100 11 pc_92 (by omega), count_9200]
private lemma count_9400 : Nat.count Nat.Prime 9400 = 1162 := by rw [step_pc 9300 100 11 pc_93 (by omega), count_9300]
private lemma count_9500 : Nat.count Nat.Prime 9500 = 1177 := by rw [step_pc 9400 100 15 pc_94 (by omega), count_9400]
private lemma count_9600 : Nat.count Nat.Prime 9600 = 1184 := by rw [step_pc 9500 100 7 pc_95 (by omega), count_9500]
private lemma count_9700 : Nat.count Nat.Prime 9700 = 1197 := by rw [step_pc 9600 100 13 pc_96 (by omega), count_9600]
private lemma count_9800 : Nat.count Nat.Prime 9800 = 1208 := by rw [step_pc 9700 100 11 pc_97 (by omega), count_9700]
private lemma count_9900 : Nat.count Nat.Prime 9900 = 1220 := by rw [step_pc 9800 100 12 pc_98 (by omega), count_9800]
private lemma count_10000 : Nat.count Nat.Prime 10000 = 1229 := by rw [step_pc 9900 100 9 pc_99 (by omega), count_9900]
private lemma count_10100 : Nat.count Nat.Prime 10100 = 1240 := by rw [step_pc 10000 100 11 pc_100 (by omega), count_10000]
private lemma count_10200 : Nat.count Nat.Prime 10200 = 1252 := by rw [step_pc 10100 100 12 pc_101 (by omega), count_10100]
private lemma count_10300 : Nat.count Nat.Prime 10300 = 1262 := by rw [step_pc 10200 100 10 pc_102 (by omega), count_10200]
private lemma count_10400 : Nat.count Nat.Prime 10400 = 1274 := by rw [step_pc 10300 100 12 pc_103 (by omega), count_10300]
private lemma count_10500 : Nat.count Nat.Prime 10500 = 1284 := by rw [step_pc 10400 100 10 pc_104 (by omega), count_10400]
private lemma count_10600 : Nat.count Nat.Prime 10600 = 1292 := by rw [step_pc 10500 100 8 pc_105 (by omega), count_10500]
private lemma count_10700 : Nat.count Nat.Prime 10700 = 1304 := by rw [step_pc 10600 100 12 pc_106 (by omega), count_10600]
private lemma count_10800 : Nat.count Nat.Prime 10800 = 1315 := by rw [step_pc 10700 100 11 pc_107 (by omega), count_10700]
private lemma count_10900 : Nat.count Nat.Prime 10900 = 1325 := by rw [step_pc 10800 100 10 pc_108 (by omega), count_10800]
private lemma count_11000 : Nat.count Nat.Prime 11000 = 1335 := by rw [step_pc 10900 100 10 pc_109 (by omega), count_10900]
private lemma count_11100 : Nat.count Nat.Prime 11100 = 1345 := by rw [step_pc 11000 100 10 pc_110 (by omega), count_11000]
private lemma count_11200 : Nat.count Nat.Prime 11200 = 1356 := by rw [step_pc 11100 100 11 pc_111 (by omega), count_11100]
private lemma count_11300 : Nat.count Nat.Prime 11300 = 1366 := by rw [step_pc 11200 100 10 pc_112 (by omega), count_11200]
private lemma count_11400 : Nat.count Nat.Prime 11400 = 1376 := by rw [step_pc 11300 100 10 pc_113 (by omega), count_11300]
private lemma count_11500 : Nat.count Nat.Prime 11500 = 1387 := by rw [step_pc 11400 100 11 pc_114 (by omega), count_11400]
private lemma count_11600 : Nat.count Nat.Prime 11600 = 1396 := by rw [step_pc 11500 100 9 pc_115 (by omega), count_11500]
private lemma count_11700 : Nat.count Nat.Prime 11700 = 1404 := by rw [step_pc 11600 100 8 pc_116 (by omega), count_11600]
private lemma count_11800 : Nat.count Nat.Prime 11800 = 1413 := by rw [step_pc 11700 100 9 pc_117 (by omega), count_11700]
private lemma count_11900 : Nat.count Nat.Prime 11900 = 1425 := by rw [step_pc 11800 100 12 pc_118 (by omega), count_11800]
private lemma count_12000 : Nat.count Nat.Prime 12000 = 1438 := by rw [step_pc 11900 100 13 pc_119 (by omega), count_11900]
private lemma count_12100 : Nat.count Nat.Prime 12100 = 1447 := by rw [step_pc 12000 100 9 pc_120 (by omega), count_12000]
private lemma count_12200 : Nat.count Nat.Prime 12200 = 1458 := by rw [step_pc 12100 100 11 pc_121 (by omega), count_12100]
private lemma count_12300 : Nat.count Nat.Prime 12300 = 1470 := by rw [step_pc 12200 100 12 pc_122 (by omega), count_12200]
private lemma count_12400 : Nat.count Nat.Prime 12400 = 1479 := by rw [step_pc 12300 100 9 pc_123 (by omega), count_12300]
private lemma count_12500 : Nat.count Nat.Prime 12500 = 1492 := by rw [step_pc 12400 100 13 pc_124 (by omega), count_12400]
private lemma count_12600 : Nat.count Nat.Prime 12600 = 1504 := by rw [step_pc 12500 100 12 pc_125 (by omega), count_12500]
private lemma count_12700 : Nat.count Nat.Prime 12700 = 1516 := by rw [step_pc 12600 100 12 pc_126 (by omega), count_12600]
private lemma count_12800 : Nat.count Nat.Prime 12800 = 1526 := by rw [step_pc 12700 100 10 pc_127 (by omega), count_12700]
private lemma count_12900 : Nat.count Nat.Prime 12900 = 1535 := by rw [step_pc 12800 100 9 pc_128 (by omega), count_12800]
private lemma count_13000 : Nat.count Nat.Prime 13000 = 1547 := by rw [step_pc 12900 100 12 pc_129 (by omega), count_12900]
private lemma count_13100 : Nat.count Nat.Prime 13100 = 1558 := by rw [step_pc 13000 100 11 pc_130 (by omega), count_13000]
private lemma count_13200 : Nat.count Nat.Prime 13200 = 1570 := by rw [step_pc 13100 100 12 pc_131 (by omega), count_13100]
private lemma count_13300 : Nat.count Nat.Prime 13300 = 1579 := by rw [step_pc 13200 100 9 pc_132 (by omega), count_13200]
private lemma count_13400 : Nat.count Nat.Prime 13400 = 1589 := by rw [step_pc 13300 100 10 pc_133 (by omega), count_13300]
private lemma count_13500 : Nat.count Nat.Prime 13500 = 1600 := by rw [step_pc 13400 100 11 pc_134 (by omega), count_13400]
private lemma count_13600 : Nat.count Nat.Prime 13600 = 1608 := by rw [step_pc 13500 100 8 pc_135 (by omega), count_13500]
private lemma count_13700 : Nat.count Nat.Prime 13700 = 1620 := by rw [step_pc 13600 100 12 pc_136 (by omega), count_13600]
private lemma count_13800 : Nat.count Nat.Prime 13800 = 1632 := by rw [step_pc 13700 100 12 pc_137 (by omega), count_13700]
private lemma count_13900 : Nat.count Nat.Prime 13900 = 1641 := by rw [step_pc 13800 100 9 pc_138 (by omega), count_13800]
private lemma count_14000 : Nat.count Nat.Prime 14000 = 1652 := by rw [step_pc 13900 100 11 pc_139 (by omega), count_13900]
private lemma count_14100 : Nat.count Nat.Prime 14100 = 1662 := by rw [step_pc 14000 100 10 pc_140 (by omega), count_14000]
private lemma count_14200 : Nat.count Nat.Prime 14200 = 1670 := by rw [step_pc 14100 100 8 pc_141 (by omega), count_14100]
private lemma count_14300 : Nat.count Nat.Prime 14300 = 1677 := by rw [step_pc 14200 100 7 pc_142 (by omega), count_14200]
private lemma count_14400 : Nat.count Nat.Prime 14400 = 1686 := by rw [step_pc 14300 100 9 pc_143 (by omega), count_14300]
private lemma count_14500 : Nat.count Nat.Prime 14500 = 1698 := by rw [step_pc 14400 100 12 pc_144 (by omega), count_14400]
private lemma count_14600 : Nat.count Nat.Prime 14600 = 1710 := by rw [step_pc 14500 100 12 pc_145 (by omega), count_14500]
private lemma count_14700 : Nat.count Nat.Prime 14700 = 1720 := by rw [step_pc 14600 100 10 pc_146 (by omega), count_14600]
private lemma count_14800 : Nat.count Nat.Prime 14800 = 1734 := by rw [step_pc 14700 100 14 pc_147 (by omega), count_14700]
private lemma count_14900 : Nat.count Nat.Prime 14900 = 1746 := by rw [step_pc 14800 100 12 pc_148 (by omega), count_14800]
private lemma count_15000 : Nat.count Nat.Prime 15000 = 1754 := by rw [step_pc 14900 100 8 pc_149 (by omega), count_14900]

private def blks : List ℕ := [0, 25, 46, 62, 78, 95, 109, 125, 139, 154, 168, 184, 196, 211, 222, 239, 251, 266, 278, 290, 303, 317, 327, 342, 357, 367, 378, 393, 407, 419, 430, 442, 452, 463, 478, 489, 503, 516, 528, 539, 550, 565, 574, 590, 599, 610, 622, 634, 646, 654, 669, 681, 692, 702, 712, 725, 738, 750, 760, 776, 783, 795, 806, 819, 834, 842, 853, 863, 875, 887, 900, 909, 919, 930, 939, 950, 965, 977, 987, 997, 1007, 1018, 1028, 1042, 1051, 1059, 1071, 1084, 1095, 1108, 1117, 1128, 1140, 1151, 1162, 1177, 1184, 1197, 1208, 1220, 1229, 1240, 1252, 1262, 1274, 1284, 1292, 1304, 1315, 1325, 1335, 1345, 1356, 1366, 1376, 1387, 1396, 1404, 1413, 1425, 1438, 1447, 1458, 1470, 1479, 1492, 1504, 1516, 1526, 1535, 1547, 1558, 1570, 1579, 1589, 1600, 1608, 1620, 1632, 1641, 1652, 1662, 1670, 1677, 1686, 1698, 1710, 1720, 1734, 1746, 1754]

private lemma count_blk (b : ℕ) (hb : b ≤ 150) : Nat.count Nat.Prime (100 * b) = blks.getD b 0 := by
  interval_cases b
  · rw [show 100 * 0 = 0 by norm_num]; exact count_0
  · rw [show 100 * 1 = 100 by norm_num]; exact count_100
  · rw [show 100 * 2 = 200 by norm_num]; exact count_200
  · rw [show 100 * 3 = 300 by norm_num]; exact count_300
  · rw [show 100 * 4 = 400 by norm_num]; exact count_400
  · rw [show 100 * 5 = 500 by norm_num]; exact count_500
  · rw [show 100 * 6 = 600 by norm_num]; exact count_600
  · rw [show 100 * 7 = 700 by norm_num]; exact count_700
  · rw [show 100 * 8 = 800 by norm_num]; exact count_800
  · rw [show 100 * 9 = 900 by norm_num]; exact count_900
  · rw [show 100 * 10 = 1000 by norm_num]; exact count_1000
  · rw [show 100 * 11 = 1100 by norm_num]; exact count_1100
  · rw [show 100 * 12 = 1200 by norm_num]; exact count_1200
  · rw [show 100 * 13 = 1300 by norm_num]; exact count_1300
  · rw [show 100 * 14 = 1400 by norm_num]; exact count_1400
  · rw [show 100 * 15 = 1500 by norm_num]; exact count_1500
  · rw [show 100 * 16 = 1600 by norm_num]; exact count_1600
  · rw [show 100 * 17 = 1700 by norm_num]; exact count_1700
  · rw [show 100 * 18 = 1800 by norm_num]; exact count_1800
  · rw [show 100 * 19 = 1900 by norm_num]; exact count_1900
  · rw [show 100 * 20 = 2000 by norm_num]; exact count_2000
  · rw [show 100 * 21 = 2100 by norm_num]; exact count_2100
  · rw [show 100 * 22 = 2200 by norm_num]; exact count_2200
  · rw [show 100 * 23 = 2300 by norm_num]; exact count_2300
  · rw [show 100 * 24 = 2400 by norm_num]; exact count_2400
  · rw [show 100 * 25 = 2500 by norm_num]; exact count_2500
  · rw [show 100 * 26 = 2600 by norm_num]; exact count_2600
  · rw [show 100 * 27 = 2700 by norm_num]; exact count_2700
  · rw [show 100 * 28 = 2800 by norm_num]; exact count_2800
  · rw [show 100 * 29 = 2900 by norm_num]; exact count_2900
  · rw [show 100 * 30 = 3000 by norm_num]; exact count_3000
  · rw [show 100 * 31 = 3100 by norm_num]; exact count_3100
  · rw [show 100 * 32 = 3200 by norm_num]; exact count_3200
  · rw [show 100 * 33 = 3300 by norm_num]; exact count_3300
  · rw [show 100 * 34 = 3400 by norm_num]; exact count_3400
  · rw [show 100 * 35 = 3500 by norm_num]; exact count_3500
  · rw [show 100 * 36 = 3600 by norm_num]; exact count_3600
  · rw [show 100 * 37 = 3700 by norm_num]; exact count_3700
  · rw [show 100 * 38 = 3800 by norm_num]; exact count_3800
  · rw [show 100 * 39 = 3900 by norm_num]; exact count_3900
  · rw [show 100 * 40 = 4000 by norm_num]; exact count_4000
  · rw [show 100 * 41 = 4100 by norm_num]; exact count_4100
  · rw [show 100 * 42 = 4200 by norm_num]; exact count_4200
  · rw [show 100 * 43 = 4300 by norm_num]; exact count_4300
  · rw [show 100 * 44 = 4400 by norm_num]; exact count_4400
  · rw [show 100 * 45 = 4500 by norm_num]; exact count_4500
  · rw [show 100 * 46 = 4600 by norm_num]; exact count_4600
  · rw [show 100 * 47 = 4700 by norm_num]; exact count_4700
  · rw [show 100 * 48 = 4800 by norm_num]; exact count_4800
  · rw [show 100 * 49 = 4900 by norm_num]; exact count_4900
  · rw [show 100 * 50 = 5000 by norm_num]; exact count_5000
  · rw [show 100 * 51 = 5100 by norm_num]; exact count_5100
  · rw [show 100 * 52 = 5200 by norm_num]; exact count_5200
  · rw [show 100 * 53 = 5300 by norm_num]; exact count_5300
  · rw [show 100 * 54 = 5400 by norm_num]; exact count_5400
  · rw [show 100 * 55 = 5500 by norm_num]; exact count_5500
  · rw [show 100 * 56 = 5600 by norm_num]; exact count_5600
  · rw [show 100 * 57 = 5700 by norm_num]; exact count_5700
  · rw [show 100 * 58 = 5800 by norm_num]; exact count_5800
  · rw [show 100 * 59 = 5900 by norm_num]; exact count_5900
  · rw [show 100 * 60 = 6000 by norm_num]; exact count_6000
  · rw [show 100 * 61 = 6100 by norm_num]; exact count_6100
  · rw [show 100 * 62 = 6200 by norm_num]; exact count_6200
  · rw [show 100 * 63 = 6300 by norm_num]; exact count_6300
  · rw [show 100 * 64 = 6400 by norm_num]; exact count_6400
  · rw [show 100 * 65 = 6500 by norm_num]; exact count_6500
  · rw [show 100 * 66 = 6600 by norm_num]; exact count_6600
  · rw [show 100 * 67 = 6700 by norm_num]; exact count_6700
  · rw [show 100 * 68 = 6800 by norm_num]; exact count_6800
  · rw [show 100 * 69 = 6900 by norm_num]; exact count_6900
  · rw [show 100 * 70 = 7000 by norm_num]; exact count_7000
  · rw [show 100 * 71 = 7100 by norm_num]; exact count_7100
  · rw [show 100 * 72 = 7200 by norm_num]; exact count_7200
  · rw [show 100 * 73 = 7300 by norm_num]; exact count_7300
  · rw [show 100 * 74 = 7400 by norm_num]; exact count_7400
  · rw [show 100 * 75 = 7500 by norm_num]; exact count_7500
  · rw [show 100 * 76 = 7600 by norm_num]; exact count_7600
  · rw [show 100 * 77 = 7700 by norm_num]; exact count_7700
  · rw [show 100 * 78 = 7800 by norm_num]; exact count_7800
  · rw [show 100 * 79 = 7900 by norm_num]; exact count_7900
  · rw [show 100 * 80 = 8000 by norm_num]; exact count_8000
  · rw [show 100 * 81 = 8100 by norm_num]; exact count_8100
  · rw [show 100 * 82 = 8200 by norm_num]; exact count_8200
  · rw [show 100 * 83 = 8300 by norm_num]; exact count_8300
  · rw [show 100 * 84 = 8400 by norm_num]; exact count_8400
  · rw [show 100 * 85 = 8500 by norm_num]; exact count_8500
  · rw [show 100 * 86 = 8600 by norm_num]; exact count_8600
  · rw [show 100 * 87 = 8700 by norm_num]; exact count_8700
  · rw [show 100 * 88 = 8800 by norm_num]; exact count_8800
  · rw [show 100 * 89 = 8900 by norm_num]; exact count_8900
  · rw [show 100 * 90 = 9000 by norm_num]; exact count_9000
  · rw [show 100 * 91 = 9100 by norm_num]; exact count_9100
  · rw [show 100 * 92 = 9200 by norm_num]; exact count_9200
  · rw [show 100 * 93 = 9300 by norm_num]; exact count_9300
  · rw [show 100 * 94 = 9400 by norm_num]; exact count_9400
  · rw [show 100 * 95 = 9500 by norm_num]; exact count_9500
  · rw [show 100 * 96 = 9600 by norm_num]; exact count_9600
  · rw [show 100 * 97 = 9700 by norm_num]; exact count_9700
  · rw [show 100 * 98 = 9800 by norm_num]; exact count_9800
  · rw [show 100 * 99 = 9900 by norm_num]; exact count_9900
  · rw [show 100 * 100 = 10000 by norm_num]; exact count_10000
  · rw [show 100 * 101 = 10100 by norm_num]; exact count_10100
  · rw [show 100 * 102 = 10200 by norm_num]; exact count_10200
  · rw [show 100 * 103 = 10300 by norm_num]; exact count_10300
  · rw [show 100 * 104 = 10400 by norm_num]; exact count_10400
  · rw [show 100 * 105 = 10500 by norm_num]; exact count_10500
  · rw [show 100 * 106 = 10600 by norm_num]; exact count_10600
  · rw [show 100 * 107 = 10700 by norm_num]; exact count_10700
  · rw [show 100 * 108 = 10800 by norm_num]; exact count_10800
  · rw [show 100 * 109 = 10900 by norm_num]; exact count_10900
  · rw [show 100 * 110 = 11000 by norm_num]; exact count_11000
  · rw [show 100 * 111 = 11100 by norm_num]; exact count_11100
  · rw [show 100 * 112 = 11200 by norm_num]; exact count_11200
  · rw [show 100 * 113 = 11300 by norm_num]; exact count_11300
  · rw [show 100 * 114 = 11400 by norm_num]; exact count_11400
  · rw [show 100 * 115 = 11500 by norm_num]; exact count_11500
  · rw [show 100 * 116 = 11600 by norm_num]; exact count_11600
  · rw [show 100 * 117 = 11700 by norm_num]; exact count_11700
  · rw [show 100 * 118 = 11800 by norm_num]; exact count_11800
  · rw [show 100 * 119 = 11900 by norm_num]; exact count_11900
  · rw [show 100 * 120 = 12000 by norm_num]; exact count_12000
  · rw [show 100 * 121 = 12100 by norm_num]; exact count_12100
  · rw [show 100 * 122 = 12200 by norm_num]; exact count_12200
  · rw [show 100 * 123 = 12300 by norm_num]; exact count_12300
  · rw [show 100 * 124 = 12400 by norm_num]; exact count_12400
  · rw [show 100 * 125 = 12500 by norm_num]; exact count_12500
  · rw [show 100 * 126 = 12600 by norm_num]; exact count_12600
  · rw [show 100 * 127 = 12700 by norm_num]; exact count_12700
  · rw [show 100 * 128 = 12800 by norm_num]; exact count_12800
  · rw [show 100 * 129 = 12900 by norm_num]; exact count_12900
  · rw [show 100 * 130 = 13000 by norm_num]; exact count_13000
  · rw [show 100 * 131 = 13100 by norm_num]; exact count_13100
  · rw [show 100 * 132 = 13200 by norm_num]; exact count_13200
  · rw [show 100 * 133 = 13300 by norm_num]; exact count_13300
  · rw [show 100 * 134 = 13400 by norm_num]; exact count_13400
  · rw [show 100 * 135 = 13500 by norm_num]; exact count_13500
  · rw [show 100 * 136 = 13600 by norm_num]; exact count_13600
  · rw [show 100 * 137 = 13700 by norm_num]; exact count_13700
  · rw [show 100 * 138 = 13800 by norm_num]; exact count_13800
  · rw [show 100 * 139 = 13900 by norm_num]; exact count_13900
  · rw [show 100 * 140 = 14000 by norm_num]; exact count_14000
  · rw [show 100 * 141 = 14100 by norm_num]; exact count_14100
  · rw [show 100 * 142 = 14200 by norm_num]; exact count_14200
  · rw [show 100 * 143 = 14300 by norm_num]; exact count_14300
  · rw [show 100 * 144 = 14400 by norm_num]; exact count_14400
  · rw [show 100 * 145 = 14500 by norm_num]; exact count_14500
  · rw [show 100 * 146 = 14600 by norm_num]; exact count_14600
  · rw [show 100 * 147 = 14700 by norm_num]; exact count_14700
  · rw [show 100 * 148 = 14800 by norm_num]; exact count_14800
  · rw [show 100 * 149 = 14900 by norm_num]; exact count_14900
  · rw [show 100 * 150 = 15000 by norm_num]; exact count_15000

private def cp0 : List ℕ := [37984169, 38107529, 38612501, 38701097, 39143837, 39325697, 39853057, 39904589, 39933977, 40336217, 40385273, 40538497, 40691657, 41117437, 41591201, 42133097, 42523457, 42972109, 43052693, 43176097, 43178141, 43257653, 43385737, 43864049, 44016353, 44209769, 44394257, 44422409, 44721737, 44742977, 44981081, 45577837, 45817637, 45941801, 46018673, 46361417, 46489337, 46751297, 46823617, 46893641]
private lemma pm0 {q : ℕ} (hq : q ∈ cp0) : q.Prime := by
  simp only [cp0, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_37984169
  · exact pr_38107529
  · exact pr_38612501
  · exact pr_38701097
  · exact pr_39143837
  · exact pr_39325697
  · exact pr_39853057
  · exact pr_39904589
  · exact pr_39933977
  · exact pr_40336217
  · exact pr_40385273
  · exact pr_40538497
  · exact pr_40691657
  · exact pr_41117437
  · exact pr_41591201
  · exact pr_42133097
  · exact pr_42523457
  · exact pr_42972109
  · exact pr_43052693
  · exact pr_43176097
  · exact pr_43178141
  · exact pr_43257653
  · exact pr_43385737
  · exact pr_43864049
  · exact pr_44016353
  · exact pr_44209769
  · exact pr_44394257
  · exact pr_44422409
  · exact pr_44721737
  · exact pr_44742977
  · exact pr_44981081
  · exact pr_45577837
  · exact pr_45817637
  · exact pr_45941801
  · exact pr_46018673
  · exact pr_46361417
  · exact pr_46489337
  · exact pr_46751297
  · exact pr_46823617
  · exact pr_46893641
private def cp1 : List ℕ := [46901489, 46965533, 47000957, 47014697, 47411789, 47706749, 47712433, 48141377, 49042913, 49253537, 49547777, 49647617, 49800593, 49827353, 50112497, 50243273, 50400437, 50800853, 50812913, 50893541, 50945977, 51136817, 51767393, 51784637, 51874049, 51997313, 52002877, 52052513, 52247917, 52258457, 52703909, 52755737, 52921853, 52995857, 53020217, 53370113, 53399693, 53508569, 53650313, 53682913]
private lemma pm1 {q : ℕ} (hq : q ∈ cp1) : q.Prime := by
  simp only [cp1, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_46901489
  · exact pr_46965533
  · exact pr_47000957
  · exact pr_47014697
  · exact pr_47411789
  · exact pr_47706749
  · exact pr_47712433
  · exact pr_48141377
  · exact pr_49042913
  · exact pr_49253537
  · exact pr_49547777
  · exact pr_49647617
  · exact pr_49800593
  · exact pr_49827353
  · exact pr_50112497
  · exact pr_50243273
  · exact pr_50400437
  · exact pr_50800853
  · exact pr_50812913
  · exact pr_50893541
  · exact pr_50945977
  · exact pr_51136817
  · exact pr_51767393
  · exact pr_51784637
  · exact pr_51874049
  · exact pr_51997313
  · exact pr_52002877
  · exact pr_52052513
  · exact pr_52247917
  · exact pr_52258457
  · exact pr_52703909
  · exact pr_52755737
  · exact pr_52921853
  · exact pr_52995857
  · exact pr_53020217
  · exact pr_53370113
  · exact pr_53399693
  · exact pr_53508569
  · exact pr_53650313
  · exact pr_53682913
private def cp2 : List ℕ := [53957789, 54586097, 54670817, 54779009, 55223489, 55550633, 55780817, 55818449, 55907129, 55975433, 55983821, 56018449, 56101337, 56125361, 56202281, 56942857, 57622529, 57623537, 57684401, 57772097, 57812333, 58060313, 58211537, 58226537, 58379753, 58405673, 58912013, 59552057, 59638097, 59693969, 60071657, 60161033, 60170557, 60221233, 60276893, 60458009, 60483833, 60486893, 60677377, 60969457]
private lemma pm2 {q : ℕ} (hq : q ∈ cp2) : q.Prime := by
  simp only [cp2, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_53957789
  · exact pr_54586097
  · exact pr_54670817
  · exact pr_54779009
  · exact pr_55223489
  · exact pr_55550633
  · exact pr_55780817
  · exact pr_55818449
  · exact pr_55907129
  · exact pr_55975433
  · exact pr_55983821
  · exact pr_56018449
  · exact pr_56101337
  · exact pr_56125361
  · exact pr_56202281
  · exact pr_56942857
  · exact pr_57622529
  · exact pr_57623537
  · exact pr_57684401
  · exact pr_57772097
  · exact pr_57812333
  · exact pr_58060313
  · exact pr_58211537
  · exact pr_58226537
  · exact pr_58379753
  · exact pr_58405673
  · exact pr_58912013
  · exact pr_59552057
  · exact pr_59638097
  · exact pr_59693969
  · exact pr_60071657
  · exact pr_60161033
  · exact pr_60170557
  · exact pr_60221233
  · exact pr_60276893
  · exact pr_60458009
  · exact pr_60483833
  · exact pr_60486893
  · exact pr_60677377
  · exact pr_60969457
private def cp3 : List ℕ := [61092077, 61172777, 61522193, 61610177, 61701293, 61795313, 61860737, 61926857, 62341277, 62781473, 62962037, 63022229, 63075613, 63184897, 63276001, 63485777, 63486701, 63662609, 64076237, 64151993, 64191377, 64200457, 64206173, 64363613, 64432289, 65180729, 65262833, 65279657, 65297657, 65378737, 65434049, 65608637, 65817209, 65940353, 66089729, 66140513, 66234997, 66310529, 66316073, 66508193]
private lemma pm3 {q : ℕ} (hq : q ∈ cp3) : q.Prime := by
  simp only [cp3, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_61092077
  · exact pr_61172777
  · exact pr_61522193
  · exact pr_61610177
  · exact pr_61701293
  · exact pr_61795313
  · exact pr_61860737
  · exact pr_61926857
  · exact pr_62341277
  · exact pr_62781473
  · exact pr_62962037
  · exact pr_63022229
  · exact pr_63075613
  · exact pr_63184897
  · exact pr_63276001
  · exact pr_63485777
  · exact pr_63486701
  · exact pr_63662609
  · exact pr_64076237
  · exact pr_64151993
  · exact pr_64191377
  · exact pr_64200457
  · exact pr_64206173
  · exact pr_64363613
  · exact pr_64432289
  · exact pr_65180729
  · exact pr_65262833
  · exact pr_65279657
  · exact pr_65297657
  · exact pr_65378737
  · exact pr_65434049
  · exact pr_65608637
  · exact pr_65817209
  · exact pr_65940353
  · exact pr_66089729
  · exact pr_66140513
  · exact pr_66234997
  · exact pr_66310529
  · exact pr_66316073
  · exact pr_66508193
private def cp4 : List ℕ := [66557549, 66631673, 66670273, 67092737, 67331393, 67475209, 67964297, 67979137, 67990457, 68298557, 68378273, 68892073, 68915129, 69270353, 69387089, 69447593, 69729329, 69929513, 70040417, 70132289, 70133621, 70172273, 70192769, 70375337, 70404353, 70814089, 70879577, 70923577, 70959677, 71000717, 71048297, 71175817, 71341849, 72007829, 72063977, 72537629, 72562037, 72610397, 72872497, 73420993]
private lemma pm4 {q : ℕ} (hq : q ∈ cp4) : q.Prime := by
  simp only [cp4, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_66557549
  · exact pr_66631673
  · exact pr_66670273
  · exact pr_67092737
  · exact pr_67331393
  · exact pr_67475209
  · exact pr_67964297
  · exact pr_67979137
  · exact pr_67990457
  · exact pr_68298557
  · exact pr_68378273
  · exact pr_68892073
  · exact pr_68915129
  · exact pr_69270353
  · exact pr_69387089
  · exact pr_69447593
  · exact pr_69729329
  · exact pr_69929513
  · exact pr_70040417
  · exact pr_70132289
  · exact pr_70133621
  · exact pr_70172273
  · exact pr_70192769
  · exact pr_70375337
  · exact pr_70404353
  · exact pr_70814089
  · exact pr_70879577
  · exact pr_70923577
  · exact pr_70959677
  · exact pr_71000717
  · exact pr_71048297
  · exact pr_71175817
  · exact pr_71341849
  · exact pr_72007829
  · exact pr_72063977
  · exact pr_72537629
  · exact pr_72562037
  · exact pr_72610397
  · exact pr_72872497
  · exact pr_73420993
private def cp5 : List ℕ := [73628081, 73656329, 73689689, 73798273, 73879937, 73991297, 74459897, 74504609, 74516129, 74694461, 74738561, 74943377, 74969309, 75033473, 75331769, 75599933, 76091693, 76165597, 76485037, 76694369, 76826609, 76915121, 76933477, 77080097, 77127497, 77524493, 77564849, 77838217, 78153473, 78202757, 78232853, 78423197, 78777577, 78826493, 78938417, 78943961, 79085081, 79256237, 79256273, 79467593]
private lemma pm5 {q : ℕ} (hq : q ∈ cp5) : q.Prime := by
  simp only [cp5, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_73628081
  · exact pr_73656329
  · exact pr_73689689
  · exact pr_73798273
  · exact pr_73879937
  · exact pr_73991297
  · exact pr_74459897
  · exact pr_74504609
  · exact pr_74516129
  · exact pr_74694461
  · exact pr_74738561
  · exact pr_74943377
  · exact pr_74969309
  · exact pr_75033473
  · exact pr_75331769
  · exact pr_75599933
  · exact pr_76091693
  · exact pr_76165597
  · exact pr_76485037
  · exact pr_76694369
  · exact pr_76826609
  · exact pr_76915121
  · exact pr_76933477
  · exact pr_77080097
  · exact pr_77127497
  · exact pr_77524493
  · exact pr_77564849
  · exact pr_77838217
  · exact pr_78153473
  · exact pr_78202757
  · exact pr_78232853
  · exact pr_78423197
  · exact pr_78777577
  · exact pr_78826493
  · exact pr_78938417
  · exact pr_78943961
  · exact pr_79085081
  · exact pr_79256237
  · exact pr_79256273
  · exact pr_79467593
private def cp6 : List ℕ := [79468577, 79554173, 79607201, 80459273, 80641889, 80885249, 81337001, 81539873, 81807533, 82444937, 82711229, 83053697, 83131277, 83244233, 83380373, 83633393, 83698457, 83885537, 83950337, 84171797, 84291017, 84515357, 84749849, 84984437, 85309409, 85452449, 85570721, 85782889, 85852049, 86035073, 86163457, 86175689, 86898569, 87080153, 87405401, 87978929, 88296449, 88387001, 88416413, 88708889]
private lemma pm6 {q : ℕ} (hq : q ∈ cp6) : q.Prime := by
  simp only [cp6, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_79468577
  · exact pr_79554173
  · exact pr_79607201
  · exact pr_80459273
  · exact pr_80641889
  · exact pr_80885249
  · exact pr_81337001
  · exact pr_81539873
  · exact pr_81807533
  · exact pr_82444937
  · exact pr_82711229
  · exact pr_83053697
  · exact pr_83131277
  · exact pr_83244233
  · exact pr_83380373
  · exact pr_83633393
  · exact pr_83698457
  · exact pr_83885537
  · exact pr_83950337
  · exact pr_84171797
  · exact pr_84291017
  · exact pr_84515357
  · exact pr_84749849
  · exact pr_84984437
  · exact pr_85309409
  · exact pr_85452449
  · exact pr_85570721
  · exact pr_85782889
  · exact pr_85852049
  · exact pr_86035073
  · exact pr_86163457
  · exact pr_86175689
  · exact pr_86898569
  · exact pr_87080153
  · exact pr_87405401
  · exact pr_87978929
  · exact pr_88296449
  · exact pr_88387001
  · exact pr_88416413
  · exact pr_88708889
private def cp7 : List ℕ := [88948001, 89193089, 89294297, 89404817, 89563697, 89666273, 89851457, 89875001, 89911313, 89978753, 90155257, 90158561, 90286073, 90573377, 90893273, 91001993, 91068697, 91283057, 91490977, 91564997, 91758593, 91932257, 92024249, 92127617, 92230169, 92526089, 92558657, 92825297, 93134417, 93383369, 93482657, 94523777, 94592297, 94942889, 95231453, 95729897, 96043433, 96138577, 96222713, 96236969]
private lemma pm7 {q : ℕ} (hq : q ∈ cp7) : q.Prime := by
  simp only [cp7, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_88948001
  · exact pr_89193089
  · exact pr_89294297
  · exact pr_89404817
  · exact pr_89563697
  · exact pr_89666273
  · exact pr_89851457
  · exact pr_89875001
  · exact pr_89911313
  · exact pr_89978753
  · exact pr_90155257
  · exact pr_90158561
  · exact pr_90286073
  · exact pr_90573377
  · exact pr_90893273
  · exact pr_91001993
  · exact pr_91068697
  · exact pr_91283057
  · exact pr_91490977
  · exact pr_91564997
  · exact pr_91758593
  · exact pr_91932257
  · exact pr_92024249
  · exact pr_92127617
  · exact pr_92230169
  · exact pr_92526089
  · exact pr_92558657
  · exact pr_92825297
  · exact pr_93134417
  · exact pr_93383369
  · exact pr_93482657
  · exact pr_94523777
  · exact pr_94592297
  · exact pr_94942889
  · exact pr_95231453
  · exact pr_95729897
  · exact pr_96043433
  · exact pr_96138577
  · exact pr_96222713
  · exact pr_96236969
private def cp8 : List ℕ := [96293489, 96348089, 96524717, 96527737, 96540413, 96860837, 97145857, 97320449, 97522961, 97680413, 97897337, 97988249, 98105977, 98383133, 98670353, 99051857, 99143857, 99437873, 99481373, 99498233, 99616217, 99696209, 99767777, 100199273, 100425629, 100680557, 101488169, 101499157, 101585417, 101764217, 101768633, 101903297, 101971097, 102156877, 102195953, 102371197, 102756113, 102996833, 103021169, 103250513]
private lemma pm8 {q : ℕ} (hq : q ∈ cp8) : q.Prime := by
  simp only [cp8, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_96293489
  · exact pr_96348089
  · exact pr_96524717
  · exact pr_96527737
  · exact pr_96540413
  · exact pr_96860837
  · exact pr_97145857
  · exact pr_97320449
  · exact pr_97522961
  · exact pr_97680413
  · exact pr_97897337
  · exact pr_97988249
  · exact pr_98105977
  · exact pr_98383133
  · exact pr_98670353
  · exact pr_99051857
  · exact pr_99143857
  · exact pr_99437873
  · exact pr_99481373
  · exact pr_99498233
  · exact pr_99616217
  · exact pr_99696209
  · exact pr_99767777
  · exact pr_100199273
  · exact pr_100425629
  · exact pr_100680557
  · exact pr_101488169
  · exact pr_101499157
  · exact pr_101585417
  · exact pr_101764217
  · exact pr_101768633
  · exact pr_101903297
  · exact pr_101971097
  · exact pr_102156877
  · exact pr_102195953
  · exact pr_102371197
  · exact pr_102756113
  · exact pr_102996833
  · exact pr_103021169
  · exact pr_103250513
private def cp9 : List ℕ := [103254401, 103281457, 103306937, 103710977, 103717721, 103787129, 103954849, 104032217, 104047673, 104130497, 104318177, 104554433, 104645477, 104715617, 104829953, 105010993, 105058609, 105495041, 105586697, 106153409, 106969673, 107084801, 107210297, 107525513, 107648537, 107734961, 107810113, 108443693, 108606497, 108888457, 109140049, 109928921, 109944833, 110066273, 110229101, 110614397, 110681513, 110869337, 110901977, 110991773]
private lemma pm9 {q : ℕ} (hq : q ∈ cp9) : q.Prime := by
  simp only [cp9, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_103254401
  · exact pr_103281457
  · exact pr_103306937
  · exact pr_103710977
  · exact pr_103717721
  · exact pr_103787129
  · exact pr_103954849
  · exact pr_104032217
  · exact pr_104047673
  · exact pr_104130497
  · exact pr_104318177
  · exact pr_104554433
  · exact pr_104645477
  · exact pr_104715617
  · exact pr_104829953
  · exact pr_105010993
  · exact pr_105058609
  · exact pr_105495041
  · exact pr_105586697
  · exact pr_106153409
  · exact pr_106969673
  · exact pr_107084801
  · exact pr_107210297
  · exact pr_107525513
  · exact pr_107648537
  · exact pr_107734961
  · exact pr_107810113
  · exact pr_108443693
  · exact pr_108606497
  · exact pr_108888457
  · exact pr_109140049
  · exact pr_109928921
  · exact pr_109944833
  · exact pr_110066273
  · exact pr_110229101
  · exact pr_110614397
  · exact pr_110681513
  · exact pr_110869337
  · exact pr_110901977
  · exact pr_110991773
private def cp10 : List ℕ := [111651377, 111781673, 111946169, 111947657, 112338497, 112573793, 113088329, 113148577, 113397617, 113553773, 114269777, 114386729, 115106633, 115225001, 115316717, 115359137, 115434113, 115788161, 116017633, 116257937, 116539433, 116815289, 117174817, 117179753, 117458417, 117487277, 117623057, 117819293, 117867713, 117881177, 118471049, 119117497, 119208737, 119381257, 119425433, 119504897, 119517473, 119661977, 120031097, 120530633]
private lemma pm10 {q : ℕ} (hq : q ∈ cp10) : q.Prime := by
  simp only [cp10, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_111651377
  · exact pr_111781673
  · exact pr_111946169
  · exact pr_111947657
  · exact pr_112338497
  · exact pr_112573793
  · exact pr_113088329
  · exact pr_113148577
  · exact pr_113397617
  · exact pr_113553773
  · exact pr_114269777
  · exact pr_114386729
  · exact pr_115106633
  · exact pr_115225001
  · exact pr_115316717
  · exact pr_115359137
  · exact pr_115434113
  · exact pr_115788161
  · exact pr_116017633
  · exact pr_116257937
  · exact pr_116539433
  · exact pr_116815289
  · exact pr_117174817
  · exact pr_117179753
  · exact pr_117458417
  · exact pr_117487277
  · exact pr_117623057
  · exact pr_117819293
  · exact pr_117867713
  · exact pr_117881177
  · exact pr_118471049
  · exact pr_119117497
  · exact pr_119208737
  · exact pr_119381257
  · exact pr_119425433
  · exact pr_119504897
  · exact pr_119517473
  · exact pr_119661977
  · exact pr_120031097
  · exact pr_120530633
private def cp11 : List ℕ := [120573977, 120697793, 121626413, 121661993, 121752461, 121983809, 122037809, 122095433, 122544673, 122946497, 123030653, 123147617, 123153533, 123227789, 123377729, 123404033, 123477437, 123987401, 124504217, 124532777, 124679657, 124791497, 124925429, 125367713, 125584409, 125765177, 126520253, 126978113, 127159289, 127265753, 128512313, 128670473, 128979857, 129150937, 129222889, 129486593, 129579413, 129612577, 130210937, 130277633]
private lemma pm11 {q : ℕ} (hq : q ∈ cp11) : q.Prime := by
  simp only [cp11, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_120573977
  · exact pr_120697793
  · exact pr_121626413
  · exact pr_121661993
  · exact pr_121752461
  · exact pr_121983809
  · exact pr_122037809
  · exact pr_122095433
  · exact pr_122544673
  · exact pr_122946497
  · exact pr_123030653
  · exact pr_123147617
  · exact pr_123153533
  · exact pr_123227789
  · exact pr_123377729
  · exact pr_123404033
  · exact pr_123477437
  · exact pr_123987401
  · exact pr_124504217
  · exact pr_124532777
  · exact pr_124679657
  · exact pr_124791497
  · exact pr_124925429
  · exact pr_125367713
  · exact pr_125584409
  · exact pr_125765177
  · exact pr_126520253
  · exact pr_126978113
  · exact pr_127159289
  · exact pr_127265753
  · exact pr_128512313
  · exact pr_128670473
  · exact pr_128979857
  · exact pr_129150937
  · exact pr_129222889
  · exact pr_129486593
  · exact pr_129579413
  · exact pr_129612577
  · exact pr_130210937
  · exact pr_130277633
private def cp12 : List ℕ := [130300433, 130445921, 130808333, 130891357, 131238209, 131511113, 131979521, 132184373, 132455377, 132761017, 132900697, 133042537, 133129793, 133344917, 133427201, 133609013, 134069297, 134166017, 134258141, 134301473, 134500733, 135748889, 136116217, 136472873, 136586393, 136755929, 137263417, 137457977, 138357641, 138576833, 138816677, 138973529, 139004317, 139016513, 139049357, 139152317, 139263617, 139635557, 139948553, 139984337]
private lemma pm12 {q : ℕ} (hq : q ∈ cp12) : q.Prime := by
  simp only [cp12, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_130300433
  · exact pr_130445921
  · exact pr_130808333
  · exact pr_130891357
  · exact pr_131238209
  · exact pr_131511113
  · exact pr_131979521
  · exact pr_132184373
  · exact pr_132455377
  · exact pr_132761017
  · exact pr_132900697
  · exact pr_133042537
  · exact pr_133129793
  · exact pr_133344917
  · exact pr_133427201
  · exact pr_133609013
  · exact pr_134069297
  · exact pr_134166017
  · exact pr_134258141
  · exact pr_134301473
  · exact pr_134500733
  · exact pr_135748889
  · exact pr_136116217
  · exact pr_136472873
  · exact pr_136586393
  · exact pr_136755929
  · exact pr_137263417
  · exact pr_137457977
  · exact pr_138357641
  · exact pr_138576833
  · exact pr_138816677
  · exact pr_138973529
  · exact pr_139004317
  · exact pr_139016513
  · exact pr_139049357
  · exact pr_139152317
  · exact pr_139263617
  · exact pr_139635557
  · exact pr_139948553
  · exact pr_139984337
private def cp13 : List ℕ := [140274857, 140346821, 141553793, 141580169, 141693257, 141793649, 142194029, 142464929, 142539977, 142729289, 142754093, 142878077, 142925837, 143129969, 143361077, 143648237, 144153953, 144298961, 144985697, 145161697, 145442057, 145684289, 146143409, 146370233, 146692157, 146848673, 146979257, 147118793, 147229133, 147488681, 147554921, 147558353, 148003433, 148932713, 148935797, 149730769, 149817457, 150002081, 150503033, 150528377]
private lemma pm13 {q : ℕ} (hq : q ∈ cp13) : q.Prime := by
  simp only [cp13, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_140274857
  · exact pr_140346821
  · exact pr_141553793
  · exact pr_141580169
  · exact pr_141693257
  · exact pr_141793649
  · exact pr_142194029
  · exact pr_142464929
  · exact pr_142539977
  · exact pr_142729289
  · exact pr_142754093
  · exact pr_142878077
  · exact pr_142925837
  · exact pr_143129969
  · exact pr_143361077
  · exact pr_143648237
  · exact pr_144153953
  · exact pr_144298961
  · exact pr_144985697
  · exact pr_145161697
  · exact pr_145442057
  · exact pr_145684289
  · exact pr_146143409
  · exact pr_146370233
  · exact pr_146692157
  · exact pr_146848673
  · exact pr_146979257
  · exact pr_147118793
  · exact pr_147229133
  · exact pr_147488681
  · exact pr_147554921
  · exact pr_147558353
  · exact pr_148003433
  · exact pr_148932713
  · exact pr_148935797
  · exact pr_149730769
  · exact pr_149817457
  · exact pr_150002081
  · exact pr_150503033
  · exact pr_150528377
private def cp14 : List ℕ := [150720617, 151702877, 152450009, 152576561, 152596273, 152992601, 154060337, 154203233, 154226273, 154311713, 154486049, 154791089, 155407613, 155437057, 155759897, 156162761, 156328577, 156391649, 156612917, 156784241, 156856577, 157116769, 157276937, 157303297, 157979777, 158003777, 158069657, 158401721, 159038921, 159233273, 159236969, 159250297, 159702889, 160067569, 160250297, 160278113, 160408097, 160572353, 161173913, 161425409]
private lemma pm14 {q : ℕ} (hq : q ∈ cp14) : q.Prime := by
  simp only [cp14, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_150720617
  · exact pr_151702877
  · exact pr_152450009
  · exact pr_152576561
  · exact pr_152596273
  · exact pr_152992601
  · exact pr_154060337
  · exact pr_154203233
  · exact pr_154226273
  · exact pr_154311713
  · exact pr_154486049
  · exact pr_154791089
  · exact pr_155407613
  · exact pr_155437057
  · exact pr_155759897
  · exact pr_156162761
  · exact pr_156328577
  · exact pr_156391649
  · exact pr_156612917
  · exact pr_156784241
  · exact pr_156856577
  · exact pr_157116769
  · exact pr_157276937
  · exact pr_157303297
  · exact pr_157979777
  · exact pr_158003777
  · exact pr_158069657
  · exact pr_158401721
  · exact pr_159038921
  · exact pr_159233273
  · exact pr_159236969
  · exact pr_159250297
  · exact pr_159702889
  · exact pr_160067569
  · exact pr_160250297
  · exact pr_160278113
  · exact pr_160408097
  · exact pr_160572353
  · exact pr_161173913
  · exact pr_161425409
private def cp15 : List ℕ := [161805041, 161824097, 161836673, 162063233, 162890921, 163054169, 164196533, 164228873, 164230481, 165301901, 165759017, 166026089, 166263197, 166487513, 166576129, 167085461, 167329121, 167537213, 167924921, 168103097, 168172577, 168319169, 168412697, 168573113, 168909641, 168941057, 169017677, 169233353, 170464949, 170483009, 170654153, 171175289, 171329057, 171644237, 172176517, 172478129, 173099573, 173201213, 173264669, 173644993]
private lemma pm15 {q : ℕ} (hq : q ∈ cp15) : q.Prime := by
  simp only [cp15, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_161805041
  · exact pr_161824097
  · exact pr_161836673
  · exact pr_162063233
  · exact pr_162890921
  · exact pr_163054169
  · exact pr_164196533
  · exact pr_164228873
  · exact pr_164230481
  · exact pr_165301901
  · exact pr_165759017
  · exact pr_166026089
  · exact pr_166263197
  · exact pr_166487513
  · exact pr_166576129
  · exact pr_167085461
  · exact pr_167329121
  · exact pr_167537213
  · exact pr_167924921
  · exact pr_168103097
  · exact pr_168172577
  · exact pr_168319169
  · exact pr_168412697
  · exact pr_168573113
  · exact pr_168909641
  · exact pr_168941057
  · exact pr_169017677
  · exact pr_169233353
  · exact pr_170464949
  · exact pr_170483009
  · exact pr_170654153
  · exact pr_171175289
  · exact pr_171329057
  · exact pr_171644237
  · exact pr_172176517
  · exact pr_172478129
  · exact pr_173099573
  · exact pr_173201213
  · exact pr_173264669
  · exact pr_173644993
private def cp16 : List ℕ := [173772737, 173792897, 174268673, 174308921, 174653441, 175089977, 175400257, 175461569, 175773817, 176138597, 176221481, 176830177, 177014657, 177106301, 177129737, 177279737, 177331793, 177359873, 177483521, 177534073, 177931757, 178321601, 178344833, 178673849, 179057777, 179332397, 179669033, 179690257, 179744801, 180175889, 180929417, 180931753, 180980897, 181195577, 181557473, 182245913, 182503121, 182665937, 183026969, 183090353]
private lemma pm16 {q : ℕ} (hq : q ∈ cp16) : q.Prime := by
  simp only [cp16, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_173772737
  · exact pr_173792897
  · exact pr_174268673
  · exact pr_174308921
  · exact pr_174653441
  · exact pr_175089977
  · exact pr_175400257
  · exact pr_175461569
  · exact pr_175773817
  · exact pr_176138597
  · exact pr_176221481
  · exact pr_176830177
  · exact pr_177014657
  · exact pr_177106301
  · exact pr_177129737
  · exact pr_177279737
  · exact pr_177331793
  · exact pr_177359873
  · exact pr_177483521
  · exact pr_177534073
  · exact pr_177931757
  · exact pr_178321601
  · exact pr_178344833
  · exact pr_178673849
  · exact pr_179057777
  · exact pr_179332397
  · exact pr_179669033
  · exact pr_179690257
  · exact pr_179744801
  · exact pr_180175889
  · exact pr_180929417
  · exact pr_180931753
  · exact pr_180980897
  · exact pr_181195577
  · exact pr_181557473
  · exact pr_182245913
  · exact pr_182503121
  · exact pr_182665937
  · exact pr_183026969
  · exact pr_183090353
private def cp17 : List ℕ := [183590249, 183820513, 184406017, 184470149, 184772297, 185412797, 185573429, 185691977, 185740361, 186180769, 186522209, 186547133, 186861953, 186928241, 187256129, 187608749, 187687013, 187892513, 187937273, 188121833, 188614409, 189439373, 189894317, 189901697, 190159577, 190392737, 190651997, 192889553, 192981653, 193408001, 193446593, 194051777, 194223097, 194226401, 195214073, 195355649, 196115957, 196551917, 197866577, 199259129]
private lemma pm17 {q : ℕ} (hq : q ∈ cp17) : q.Prime := by
  simp only [cp17, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_183590249
  · exact pr_183820513
  · exact pr_184406017
  · exact pr_184470149
  · exact pr_184772297
  · exact pr_185412797
  · exact pr_185573429
  · exact pr_185691977
  · exact pr_185740361
  · exact pr_186180769
  · exact pr_186522209
  · exact pr_186547133
  · exact pr_186861953
  · exact pr_186928241
  · exact pr_187256129
  · exact pr_187608749
  · exact pr_187687013
  · exact pr_187892513
  · exact pr_187937273
  · exact pr_188121833
  · exact pr_188614409
  · exact pr_189439373
  · exact pr_189894317
  · exact pr_189901697
  · exact pr_190159577
  · exact pr_190392737
  · exact pr_190651997
  · exact pr_192889553
  · exact pr_192981653
  · exact pr_193408001
  · exact pr_193446593
  · exact pr_194051777
  · exact pr_194223097
  · exact pr_194226401
  · exact pr_195214073
  · exact pr_195355649
  · exact pr_196115957
  · exact pr_196551917
  · exact pr_197866577
  · exact pr_199259129
private def cp18 : List ℕ := [199912913, 201588053, 202687489, 202873313, 203129321, 203302637, 205933433, 206142593, 206394953, 206403833, 206799797, 207215633, 207449393, 207998513, 211090877, 214244873, 214759913, 216007777, 216692417, 219968513, 223075009, 223399997, 223767773, 224453633, 224818289, 225180353, 225970637, 226358201, 226574597, 226900001, 228423113, 229119593, 231221129, 231519917, 231629417, 231759613, 232553873, 232742593, 233570717, 237715337]
private lemma pm18 {q : ℕ} (hq : q ∈ cp18) : q.Prime := by
  simp only [cp18, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_199912913
  · exact pr_201588053
  · exact pr_202687489
  · exact pr_202873313
  · exact pr_203129321
  · exact pr_203302637
  · exact pr_205933433
  · exact pr_206142593
  · exact pr_206394953
  · exact pr_206403833
  · exact pr_206799797
  · exact pr_207215633
  · exact pr_207449393
  · exact pr_207998513
  · exact pr_211090877
  · exact pr_214244873
  · exact pr_214759913
  · exact pr_216007777
  · exact pr_216692417
  · exact pr_219968513
  · exact pr_223075009
  · exact pr_223399997
  · exact pr_223767773
  · exact pr_224453633
  · exact pr_224818289
  · exact pr_225180353
  · exact pr_225970637
  · exact pr_226358201
  · exact pr_226574597
  · exact pr_226900001
  · exact pr_228423113
  · exact pr_229119593
  · exact pr_231221129
  · exact pr_231519917
  · exact pr_231629417
  · exact pr_231759613
  · exact pr_232553873
  · exact pr_232742593
  · exact pr_233570717
  · exact pr_237715337
private def cp19 : List ℕ := [238627073, 240657773, 241320293, 243047993, 246067313, 246163613, 247556273, 247572557, 250955681, 251020877, 251841449, 253143197, 254484353, 255755993, 259539193, 260872553, 260935469, 260936813, 264629917, 265053377, 267367169, 268147073, 269751077, 272591513, 274090913, 274555277, 286028153, 287672117, 289714673, 294785237, 297376193, 299284493, 300098017, 306992033, 311130593, 318854813, 319945037, 320492033, 350597777, 354785897]
private lemma pm19 {q : ℕ} (hq : q ∈ cp19) : q.Prime := by
  simp only [cp19, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_238627073
  · exact pr_240657773
  · exact pr_241320293
  · exact pr_243047993
  · exact pr_246067313
  · exact pr_246163613
  · exact pr_247556273
  · exact pr_247572557
  · exact pr_250955681
  · exact pr_251020877
  · exact pr_251841449
  · exact pr_253143197
  · exact pr_254484353
  · exact pr_255755993
  · exact pr_259539193
  · exact pr_260872553
  · exact pr_260935469
  · exact pr_260936813
  · exact pr_264629917
  · exact pr_265053377
  · exact pr_267367169
  · exact pr_268147073
  · exact pr_269751077
  · exact pr_272591513
  · exact pr_274090913
  · exact pr_274555277
  · exact pr_286028153
  · exact pr_287672117
  · exact pr_289714673
  · exact pr_294785237
  · exact pr_297376193
  · exact pr_299284493
  · exact pr_300098017
  · exact pr_306992033
  · exact pr_311130593
  · exact pr_318854813
  · exact pr_319945037
  · exact pr_320492033
  · exact pr_350597777
  · exact pr_354785897

private def getCP (ci : ℕ) : List ℕ :=
  if ci ≤ 9 then
    if ci ≤ 4 then
      if ci ≤ 2 then
        if ci ≤ 1 then
          if ci ≤ 0 then
            cp0
          else
            cp1
        else
          cp2
      else
        if ci ≤ 3 then
          cp3
        else
          cp4
    else
      if ci ≤ 7 then
        if ci ≤ 6 then
          if ci ≤ 5 then
            cp5
          else
            cp6
        else
          cp7
      else
        if ci ≤ 8 then
          cp8
        else
          cp9
  else
    if ci ≤ 14 then
      if ci ≤ 12 then
        if ci ≤ 11 then
          if ci ≤ 10 then
            cp10
          else
            cp11
        else
          cp12
      else
        if ci ≤ 13 then
          cp13
        else
          cp14
    else
      if ci ≤ 17 then
        if ci ≤ 16 then
          if ci ≤ 15 then
            cp15
          else
            cp16
        else
          cp17
      else
        if ci ≤ 18 then
          cp18
        else
          cp19

private lemma prime_of_mem_getCP {ci q : ℕ} (hci : ci < 20) (hq : q ∈ getCP ci) : q.Prime := by
  interval_cases ci
  · exact pm0 (by simpa [getCP] using hq)
  · exact pm1 (by simpa [getCP] using hq)
  · exact pm2 (by simpa [getCP] using hq)
  · exact pm3 (by simpa [getCP] using hq)
  · exact pm4 (by simpa [getCP] using hq)
  · exact pm5 (by simpa [getCP] using hq)
  · exact pm6 (by simpa [getCP] using hq)
  · exact pm7 (by simpa [getCP] using hq)
  · exact pm8 (by simpa [getCP] using hq)
  · exact pm9 (by simpa [getCP] using hq)
  · exact pm10 (by simpa [getCP] using hq)
  · exact pm11 (by simpa [getCP] using hq)
  · exact pm12 (by simpa [getCP] using hq)
  · exact pm13 (by simpa [getCP] using hq)
  · exact pm14 (by simpa [getCP] using hq)
  · exact pm15 (by simpa [getCP] using hq)
  · exact pm16 (by simpa [getCP] using hq)
  · exact pm17 (by simpa [getCP] using hq)
  · exact pm18 (by simpa [getCP] using hq)
  · exact pm19 (by simpa [getCP] using hq)

private def countP50 (lo r : ℕ) : ℕ :=
  if r ≤ 50 then (List.range' lo r).countP isPrimeSmall
  else (List.range' lo 50).countP isPrimeSmall + (List.range' (lo + 50) (r - 50)).countP isPrimeSmall

private lemma countP50_eq (lo r : ℕ) : countP50 lo r = (List.range' lo r).countP isPrimeSmall := by
  unfold countP50
  split_ifs with h
  · rfl
  · have hsp : List.range' lo r = List.range' lo 50 ++ List.range' (lo + 50) (r - 50) := by
      have : r = 50 + (r - 50) := by omega
      conv_lhs => rw [this, ← List.range'_append]
    rw [hsp, List.countP_append]

private def checkEntry (n p pn pp ci : ℕ) : Bool :=
  decide (p < n ∧ p ≤ 15000 ∧ pn ≤ 15000 ∧ pp ≤ 15000 ∧ ci < 20 ∧
    blks.getD (pn / 100) 0 + countP50 (100 * (pn / 100)) (pn % 100) = n - 1 ∧
    blks.getD (pp / 100) 0 + countP50 (100 * (pp / 100)) (pp % 100) = p - 1 ∧
    (pn ^ 2 + (pp - 1) ^ 2) ∈ getCP ci) &&
  isPrimeSmall p && isPrimeSmall pn && isPrimeSmall pp

private def checkChunk : List (ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, 0 => true
  | (n, p, pn, pp, ci) :: rest, lo, c + 1 =>
    decide (n = lo) && checkEntry n p pn pp ci && checkChunk rest (lo + 1) c
  | _, _, _ => false

private lemma exists_of_checkChunk (l : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (lo len : ℕ)
    (hc : checkChunk l lo len = true) (n : ℕ) (hlo : lo ≤ n) (hhi : n < lo + len) :
    ∃ p : ℕ, p < n ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (n - 1) ^ 2 + (Nat.nth Nat.Prime (p - 1) - 1) ^ 2) := by
  induction l generalizing lo len with
  | nil => cases len with | zero => omega | succ _ => simp [checkChunk] at hc
  | cons hd rest ih =>
    cases len with
    | zero => simp [checkChunk] at hc
    | succ c =>
      obtain ⟨n', p, pn, pp, ci⟩ := hd
      simp only [checkChunk, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨rfl, hw⟩, hrest⟩ := hc
      by_cases heq : n = n'
      · rw [heq]; unfold checkEntry at hw; simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        obtain ⟨⟨⟨⟨hpln, hple, hpnle, hpple, hci, hcn, hcp, hmem⟩, hpb⟩, hpnb⟩, hppb⟩ := hw
        have hp : p.Prime := (isPrimeSmall_iff hple).mp hpb
        have hpn : pn.Prime := (isPrimeSmall_iff (by omega)).mp hpnb
        have hpp : pp.Prime := (isPrimeSmall_iff (by omega)).mp hppb
        have hcntn : Nat.count Nat.Prime pn = n' - 1 := by
          have hadd := count_add_eq (100 * (pn / 100)) (pn % 100) (by omega)
          rw [show 100 * (pn / 100) + pn % 100 = pn by omega, count_blk (pn / 100) (by omega), ← countP50_eq, hcn] at hadd
          exact hadd
        have hcntp : Nat.count Nat.Prime pp = p - 1 := by
          have hadd := count_add_eq (100 * (pp / 100)) (pp % 100) (by omega)
          rw [show 100 * (pp / 100) + pp % 100 = pp by omega, count_blk (pp / 100) (by omega), ← countP50_eq, hcp] at hadd
          exact hadd
        have hnthn : Nat.nth Nat.Prime (n' - 1) = pn := by rw [← hcntn]; exact Nat.nth_count hpn
        have hnthp : Nat.nth Nat.Prime (p - 1) = pp := by rw [← hcntp]; exact Nat.nth_count hpp
        exact ⟨p, hpln, hp, by rw [hnthn, hnthp]; exact prime_of_mem_getCP hci hmem⟩
      · exact ih (n' + 1) c hrest (by omega) (by omega)



private def tbl0 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(801,523,6143,3761,1), (802,653,6151,4877,3), (803,13,6163,41,0), (804,13,6173,41,0), (805,223,6197,1409,0), (806,83,6199,431,0), (807,569,6203,4133,2), (808,383,6211,2647,0), (809,317,6217,2099,0), (810,7,6221,17,0), (811,107,6229,587,0), (812,691,6247,5189,3), (813,503,6257,3593,1), (814,691,6263,5189,3), (815,139,6269,797,0), (816,7,6271,17,0), (817,691,6277,5189,3), (818,373,6287,2549,0), (819,613,6299,4517,2), (820,139,6301,797,0), (821,37,6311,157,0), (822,5,6317,11,0), (823,673,6323,5021,3), (824,643,6329,4787,3), (825,601,6337,4421,2)]
private def tbl1 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(826,673,6343,5021,3), (827,293,6353,1913,0), (828,577,6359,4217,2), (829,59,6361,277,0), (830,719,6367,5441,4), (831,743,6373,5651,4), (832,3,6379,5,0), (833,101,6389,547,0), (834,601,6397,4421,2), (835,353,6421,2381,0), (836,569,6427,4133,2), (837,13,6449,41,0), (838,313,6451,2081,0), (839,599,6469,4397,3), (840,797,6473,6113,5), (841,733,6481,5557,4), (842,3,6491,5,0), (843,3,6521,5,0), (844,277,6529,1787,0), (845,67,6547,331,0), (846,199,6551,1217,0), (847,103,6553,563,0), (848,503,6563,3593,2), (849,37,6569,157,0), (850,5,6571,11,0)]
private def tbl2 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(851,691,6577,5189,4), (852,59,6581,277,0), (853,523,6599,3761,2), (854,89,6607,461,0), (855,277,6619,1787,1), (856,79,6637,401,0), (857,79,6653,401,0), (858,113,6659,617,0), (859,419,6661,2897,1), (860,673,6673,5021,4), (861,419,6679,2897,1), (862,7,6689,17,0), (863,89,6691,461,0), (864,613,6701,4517,3), (865,263,6703,1669,1), (866,199,6709,1217,0), (867,719,6719,5441,5), (868,829,6733,6361,6), (869,293,6737,1913,1), (870,577,6761,4217,3), (871,719,6763,5441,5), (872,599,6779,4397,3), (873,113,6781,617,0), (874,139,6791,797,0), (875,293,6793,1913,1)]
private def tbl3 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(876,601,6803,4421,3), (877,601,6823,4421,3), (878,109,6827,599,1), (879,113,6829,617,1), (880,89,6833,461,1), (881,37,6841,157,0), (882,431,6857,3001,2), (883,719,6863,5441,5), (884,359,6869,2417,1), (885,277,6871,1787,1), (886,43,6883,191,1), (887,613,6899,4517,4), (888,5,6907,11,1), (889,113,6911,617,1), (890,223,6917,1409,1), (891,223,6947,1409,1), (892,653,6949,4877,4), (893,673,6959,5021,5), (894,367,6961,2477,2), (895,337,6967,2269,1), (896,277,6971,1787,1), (897,797,6977,6113,6), (898,227,6983,1433,1), (899,113,6991,617,1), (900,887,6997,6899,8)]
private def tbl4 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(901,139,7001,797,1), (902,313,7013,2081,1), (903,211,7019,1297,1), (904,601,7027,4421,4), (905,7,7039,17,1), (906,421,7043,2909,2), (907,457,7057,3229,2), (908,367,7069,2477,2), (909,7,7079,17,1), (910,313,7103,2081,2), (911,353,7109,2381,2), (912,83,7121,431,1), (913,23,7127,83,1), (914,491,7129,3517,3), (915,3,7151,5,1), (916,419,7159,2897,2), (917,97,7177,509,1), (918,571,7187,4153,4), (919,97,7193,509,1), (920,709,7207,5381,6), (921,19,7211,67,1), (922,421,7213,2909,2), (923,73,7219,367,1), (924,3,7229,5,1), (925,569,7237,4133,4)]
private def tbl5 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(926,461,7243,3259,3), (927,83,7247,431,1), (928,103,7253,563,1), (929,109,7283,599,1), (930,71,7297,353,1), (931,97,7307,509,1), (932,367,7309,2477,2), (933,613,7321,4517,5), (934,673,7331,5021,5), (935,83,7333,431,2), (936,479,7349,3407,3), (937,139,7351,797,2), (938,199,7369,1217,2), (939,761,7393,5801,6), (940,173,7411,1031,2), (941,89,7417,461,2), (942,523,7433,3761,4), (943,643,7451,4787,5), (944,89,7457,461,2), (945,619,7459,4567,5), (946,13,7477,41,2), (947,79,7481,401,2), (948,523,7487,3761,4), (949,619,7489,4567,5), (950,761,7499,5801,7)]
private def tbl6 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(951,227,7507,1433,2), (952,293,7517,1913,2), (953,241,7523,1523,2), (954,613,7529,4517,5), (955,421,7537,2909,3), (956,59,7541,277,2), (957,281,7547,1823,2), (958,307,7549,2027,3), (959,139,7559,797,2), (960,577,7561,4217,5), (961,379,7573,2609,3), (962,89,7577,461,2), (963,503,7583,3593,4), (964,139,7589,797,2), (965,7,7591,17,2), (966,23,7603,83,2), (967,293,7607,1913,3), (968,229,7621,1447,2), (969,359,7639,2417,3), (970,823,7643,6323,8), (971,809,7649,6217,8), (972,491,7669,3517,4), (973,421,7673,2909,4), (974,211,7681,1297,2), (975,827,7687,6353,8)]
private def tbl7 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(976,277,7691,1787,3), (977,947,7699,7481,10), (978,313,7703,2081,3), (979,523,7717,3761,5), (980,607,7723,4463,6), (981,379,7727,2609,3), (982,653,7741,4877,6), (983,673,7753,5021,6), (984,103,7757,563,2), (985,151,7759,877,2), (986,283,7789,1847,3), (987,227,7793,1433,3), (988,601,7817,4421,6), (989,137,7823,773,3), (990,139,7829,797,3), (991,113,7841,617,3), (992,41,7853,179,3), (993,241,7867,1523,3), (994,313,7873,2081,3), (995,241,7877,1523,3), (996,643,7879,4787,6), (997,797,7883,6113,8), (998,173,7901,1031,3), (999,947,7907,7481,10), (1000,787,7919,6037,8)]
private def tbl8 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(1001,83,7927,431,3), (1002,719,7933,5441,7), (1003,691,7937,5189,7), (1004,673,7949,5021,6), (1005,53,7951,241,3), (1006,887,7963,6899,9), (1007,263,7993,1669,4), (1008,229,8009,1447,3), (1009,37,8011,157,3), (1010,79,8017,401,3), (1011,599,8039,4397,6), (1012,257,8053,1621,4), (1013,523,8059,3761,5), (1014,277,8069,1787,4), (1015,59,8081,277,3), (1016,797,8087,6113,8), (1017,251,8089,1597,4), (1018,173,8093,1031,4), (1019,967,8101,7607,11), (1020,653,8111,4877,7), (1021,331,8117,2221,4), (1022,563,8123,4091,6), (1023,97,8147,509,4), (1024,479,8161,3407,5), (1025,719,8167,5441,8)]
private def tbl9 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(1026,439,8171,3067,5), (1027,307,8179,2027,4), (1028,7,8191,17,4), (1029,907,8209,7057,10), (1030,283,8219,1847,4), (1031,113,8221,617,4), (1032,367,8231,2477,5), (1033,137,8233,773,4), (1034,761,8237,5801,8), (1035,223,8243,1409,4), (1036,337,8263,2269,4), (1037,251,8269,1597,4), (1038,601,8273,4421,6), (1039,137,8287,773,4), (1040,419,8291,2897,5), (1041,971,8293,7649,11), (1042,353,8297,2381,5), (1043,173,8311,1031,4), (1044,601,8317,4421,6), (1045,277,8329,1787,4), (1046,991,8353,7841,12), (1047,953,8363,7523,11), (1048,7,8369,17,4), (1049,911,8377,7109,11), (1050,503,8387,3593,6)]
private def tbl10 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(1051,3,8389,5,4), (1052,3,8419,5,4), (1053,173,8423,1031,4), (1054,7,8429,17,4), (1055,419,8431,2897,6), (1056,53,8443,241,4), (1057,379,8447,2609,5), (1058,1021,8461,8117,12), (1059,317,8467,2099,5), (1060,107,8501,587,4), (1061,191,8513,1153,5), (1062,599,8521,4397,7), (1063,797,8527,6113,9), (1064,911,8537,7109,11), (1065,479,8539,3407,6), (1066,227,8543,1433,5), (1067,797,8563,6113,9), (1068,79,8573,401,5), (1069,173,8581,1031,5), (1070,173,8597,1031,5), (1071,353,8599,2381,6), (1072,1021,8609,8117,12), (1073,79,8623,401,5), (1074,797,8627,6113,10), (1075,7,8629,17,5)]
private def tbl11 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(1076,419,8641,2897,6), (1077,757,8647,5749,9), (1078,373,8663,2549,6), (1079,307,8669,2027,5), (1080,991,8677,7841,12), (1081,577,8681,4217,7), (1082,419,8689,2897,6), (1083,41,8693,179,5), (1084,353,8699,2381,6), (1085,293,8707,1913,5), (1086,241,8713,1523,5), (1087,523,8719,3761,7), (1088,251,8731,1597,5), (1089,691,8737,5189,8), (1090,599,8741,4397,7), (1091,241,8747,1523,5), (1092,89,8753,461,5), (1093,79,8761,401,5), (1094,151,8779,877,5), (1095,373,8783,2549,6), (1096,41,8803,179,5), (1097,13,8807,41,5), (1098,643,8819,4787,8), (1099,653,8821,4877,8), (1100,601,8831,4421,8)]
private def tbl12 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(1101,523,8837,3761,7), (1102,653,8839,4877,8), (1103,139,8849,797,5), (1104,673,8861,5021,9), (1105,919,8863,7193,11), (1106,421,8867,2909,6), (1107,317,8887,2099,6), (1108,353,8893,2381,6), (1109,853,8923,6599,11), (1110,599,8929,4397,8), (1111,947,8933,7481,12), (1112,277,8941,1787,6), (1113,1091,8951,8747,14), (1114,71,8963,353,6), (1115,599,8969,4397,8), (1116,809,8971,6217,10), (1117,277,8999,1787,6), (1118,419,9001,2897,7), (1119,313,9007,2081,6), (1120,967,9011,7607,12), (1121,353,9013,2381,6), (1122,619,9029,4567,8), (1123,643,9041,4787,9), (1124,41,9043,179,6), (1125,673,9049,5021,9)]
private def tbl13 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(1126,113,9059,617,6), (1127,523,9067,3761,8), (1128,599,9091,4397,8), (1129,379,9103,2609,7), (1130,907,9109,7057,12), (1131,421,9127,2909,7), (1132,821,9133,6311,11), (1133,601,9137,4421,8), (1134,419,9151,2897,7), (1135,523,9157,3761,8), (1136,613,9161,4517,9), (1137,709,9173,5381,10), (1138,7,9181,17,6), (1139,373,9187,2549,7), (1140,313,9199,2081,7), (1141,569,9203,4133,8), (1142,599,9209,4397,9), (1143,967,9221,7607,13), (1144,541,9227,3911,8), (1145,89,9239,461,6), (1146,151,9241,877,6), (1147,79,9257,401,6), (1148,911,9277,7109,12), (1149,419,9281,2897,7), (1150,13,9283,41,6)]
private def tbl14 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(1151,353,9293,2381,7), (1152,367,9311,2477,7), (1153,709,9319,5381,10), (1154,887,9323,6899,12), (1155,947,9337,7481,13), (1156,613,9341,4517,9), (1157,919,9343,7193,12), (1158,13,9349,41,6), (1159,199,9371,1217,7), (1160,227,9377,1433,7), (1161,1021,9391,8117,14), (1162,223,9397,1409,7), (1163,2,9403,3,6), (1164,463,9413,3299,8), (1165,1097,9419,8807,15), (1166,359,9421,2417,7), (1167,251,9431,1597,7), (1168,89,9433,461,7), (1169,313,9437,2081,7), (1170,199,9439,1217,7), (1171,419,9461,2897,8), (1172,1031,9463,8221,14), (1173,691,9467,5189,10), (1174,761,9473,5801,11), (1175,3,9479,5,7)]
private def tbl15 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(1176,59,9491,277,7), (1177,947,9497,7481,13), (1178,1021,9511,8117,14), (1179,139,9521,797,7), (1180,71,9533,353,7), (1181,59,9539,277,7), (1182,503,9547,3593,9), (1183,107,9551,587,7), (1184,313,9587,2081,7), (1185,113,9601,617,7), (1186,601,9613,4421,10), (1187,1091,9619,8747,15), (1188,691,9623,5189,10), (1189,787,9629,6037,11), (1190,307,9631,2027,8), (1191,239,9643,1499,7), (1192,113,9649,617,7), (1193,277,9661,1787,8), (1194,607,9677,4463,10), (1195,653,9679,4877,10), (1196,577,9689,4217,10), (1197,353,9697,2381,8), (1198,211,9719,1297,7), (1199,383,9721,2647,8), (1200,89,9733,461,7)]
private def tbl16 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(1201,211,9739,1297,8), (1202,991,9743,7841,14), (1203,709,9749,5381,11), (1204,379,9767,2609,8), (1205,653,9769,4877,10), (1206,509,9781,3637,9), (1207,97,9787,509,7), (1208,613,9791,4517,10), (1209,71,9803,353,7), (1210,653,9811,4877,10), (1211,421,9817,2909,9), (1212,787,9829,6037,12), (1213,223,9833,1409,8), (1214,761,9839,5801,12), (1215,947,9851,7481,14), (1216,79,9857,401,8), (1217,419,9859,2897,9), (1218,1171,9871,9461,17), (1219,23,9883,83,8), (1220,379,9887,2609,9), (1221,59,9901,277,8), (1222,227,9907,1433,8), (1223,1181,9923,9539,17), (1224,367,9929,2477,9), (1225,809,9931,6217,12)]
private def tbl17 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(1226,419,9941,2897,9), (1227,139,9949,797,8), (1228,293,9967,1913,8), (1229,313,9973,2081,9), (1230,431,10007,3001,9), (1231,599,10009,4397,10), (1232,971,10037,7649,14), (1233,1123,10039,9041,16), (1234,163,10061,967,8), (1235,701,10067,5281,11), (1236,113,10069,617,8), (1237,733,10079,5557,12), (1238,199,10091,1217,9), (1239,1123,10093,9041,17), (1240,653,10099,4877,11), (1241,997,10103,7883,15), (1242,199,10111,1217,9), (1243,523,10133,3761,10), (1244,577,10139,4217,11), (1245,1091,10141,8747,16), (1246,89,10151,461,9), (1247,59,10159,277,9), (1248,947,10163,7481,14), (1249,313,10169,2081,9), (1250,971,10177,7649,15)]
private def tbl18 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(1251,113,10181,617,9), (1252,53,10193,241,9), (1253,353,10211,2381,9), (1254,127,10223,709,9), (1255,227,10243,1433,9), (1256,53,10247,241,9), (1257,281,10253,1823,9), (1258,733,10259,5557,12), (1259,997,10267,7883,15), (1260,13,10271,41,9), (1261,1123,10273,9041,17), (1262,991,10289,7841,15), (1263,359,10301,2417,10), (1264,13,10303,41,9), (1265,443,10313,3109,10), (1266,809,10321,6217,13), (1267,577,10331,4217,11), (1268,827,10333,6353,13), (1269,991,10337,7841,15), (1270,421,10343,2909,10), (1271,97,10357,509,9), (1272,907,10369,7057,14), (1273,139,10391,797,9), (1274,367,10399,2477,10), (1275,353,10427,2381,10)]
private def tbl19 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(1276,719,10429,5441,12), (1277,919,10433,7193,14), (1278,1213,10453,9833,18), (1279,137,10457,773,9), (1280,199,10459,1217,9), (1281,1213,10463,9833,18), (1282,1171,10477,9461,17), (1283,857,10487,6653,14), (1284,5,10499,11,9), (1285,107,10501,587,9), (1286,227,10513,1433,10), (1287,199,10529,1217,10), (1288,3,10531,5,9), (1289,367,10559,2477,10), (1290,691,10567,5189,12), (1291,277,10589,1787,10), (1292,1289,10597,10559,18), (1293,151,10601,877,10), (1294,449,10607,3169,11), (1295,709,10613,5381,13), (1296,373,10627,2549,10), (1297,113,10631,617,10), (1298,1021,10639,8117,16), (1299,1283,10651,10487,18), (1300,1151,10657,9293,18)]
private def tbl20 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(1301,607,10663,4463,12), (1302,709,10667,5381,13), (1303,293,10687,1913,10), (1304,277,10691,1787,10), (1305,557,10709,4027,12), (1306,139,10711,797,10), (1307,71,10723,353,10), (1308,1021,10729,8117,16), (1309,223,10733,1409,10), (1310,1021,10739,8117,16), (1311,1277,10753,10433,18), (1312,1283,10771,10487,18), (1313,349,10781,2351,11), (1314,199,10789,1217,10), (1315,1283,10799,10487,18), (1316,359,10831,2417,11), (1317,983,10837,7753,16), (1318,313,10847,2081,11), (1319,41,10853,179,10), (1320,653,10859,4877,13), (1321,719,10861,5441,13), (1322,1213,10867,9833,18), (1323,293,10883,1913,11), (1324,1097,10889,8807,17), (1325,151,10891,877,10)]
private def tbl21 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(1326,373,10903,2549,11), (1327,1097,10909,8807,17), (1328,829,10937,6361,14), (1329,7,10939,17,10), (1330,613,10949,4517,13), (1331,421,10957,2909,11), (1332,71,10973,353,10), (1333,491,10979,3517,12), (1334,241,10987,1523,11), (1335,761,10993,5801,14), (1336,137,11003,773,11), (1337,41,11027,179,11), (1338,13,11047,41,11), (1339,601,11057,4421,13), (1340,1279,11059,10457,18), (1341,761,11069,5801,14), (1342,113,11071,617,11), (1343,313,11083,2081,11), (1344,797,11087,6113,14), (1345,421,11093,2909,12), (1346,379,11113,2609,12), (1347,691,11117,5189,13), (1348,709,11119,5381,14), (1349,139,11131,797,11), (1350,113,11149,617,11)]
private def tbl22 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(1351,1021,11159,8117,17), (1352,733,11161,5557,14), (1353,7,11171,17,11), (1354,523,11173,3761,12), (1355,5,11177,11,11), (1356,89,11197,461,11), (1357,1249,11213,10169,18), (1358,353,11239,2381,12), (1359,857,11243,6653,15), (1360,613,11251,4517,13), (1361,97,11257,509,11), (1362,1091,11261,8747,18), (1363,569,11273,4133,13), (1364,479,11279,3407,12), (1365,691,11287,5189,14), (1366,577,11299,4217,13), (1367,367,11311,2477,12), (1368,137,11317,773,11), (1369,761,11321,5801,15), (1370,139,11329,797,11), (1371,151,11351,877,11), (1372,137,11353,773,11), (1373,1097,11369,8807,18), (1374,23,11383,83,11), (1375,1277,11393,10433,19)]
private def tbl23 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(1376,283,11399,1847,12), (1377,3,11411,5,11), (1378,569,11423,4133,13), (1379,17,11437,59,12), (1380,1291,11443,10589,19), (1381,911,11447,7109,16), (1382,421,11467,2909,12), (1383,673,11471,5021,14), (1384,569,11483,4133,13), (1385,1021,11489,8117,17), (1386,967,11491,7607,17), (1387,17,11497,59,12), (1388,223,11503,1409,12), (1389,199,11519,1217,12), (1390,97,11527,509,12), (1391,743,11549,5651,15), (1392,13,11551,41,12), (1393,83,11579,431,12), (1394,691,11587,5189,14), (1395,971,11593,7649,17), (1396,223,11597,1409,12), (1397,971,11617,7649,17), (1398,307,11621,2027,12), (1399,1171,11633,9461,18), (1400,1213,11657,9833,18)]
private def tbl24 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(1401,463,11677,3299,13), (1402,277,11681,1787,12), (1403,653,11689,4877,14), (1404,1171,11699,9461,18), (1405,229,11701,1447,12), (1406,1399,11717,11633,19), (1407,479,11719,3407,13), (1408,1283,11731,10487,19), (1409,293,11743,1913,13), (1410,701,11777,5281,15), (1411,599,11779,4397,14), (1412,1151,11783,9293,18), (1413,709,11789,5381,15), (1414,3,11801,5,12), (1415,947,11807,7481,17), (1416,421,11813,2909,13), (1417,277,11821,1787,13), (1418,373,11827,2549,13), (1419,313,11831,2081,13), (1420,353,11833,2381,13), (1421,83,11839,431,13), (1422,431,11863,3001,13), (1423,673,11867,5021,15), (1424,503,11887,3593,14), (1425,709,11897,5381,15)]
private def tbl25 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(1426,1103,11903,8849,18), (1427,353,11909,2381,13), (1428,43,11923,191,13), (1429,89,11927,461,13), (1430,109,11933,599,13), (1431,7,11939,17,13), (1432,307,11941,2027,13), (1433,1223,11953,9923,19), (1434,107,11959,587,13), (1435,787,11969,6037,16), (1436,107,11971,587,13), (1437,1381,11981,11447,19), (1438,857,11987,6653,17), (1439,1249,12007,10169,19), (1440,523,12011,3761,14), (1441,797,12037,6113,16), (1442,3,12041,5,13), (1443,761,12043,5801,16), (1444,1123,12049,9041,18), (1445,709,12071,5381,16), (1446,821,12073,6311,17), (1447,1093,12097,8761,18), (1448,599,12101,4397,15), (1449,823,12107,6323,17), (1450,719,12109,5441,16)]
private def tbl26 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(1451,71,12113,353,13), (1452,1423,12119,11867,19), (1453,337,12143,2269,14), (1454,307,12149,2027,14), (1455,821,12157,6311,17), (1456,719,12161,5441,16), (1457,1297,12163,10631,19), (1458,1291,12197,10589,19), (1459,1129,12203,9103,18), (1460,673,12211,5021,16), (1461,1123,12227,9041,18), (1462,37,12239,157,13), (1463,79,12241,401,13), (1464,139,12251,797,14), (1465,1103,12253,8849,18), (1466,1319,12263,10853,19), (1467,3,12269,5,13), (1468,1399,12277,11633,19), (1469,1021,12281,8117,18), (1470,359,12289,2417,14), (1471,653,12301,4877,16), (1472,1453,12323,12143,19), (1473,599,12329,4397,15), (1474,911,12343,7109,18), (1475,13,12347,41,14)]
private def tbl27 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(1476,241,12373,1523,14), (1477,607,12377,4463,15), (1478,967,12379,7607,18), (1479,733,12391,5557,17), (1480,1447,12401,12097,19), (1481,1423,12409,11867,19), (1482,709,12413,5381,16), (1483,199,12421,1217,14), (1484,89,12433,461,14), (1485,919,12437,7193,18), (1486,1091,12451,8747,18), (1487,541,12457,3911,15), (1488,1427,12473,11909,19), (1489,1279,12479,10457,19), (1490,601,12487,4421,16), (1491,1097,12491,8807,18), (1492,691,12497,5189,16), (1493,1319,12503,10853,19), (1494,199,12511,1217,14), (1495,271,12517,1741,14), (1496,911,12527,7109,18), (1497,353,12539,2381,15), (1498,7,12541,17,14), (1499,379,12547,2609,15), (1500,709,12553,5381,17)]
private def tbl28 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(1501,3,12569,5,14), (1502,293,12577,1913,15), (1503,859,12583,6661,18), (1504,151,12589,877,14), (1505,601,12601,4421,16), (1506,13,12611,41,14), (1507,1213,12613,9833,19), (1508,1259,12619,10267,19), (1509,1117,12637,8999,19), (1510,1283,12641,10487,19), (1511,691,12647,5189,17), (1512,1229,12653,9973,19), (1513,3,12659,5,14), (1514,419,12671,2897,15), (1515,941,12689,7417,18), (1516,89,12697,461,14), (1517,503,12703,3593,16), (1518,823,12713,6323,18), (1519,7,12721,17,15), (1520,367,12739,2477,15), (1521,1051,12743,8389,18), (1522,373,12757,2549,15), (1523,79,12763,401,15), (1524,733,12781,5557,17), (1525,509,12791,3637,16)]
private def tbl29 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(1526,719,12799,5441,17), (1527,79,12809,401,15), (1528,613,12821,4517,17), (1529,503,12823,3593,16), (1530,313,12829,2081,15), (1531,577,12841,4217,16), (1532,1117,12853,8999,19), (1533,653,12889,4877,17), (1534,97,12893,509,15), (1535,653,12899,4877,17), (1536,223,12907,1409,15), (1537,199,12911,1217,15), (1538,313,12917,2081,15), (1539,83,12919,431,15), (1540,521,12923,3733,16), (1541,139,12941,797,15), (1542,1103,12953,8849,19), (1543,359,12959,2417,16), (1544,1151,12967,9293,19), (1545,691,12973,5189,17), (1546,277,12979,1787,15), (1547,661,12983,4943,17), (1548,673,13001,5021,17), (1549,601,13003,4421,17), (1550,541,13007,3911,17)]
private def tbl30 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(1551,1123,13009,9041,19), (1552,797,13033,6113,18), (1553,1181,13037,9539,19), (1554,1123,13043,9041,19), (1555,653,13049,4877,17), (1556,797,13063,6113,18), (1557,1453,13093,12143,19), (1558,349,13099,2351,16), (1559,1399,13103,11633,19), (1560,1021,13109,8117,18), (1561,31,13121,127,15), (1562,79,13127,401,15), (1563,109,13147,599,15), (1564,277,13151,1787,16), (1565,139,13159,797,16), (1566,5,13163,11,15), (1567,1097,13171,8807,19), (1568,29,13177,109,15), (1569,1451,13183,12113,19), (1570,827,13187,6353,18), (1571,293,13217,1913,16), (1572,277,13219,1787,16), (1573,151,13229,877,16), (1574,59,13241,277,16), (1575,199,13249,1217,16)]
private def tbl31 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(1576,199,13259,1217,16), (1577,293,13267,1913,16), (1578,1091,13291,8747,19), (1579,463,13297,3299,17), (1580,7,13309,17,16), (1581,71,13313,353,16), (1582,1291,13327,10589,19), (1583,1429,13331,11927,19), (1584,1171,13337,9461,19), (1585,673,13339,5021,18), (1586,337,13367,2269,17), (1587,479,13381,3407,17), (1588,691,13397,5189,18), (1589,89,13399,461,16), (1590,359,13411,2417,17), (1591,79,13417,401,16), (1592,1571,13421,13217,19), (1593,1553,13441,13037,19), (1594,3,13451,5,16), (1595,379,13457,2609,17), (1596,331,13463,2221,17), (1597,313,13469,2081,17), (1598,373,13477,2549,17), (1599,1373,13487,11369,19), (1600,277,13499,1787,17)]

private lemma chk0 : checkChunk tbl0 801 25 = true := by decide
private lemma chk1 : checkChunk tbl1 826 25 = true := by decide
private lemma chk2 : checkChunk tbl2 851 25 = true := by decide
private lemma chk3 : checkChunk tbl3 876 25 = true := by decide
private lemma chk4 : checkChunk tbl4 901 25 = true := by decide
private lemma chk5 : checkChunk tbl5 926 25 = true := by decide
private lemma chk6 : checkChunk tbl6 951 25 = true := by decide
private lemma chk7 : checkChunk tbl7 976 25 = true := by decide
private lemma chk8 : checkChunk tbl8 1001 25 = true := by decide
private lemma chk9 : checkChunk tbl9 1026 25 = true := by decide
private lemma chk10 : checkChunk tbl10 1051 25 = true := by decide
private lemma chk11 : checkChunk tbl11 1076 25 = true := by decide
private lemma chk12 : checkChunk tbl12 1101 25 = true := by decide
private lemma chk13 : checkChunk tbl13 1126 25 = true := by decide
private lemma chk14 : checkChunk tbl14 1151 25 = true := by decide
private lemma chk15 : checkChunk tbl15 1176 25 = true := by decide
private lemma chk16 : checkChunk tbl16 1201 25 = true := by decide
private lemma chk17 : checkChunk tbl17 1226 25 = true := by decide
private lemma chk18 : checkChunk tbl18 1251 25 = true := by decide
private lemma chk19 : checkChunk tbl19 1276 25 = true := by decide
private lemma chk20 : checkChunk tbl20 1301 25 = true := by decide
private lemma chk21 : checkChunk tbl21 1326 25 = true := by decide
private lemma chk22 : checkChunk tbl22 1351 25 = true := by decide
private lemma chk23 : checkChunk tbl23 1376 25 = true := by decide
private lemma chk24 : checkChunk tbl24 1401 25 = true := by decide
private lemma chk25 : checkChunk tbl25 1426 25 = true := by decide
private lemma chk26 : checkChunk tbl26 1451 25 = true := by decide
private lemma chk27 : checkChunk tbl27 1476 25 = true := by decide
private lemma chk28 : checkChunk tbl28 1501 25 = true := by decide
private lemma chk29 : checkChunk tbl29 1526 25 = true := by decide
private lemma chk30 : checkChunk tbl30 1551 25 = true := by decide
private lemma chk31 : checkChunk tbl31 1576 25 = true := by decide

theorem OMA.solution :
    OMA.R_OeisA238585_conjecture_3_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  by_cases hb : n ≤ 825
  · exact exists_of_checkChunk tbl0 801 25 chk0 n (by omega) (by omega)
  ·
    by_cases hb : n ≤ 850
    · exact exists_of_checkChunk tbl1 826 25 chk1 n (by omega) (by omega)
    ·
      by_cases hb : n ≤ 875
      · exact exists_of_checkChunk tbl2 851 25 chk2 n (by omega) (by omega)
      ·
        by_cases hb : n ≤ 900
        · exact exists_of_checkChunk tbl3 876 25 chk3 n (by omega) (by omega)
        ·
          by_cases hb : n ≤ 925
          · exact exists_of_checkChunk tbl4 901 25 chk4 n (by omega) (by omega)
          ·
            by_cases hb : n ≤ 950
            · exact exists_of_checkChunk tbl5 926 25 chk5 n (by omega) (by omega)
            ·
              by_cases hb : n ≤ 975
              · exact exists_of_checkChunk tbl6 951 25 chk6 n (by omega) (by omega)
              ·
                by_cases hb : n ≤ 1000
                · exact exists_of_checkChunk tbl7 976 25 chk7 n (by omega) (by omega)
                ·
                  by_cases hb : n ≤ 1025
                  · exact exists_of_checkChunk tbl8 1001 25 chk8 n (by omega) (by omega)
                  ·
                    by_cases hb : n ≤ 1050
                    · exact exists_of_checkChunk tbl9 1026 25 chk9 n (by omega) (by omega)
                    ·
                      by_cases hb : n ≤ 1075
                      · exact exists_of_checkChunk tbl10 1051 25 chk10 n (by omega) (by omega)
                      ·
                        by_cases hb : n ≤ 1100
                        · exact exists_of_checkChunk tbl11 1076 25 chk11 n (by omega) (by omega)
                        ·
                          by_cases hb : n ≤ 1125
                          · exact exists_of_checkChunk tbl12 1101 25 chk12 n (by omega) (by omega)
                          ·
                            by_cases hb : n ≤ 1150
                            · exact exists_of_checkChunk tbl13 1126 25 chk13 n (by omega) (by omega)
                            ·
                              by_cases hb : n ≤ 1175
                              · exact exists_of_checkChunk tbl14 1151 25 chk14 n (by omega) (by omega)
                              ·
                                by_cases hb : n ≤ 1200
                                · exact exists_of_checkChunk tbl15 1176 25 chk15 n (by omega) (by omega)
                                ·
                                  by_cases hb : n ≤ 1225
                                  · exact exists_of_checkChunk tbl16 1201 25 chk16 n (by omega) (by omega)
                                  ·
                                    by_cases hb : n ≤ 1250
                                    · exact exists_of_checkChunk tbl17 1226 25 chk17 n (by omega) (by omega)
                                    ·
                                      by_cases hb : n ≤ 1275
                                      · exact exists_of_checkChunk tbl18 1251 25 chk18 n (by omega) (by omega)
                                      ·
                                        by_cases hb : n ≤ 1300
                                        · exact exists_of_checkChunk tbl19 1276 25 chk19 n (by omega) (by omega)
                                        ·
                                          by_cases hb : n ≤ 1325
                                          · exact exists_of_checkChunk tbl20 1301 25 chk20 n (by omega) (by omega)
                                          ·
                                            by_cases hb : n ≤ 1350
                                            · exact exists_of_checkChunk tbl21 1326 25 chk21 n (by omega) (by omega)
                                            ·
                                              by_cases hb : n ≤ 1375
                                              · exact exists_of_checkChunk tbl22 1351 25 chk22 n (by omega) (by omega)
                                              ·
                                                by_cases hb : n ≤ 1400
                                                · exact exists_of_checkChunk tbl23 1376 25 chk23 n (by omega) (by omega)
                                                ·
                                                  by_cases hb : n ≤ 1425
                                                  · exact exists_of_checkChunk tbl24 1401 25 chk24 n (by omega) (by omega)
                                                  ·
                                                    by_cases hb : n ≤ 1450
                                                    · exact exists_of_checkChunk tbl25 1426 25 chk25 n (by omega) (by omega)
                                                    ·
                                                      by_cases hb : n ≤ 1475
                                                      · exact exists_of_checkChunk tbl26 1451 25 chk26 n (by omega) (by omega)
                                                      ·
                                                        by_cases hb : n ≤ 1500
                                                        · exact exists_of_checkChunk tbl27 1476 25 chk27 n (by omega) (by omega)
                                                        ·
                                                          by_cases hb : n ≤ 1525
                                                          · exact exists_of_checkChunk tbl28 1501 25 chk28 n (by omega) (by omega)
                                                          ·
                                                            by_cases hb : n ≤ 1550
                                                            · exact exists_of_checkChunk tbl29 1526 25 chk29 n (by omega) (by omega)
                                                            ·
                                                              by_cases hb : n ≤ 1575
                                                              · exact exists_of_checkChunk tbl30 1551 25 chk30 n (by omega) (by omega)
                                                              ·
                                                                exact exists_of_checkChunk tbl31 1576 25 chk31 n (by omega) (by omega)
