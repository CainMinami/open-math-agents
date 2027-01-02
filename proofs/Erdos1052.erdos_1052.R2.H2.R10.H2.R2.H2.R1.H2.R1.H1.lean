import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R2_H2_R1_H2_R1
import Mathlib
open scoped BigOperators

/-!
Step `Erdos1052.erdos_1052.R2.H2.R10.H2.R2.H2.R1.H2.R1.H1`.
An odd powerful `c` with `300 < c <= 600` is one of `343, 361, 441, 529`
(the square of the radical is at most `c`, so at most two prime factors).
For each of them the product equation
`(2^a+1) * A * prod(1+p) = 2^(a+1) * c * prod p` is impossible: taking
`r`-adic valuations gives an identity in which an odd prime `r` not dividing
`c` occurs with total valuation at most one on the right.  Valuation counting
at `r = 5, 3, 7` kills `441, 529, 361`.  For `343` the identity forces `a`
even, then `2^a + 1 = 2 mod 3` has a prime factor `r = 2 mod 3`, which is
`11` by the same identity and `11` is impossible too.  So the set of `a` is empty.
-/

namespace AuxR10

open Finset

/-! ### factorization facts -/

lemma fac_prod_primes {S : Finset ℕ} {r : ℕ} (hr : r.Prime) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).factorization r = if r ∈ S then 1 else 0 := by
  rw [Nat.factorization_prod_apply (g := fun p => p) (S := S) (fun x hx => (hS x hx).ne_zero)]
  have h1 : ∀ p ∈ S, p.factorization r = if p = r then 1 else 0 := by
    intro p hp
    by_cases hpr : p = r
    · subst hpr; rw [if_pos rfl]; exact (hS p hp).factorization_self
    · rw [if_neg hpr]
      exact Nat.factorization_eq_zero_of_not_dvd
        (fun hd => hpr ((Nat.prime_dvd_prime_iff_eq hr (hS p hp)).mp hd).symm)
  rw [Finset.sum_congr rfl h1]
  by_cases hmem : r ∈ S
  · rw [if_pos hmem, Finset.sum_eq_single r]
    · simp
    · intro p hp hpr; simp [hpr]
    · intro hnot; exact absurd hmem hnot
  · rw [if_neg hmem]
    apply Finset.sum_eq_zero
    intro p hp
    have : p ≠ r := fun e => hmem (e ▸ hp)
    simp [this]

/-- if `n = r^e * m` with `r` prime and `r` not dividing `m`, then `v_r(n) = e`. -/
lemma fac_of_eq_mul {n r m e : ℕ} (hr : r.Prime) (hm : m ≠ 0) (hnd : ¬ r ∣ m)
    (h : n = r ^ e * m) : n.factorization r = e := by
  subst h
  rw [Nat.factorization_mul (pow_ne_zero _ hr.ne_zero) hm, Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hnd]
  simp [Finsupp.smul_apply, hr.factorization_self]

lemma fac_pos_of_dvd {n r : ℕ} (hr : r.Prime) (hn : n ≠ 0) (hd : r ∣ n) :
    1 ≤ n.factorization r := by
  obtain ⟨m, rfl⟩ := hd
  have hm : m ≠ 0 := by rintro rfl; simp at hn
  rw [Nat.factorization_mul hr.ne_zero hm, Finsupp.add_apply, hr.factorization_self]
  omega

lemma not_dvd_of_fac_zero {n r : ℕ} (hr : r.Prime) (hn : n ≠ 0) (h : n.factorization r = 0) :
    ¬ r ∣ n := fun hd => by have := fac_pos_of_dvd hr hn hd; omega

lemma two_pow_mod3 : ∀ e : ℕ, 2^e % 3 = if e % 2 = 0 then 1 else 2 := by
  intro e
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    rcases Nat.mod_two_eq_zero_or_one e with h | h
    · have h1 : (e+1)%2 = 1 := by omega
      simp [h, h1]
    · have h1 : (e+1)%2 = 0 := by omega
      simp [h, h1]

lemma prime_ge3 {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : 3 ≤ p := by
  have := hp.two_le; omega

lemma prime_ge5 {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) : 5 ≤ p := by
  have hp2 := hp.two_le
  by_contra h
  push_neg at h
  interval_cases p
  · exact absurd rfl h2
  · exact absurd rfl h3
  · exact absurd hp (by decide)

/-! ### valuation identity -/

lemma val_id {a c A : ℕ} {S : Finset ℕ}
    (hc0 : c ≠ 0) (ha0 : 2 ^ a + 1 ≠ 0) (hA0 : A ≠ 0)
    (hS : ∀ p ∈ S, p.Prime)
    (heq : (2 ^ a + 1) * A * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * (∏ p ∈ S, p))
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) :
    (2 ^ a + 1).factorization r + A.factorization r + ∑ p ∈ S, (1 + p).factorization r
      = c.factorization r + (if r ∈ S then 1 else 0) := by
  have hP10 : (∏ p ∈ S, (1 + p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => by have := (hS p hp).pos; positivity)
  have hP20 : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).ne_zero)
  have h2 : (2 : ℕ) ^ (a + 1) ≠ 0 := by positivity
  have h := congrArg (fun n : ℕ => n.factorization r) heq
  rw [Nat.factorization_mul (mul_ne_zero ha0 hA0) hP10,
      Nat.factorization_mul ha0 hA0,
      Nat.factorization_mul (mul_ne_zero h2 hc0) hP20,
      Nat.factorization_mul h2 hc0] at h
  simp only [Finsupp.add_apply] at h
  rw [Nat.factorization_prod_apply (g := fun p => 1 + p) (S := S)
        (fun x hx => by have := (hS x hx).pos; positivity),
      Nat.factorization_prod_apply (g := fun p => p) (S := S) (fun x hx => (hS x hx).ne_zero)] at h
  have hpowv : ((2 : ℕ) ^ (a + 1)).factorization r = 0 := by
    rw [Nat.factorization_pow]
    have h2r : (2 : ℕ).factorization r = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun hd =>
        hr2 ((Nat.prime_dvd_prime_iff_eq hr (by norm_num : (2 : ℕ).Prime)).mp hd))
    simp [h2r]
  have hP2 : ∑ x ∈ S, x.factorization r = if r ∈ S then 1 else 0 := by
    rw [← Nat.factorization_prod_apply (g := fun p => p) (S := S) (fun x hx => (hS x hx).ne_zero)]
    exact fac_prod_primes hr hS
  rw [hpowv, hP2, zero_add] at h
  exact h

/-- an odd prime not dividing `c` that divides the left side lies in `S`. -/
lemma mem_of_dvd {a c A : ℕ} {S : Finset ℕ}
    (hc0 : c ≠ 0) (ha0 : 2 ^ a + 1 ≠ 0) (hA0 : A ≠ 0)
    (hS : ∀ p ∈ S, p.Prime)
    (heq : (2 ^ a + 1) * A * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * (∏ p ∈ S, p))
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c)
    (hd : r ∣ (2 ^ a + 1) * A * (∏ p ∈ S, (1 + p))) : r ∈ S := by
  have h2 : ¬ r ∣ (2 : ℕ) ^ (a + 1) := fun h =>
    hr2 ((Nat.prime_dvd_prime_iff_eq hr (by norm_num : (2 : ℕ).Prime)).mp
      (Nat.Prime.dvd_of_dvd_pow hr h))
  have h1 : r ∣ (2 ^ (a + 1) * c) * (∏ p ∈ S, p) := heq ▸ hd
  have hP : r ∣ ∏ p ∈ S, p := by
    rcases (Nat.Prime.dvd_mul hr).mp h1 with h | h
    · rcases (Nat.Prime.dvd_mul hr).mp h with h' | h'
      · exact absurd h' h2
      · exact absurd h' hrc
    · exact h
  obtain ⟨p, hpS, hrp⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hr) (fun p : ℕ => p)).mp hP
  have hpr : p = r := ((Nat.prime_dvd_prime_iff_eq hr (hS p hpS)).mp hrp).symm
  rw [hpr] at hpS
  exact hpS

/-- closure step: if `p ∈ S` and an odd prime `r ∤ c` divides `1 + p`, then `r ∈ S`. -/
lemma clos_mem {a c A : ℕ} {S : Finset ℕ}
    (hc0 : c ≠ 0) (ha0 : 2 ^ a + 1 ≠ 0) (hA0 : A ≠ 0)
    (hS : ∀ p ∈ S, p.Prime)
    (heq : (2 ^ a + 1) * A * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * (∏ p ∈ S, p))
    {p r : ℕ} (hp : p ∈ S) (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c)
    (hd : r ∣ 1 + p) : r ∈ S := by
  refine mem_of_dvd hc0 ha0 hA0 hS heq hr hr2 hrc ?_
  have h1 : r ∣ ∏ q ∈ S, (1 + q) :=
    dvd_trans hd (Finset.dvd_prod_of_mem (fun q => 1 + q) hp)
  exact dvd_mul_of_dvd_right h1 ((2 ^ a + 1) * A)

/-! ### a number that is 2 mod 3 has a prime factor that is 2 mod 3 -/

lemma prime_dvd_of_mod3 (n : ℕ) (hn : 2 ≤ n) (h : n % 3 = 2) :
    ∃ r, r.Prime ∧ r % 3 = 2 ∧ r ∣ n := by
  revert hn h
  refine Nat.strong_induction_on n ?_
  intro k ih hk hmod3
  by_cases hp : k.Prime
  · exact ⟨k, hp, hmod3, dvd_rfl⟩
  · obtain ⟨x, y, hx, hy, hxy⟩ := (Nat.not_prime_iff_exists_mul_eq hk).mp hp
    have hx2 : 2 ≤ x := by
      rcases Nat.lt_or_ge x 2 with hlt | hge
      · interval_cases x
        · rw [zero_mul] at hxy; omega
        · rw [one_mul] at hxy; omega
      · exact hge
    have hy2 : 2 ≤ y := by
      rcases Nat.lt_or_ge y 2 with hlt | hge
      · interval_cases y
        · rw [mul_zero] at hxy; omega
        · rw [mul_one] at hxy; omega
      · exact hge
    have hmul : (x % 3) * (y % 3) % 3 = 2 := by
      rw [← Nat.mul_mod, hxy]; exact hmod3
    have hxlt : x % 3 < 3 := Nat.mod_lt _ (by decide)
    have hylt : y % 3 < 3 := Nat.mod_lt _ (by decide)
    have hcase : x % 3 = 2 ∨ y % 3 = 2 := by
      interval_cases hxa : x % 3 <;> interval_cases hyb : y % 3 <;> simp_all
    rcases hcase with hx2' | hy2'
    · obtain ⟨r, hr, hr3, hrd⟩ := ih x hx hx2 hx2'
      exact ⟨r, hr, hr3, hxy ▸ dvd_mul_of_dvd_left hrd y⟩
    · obtain ⟨r, hr, hr3, hrd⟩ := ih y hy hy2 hy2'
      exact ⟨r, hr, hr3, hxy ▸ dvd_mul_of_dvd_right hrd x⟩

/-! ### classification of the odd powerful numbers in (300, 600] -/

lemma fac_ne_two {c : ℕ} (hodd : Odd c) :
    ∀ p ∈ c.primeFactors, p ≠ 2 := by
  intro p hp h2
  obtain ⟨k, hk⟩ := hodd
  have hd : 2 ∣ c := h2 ▸ Nat.dvd_of_mem_primeFactors hp
  obtain ⟨m, hm⟩ := hd
  omega

lemma sq_dvd_of_pow {c : ℕ} (hc0 : c ≠ 0)
    (hpow : ∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) :
    ∀ p ∈ c.primeFactors, p.Prime ∧ p ^ 2 ∣ c := by
  intro p hp
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
  refine ⟨hp', ?_⟩
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp'.ne_zero) hc0, Finsupp.le_def]
  intro r
  by_cases h : r = p
  · rw [h, Nat.factorization_pow_self hp']
    exact hpow p hp
  · have hzero : (p ^ 2).factorization r = 0 := by
      rw [Nat.factorization_pow, hp'.factorization]
      simp [Finsupp.smul_apply, Ne.symm h]
    rw [hzero]; exact Nat.zero_le _

lemma prod_sq_dvd {c : ℕ} (hc0 : c ≠ 0)
    (hpow : ∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) :
    ∀ T ⊆ c.primeFactors, (∏ p ∈ T, p ^ 2) ∣ c := by
  intro T hT
  have hT0 : (∏ p ∈ T, p ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => by
      have := (Nat.prime_of_mem_primeFactors (hT hp)).pos; positivity)
  rw [← Nat.factorization_le_iff_dvd hT0 hc0, Finsupp.le_def]
  intro r
  rw [Nat.factorization_prod_apply (fun p hp => by
      have := (Nat.prime_of_mem_primeFactors (hT hp)).pos; positivity)]
  have hterm : ∀ p ∈ T, (p ^ 2).factorization r = if p = r then 2 else 0 := by
    intro p hp
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors (hT hp)
    by_cases h : p = r
    · subst h; rw [if_pos rfl, Nat.factorization_pow_self hp']
    · rw [if_neg h, Nat.factorization_pow, hp'.factorization]
      simp [Finsupp.smul_apply, Ne.symm h]
  rw [Finset.sum_congr rfl hterm]
  by_cases hr : r ∈ T
  · have hval : ∑ p ∈ T, (if p = r then 2 else 0) = 2 := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro p hp hpr; simp [hpr]
      · intro hnot; exact absurd hr hnot
    rw [hval]
    exact hpow r (hT hr)
  · have hzero : ∑ p ∈ T, (if p = r then 2 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      have hpr : p ≠ r := fun e => hr (e ▸ hp)
      simp [hpr]
    rw [hzero]
    exact Nat.zero_le _

lemma card_le_two (c : ℕ) (hlo : 300 < c) (hhi : c ≤ 600) (hodd : Odd c)
    (hpow : ∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) :
    c.primeFactors.card ≤ 2 := by
  have hc0 : c ≠ 0 := by omega
  have hodd_pf := fac_ne_two hodd
  have hprod_dvd := prod_sq_dvd hc0 hpow
  by_contra hc
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ c.primeFactors.card)
  have hTprime : ∀ p ∈ T, p.Prime ∧ 3 ≤ p := by
    intro p hp
    refine ⟨Nat.prime_of_mem_primeFactors (hTsub hp), ?_⟩
    exact prime_ge3 (Nat.prime_of_mem_primeFactors (hTsub hp)) (hodd_pf p (hTsub hp))
  have hd7 : ∃ d ∈ T, 7 ≤ d := by
    by_contra hcon
    push_neg at hcon
    have hBcard : (T.filter (fun p => p ≤ 6)).card ≤ 2 := by
      calc (T.filter (fun p => p ≤ 6)).card
          ≤ ({3, 5} : Finset ℕ).card := by
            apply Finset.card_le_card
            intro p hp
            simp only [Finset.mem_filter] at hp
            have h3 : 3 ≤ p := (hTprime p hp.1).2
            have h6 : p ≤ 6 := hp.2
            have hq : p.Prime := (hTprime p hp.1).1
            interval_cases p
            · simp
            · exact absurd hq (by decide)
            · simp
            · exact absurd hq (by decide)
        _ = 2 := by decide
    have htot := Finset.card_filter_add_card_filter_not (s := T) (p := fun p => p ≤ 6)
    have hpos : 0 < (T.filter (fun p => ¬ p ≤ 6)).card := by omega
    obtain ⟨d, hdmem⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at hdmem
    have h7 : d < 7 := hcon d hdmem.1
    omega
  obtain ⟨d, hdT, hd7⟩ := hd7
  have hecard : (T.erase d).card = 2 := by
    rw [Finset.card_erase_of_mem hdT, hTcard]
  obtain ⟨x, y, hxy, heq2⟩ := Finset.card_eq_two.mp hecard
  have hxT : x ∈ T := Finset.mem_of_mem_erase (by rw [heq2]; simp)
  have hyT : y ∈ T := Finset.mem_of_mem_erase (by rw [heq2]; simp)
  have hxpr := hTprime x hxT
  have hypr := hTprime y hyT
  have hxy15 : 15 ≤ x * y := by
    have hx5 : x = 3 ∨ 5 ≤ x := by
      rcases Nat.lt_or_ge x 5 with h | h
      · have h3x : 3 ≤ x := hxpr.2
        interval_cases x using h3x, h
        · exact Or.inl rfl
        · exact absurd hxpr.1 (by decide)
      · exact Or.inr h
    have hy5 : y = 3 ∨ 5 ≤ y := by
      rcases Nat.lt_or_ge y 5 with h | h
      · have h3y : 3 ≤ y := hypr.2
        interval_cases y using h3y, h
        · exact Or.inl rfl
        · exact absurd hypr.1 (by decide)
      · exact Or.inr h
    rcases hx5 with h' | h' <;> rcases hy5 with h'' | h''
    · exfalso; apply hxy; rw [h', h'']
    · rw [h']; omega
    · rw [h'']; omega
    · nlinarith
  have hprodT : ∏ p ∈ T, p = d * (x * y) := by
    rw [← Finset.mul_prod_erase T (fun p => p) hdT, heq2, Finset.prod_pair hxy]
  have hprod105 : 105 ≤ ∏ p ∈ T, p := by
    rw [hprodT]
    calc (105 : ℕ) = 7 * 15 := by norm_num
      _ ≤ d * (x * y) := Nat.mul_le_mul hd7 hxy15
  have hdvd := hprod_dvd T hTsub
  have hle : ∏ p ∈ T, p ^ 2 ≤ c := Nat.le_of_dvd (by omega) hdvd
  rw [Finset.prod_pow] at hle
  have h105 : 105 ^ 2 ≤ (∏ p ∈ T, p) ^ 2 := Nat.pow_le_pow_left hprod105 2
  norm_num at h105
  omega

lemma eq_of_card_one (c : ℕ) (hlo : 300 < c) (hhi : c ≤ 600) (hodd : Odd c)
    (hpow : ∀ q ∈ c.primeFactors, 2 ≤ c.factorization q)
    (hcard1 : c.primeFactors.card = 1) :
    c = 343 ∨ c = 361 ∨ c = 441 ∨ c = 529 := by
  have hc0 : c ≠ 0 := by omega
  obtain ⟨p, hPeq⟩ := Finset.card_eq_one.mp hcard1
  have hpmem : p ∈ c.primeFactors := by rw [hPeq]; simp
  have hpP : p.Prime := Nat.prime_of_mem_primeFactors hpmem
  set v := c.factorization p with hv_def
  have hpe : 2 ≤ v := by rw [hv_def]; exact hpow p hpmem
  have hceq : c = p ^ v := by
    have h1 := Nat.prod_primeFactors_pow_factorization hc0
    rw [hPeq, Finset.prod_singleton] at h1
    rw [hv_def]; exact h1
  have hp3 : 3 ≤ p := prime_ge3 hpP (fac_ne_two hodd p hpmem)
  have hsqp : p ^ 2 ∣ c := (sq_dvd_of_pow hc0 hpow p hpmem).2
  have hp2le : p ^ 2 ≤ 600 := le_trans (Nat.le_of_dvd (by omega) hsqp) hhi
  have hp24 : p ≤ 24 := by
    by_contra h
    rw [not_le] at h
    have h25 : (25 : ℕ) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (Nat.succ_le_of_lt h) 2
    norm_num at h25
    omega
  have hp23 : p ≤ 23 := by
    by_contra h
    rw [not_le] at h
    have h24 : 24 ≤ p := Nat.succ_le_of_lt h
    have hp24' : p = 24 := le_antisymm hp24 h24
    rw [hp24'] at hpP
    exact absurd hpP (by decide)
  have hv5 : v ≤ 5 := by
    have h3v : 3 ^ v ≤ p ^ v := Nat.pow_le_pow_left hp3 v
    have hle600 : p ^ v ≤ 600 := by rw [← hceq]; omega
    by_contra h
    rw [not_le] at h
    have h6 : 6 ≤ v := Nat.succ_le_of_lt h
    have h36 : 3 ^ 6 ≤ 3 ^ v := Nat.pow_le_pow_right (by norm_num : 0 < 3) h6
    norm_num at h36
    omega
  interval_cases p <;>
    first | (exfalso; exact absurd hpP (by decide))
          | (interval_cases v <;> (rw [hceq] at hlo hhi ⊢; first | omega | decide))

lemma eq_of_card_two (c : ℕ) (hlo : 300 < c) (hhi : c ≤ 600) (hodd : Odd c)
    (hpow : ∀ q ∈ c.primeFactors, 2 ≤ c.factorization q)
    (hcard2 : c.primeFactors.card = 2) :
    c = 343 ∨ c = 361 ∨ c = 441 ∨ c = 529 := by
  have hc0 : c ≠ 0 := by omega
  obtain ⟨p, q, hpq, hPeq⟩ := Finset.card_eq_two.mp hcard2
  have hpmem : p ∈ c.primeFactors := by rw [hPeq]; simp
  have hqmem : q ∈ c.primeFactors := by rw [hPeq]; simp
  have hpP : p.Prime := Nat.prime_of_mem_primeFactors hpmem
  have hqP : q.Prime := Nat.prime_of_mem_primeFactors hqmem
  have hpn2 : p ≠ 2 := fac_ne_two hodd p hpmem
  have hqn2 : q ≠ 2 := fac_ne_two hodd q hqmem
  set e := c.factorization p with he_def
  set f := c.factorization q with hf_def
  have he : 2 ≤ e := by rw [he_def]; exact hpow p hpmem
  have hf : 2 ≤ f := by rw [hf_def]; exact hpow q hqmem
  have hceq : c = p ^ e * q ^ f := by
    have h1 := Nat.prod_primeFactors_pow_factorization hc0
    rw [hPeq, Finset.prod_pair hpq] at h1
    rw [he_def, hf_def]; exact h1
  have hp3 : 3 ≤ p := prime_ge3 hpP hpn2
  have hq3 : 3 ≤ q := prime_ge3 hqP hqn2
  have hpq24 : p * q ≤ 24 := by
    have h1 : p ^ 2 ≤ p ^ e := Nat.pow_le_pow_right hpP.pos he
    have h2 : q ^ 2 ≤ q ^ f := Nat.pow_le_pow_right hqP.pos hf
    have hle : p ^ 2 * q ^ 2 ≤ c := by
      rw [hceq]; exact Nat.mul_le_mul h1 h2
    have hsq' : p ^ 2 * q ^ 2 = (p * q) ^ 2 := by ring
    rw [hsq'] at hle
    by_contra h
    rw [not_le] at h
    have h25 : (25 : ℕ) ^ 2 ≤ (p * q) ^ 2 := Nat.pow_le_pow_left (Nat.succ_le_of_lt h) 2
    norm_num at h25
    omega
  have h3 : p = 3 ∨ q = 3 := by
    by_contra h
    push_neg at h
    have hp5 := prime_ge5 hpP hpn2 h.1
    have hq5 := prime_ge5 hqP hqn2 h.2
    nlinarith
  have he5 : e ≤ 5 := by
    have h1 : p ^ e ∣ c := by rw [hceq]; exact dvd_mul_right _ _
    have hle : p ^ e ≤ 600 := le_trans (Nat.le_of_dvd (by omega) h1) hhi
    have h3v : 3 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp3 e
    by_contra h
    rw [not_le] at h
    have h6 : 6 ≤ e := Nat.succ_le_of_lt h
    have h36 : 3 ^ 6 ≤ 3 ^ e := Nat.pow_le_pow_right (by norm_num : 0 < 3) h6
    norm_num at h36
    omega
  have hf5 : f ≤ 5 := by
    have h1 : q ^ f ∣ c := by rw [hceq]; exact dvd_mul_left _ _
    have hle : q ^ f ≤ 600 := le_trans (Nat.le_of_dvd (by omega) h1) hhi
    have h3v : 3 ^ f ≤ q ^ f := Nat.pow_le_pow_left hq3 f
    by_contra h
    rw [not_le] at h
    have h6 : 6 ≤ f := Nat.succ_le_of_lt h
    have h36 : 3 ^ 6 ≤ 3 ^ f := Nat.pow_le_pow_right (by norm_num : 0 < 3) h6
    norm_num at h36
    omega
  rcases h3 with h3' | h3'
  · subst h3'
    have hq8 : q ≤ 8 := by nlinarith
    have hq5 : 5 ≤ q := prime_ge5 hqP hqn2 (by omega : q ≠ 3)
    interval_cases q
    · interval_cases e <;> interval_cases f <;>
        (rw [hceq] at hlo hhi ⊢; first | omega | decide)
    · exact absurd hqP (by decide)
    · interval_cases e <;> interval_cases f <;>
        (rw [hceq] at hlo hhi ⊢; first | omega | decide)
    · exact absurd hqP (by decide)
  · subst h3'
    have hp8 : p ≤ 8 := by nlinarith
    have hp5 : 5 ≤ p := prime_ge5 hpP hpn2 (by omega : p ≠ 3)
    interval_cases p
    · interval_cases e <;> interval_cases f <;>
        (rw [hceq] at hlo hhi ⊢; first | omega | decide)
    · exact absurd hpP (by decide)
    · interval_cases e <;> interval_cases f <;>
        (rw [hceq] at hlo hhi ⊢; first | omega | decide)
    · exact absurd hpP (by decide)

lemma classify (c : ℕ) (hlo : 300 < c) (hhi : c ≤ 600) (hodd : Odd c)
    (hpow : ∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) :
    c = 343 ∨ c = 361 ∨ c = 441 ∨ c = 529 := by
  have hc0 : c ≠ 0 := by omega
  have hcard_pos : 1 ≤ c.primeFactors.card := by
    by_contra h
    have h0 : c.primeFactors.card = 0 := by omega
    have hempty := Finset.card_eq_zero.mp h0
    have h1 := Nat.prod_primeFactors_pow_factorization hc0
    rw [hempty] at h1
    simp at h1
    omega
  have hle := card_le_two c hlo hhi hodd hpow
  have hcases : c.primeFactors.card = 1 ∨ c.primeFactors.card = 2 := by omega
  rcases hcases with h1 | h2
  · exact eq_of_card_one c hlo hhi hodd hpow h1
  · exact eq_of_card_two c hlo hhi hodd hpow h2

/-! ### the four cases of the product equation -/

lemma case441 (a : ℕ) (S : Finset ℕ) (hSp : ∀ p ∈ S, p.Prime)
    (heq : (2 ^ a + 1) * (∏ q ∈ (441 : ℕ).primeFactors, (1 + q ^ (441 : ℕ).factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * 441 * (∏ p ∈ S, p)) : False := by
  have hpf : (441 : ℕ).primeFactors = {3, 7} := by
    rw [show (441 : ℕ) = 3 ^ 2 * 7 ^ 2 by norm_num,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_prime_pow (by norm_num) (by norm_num),
      Nat.primeFactors_prime_pow (by norm_num) (by norm_num)]
    ext x; simp
  have hv3 : (441 : ℕ).factorization 3 = 2 :=
    fac_of_eq_mul (n := 441) (r := 3) (m := 49) (e := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hv7 : (441 : ℕ).factorization 7 = 2 :=
    fac_of_eq_mul (n := 441) (r := 7) (m := 9) (e := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hA : (∏ q ∈ (441 : ℕ).primeFactors, (1 + q ^ (441 : ℕ).factorization q)) = 500 := by
    rw [hpf, Finset.prod_pair (by norm_num : (3 : ℕ) ≠ 7), hv3, hv7]; norm_num
  rw [hA] at heq
  have hv := val_id (a := a) (c := 441) (A := 500) (S := S)
    (by norm_num) (by positivity) (by norm_num) hSp heq (r := 5) (by norm_num) (by norm_num)
  have h500 : (500 : ℕ).factorization 5 = 3 :=
    fac_of_eq_mul (n := 500) (r := 5) (m := 4) (e := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h441 : (441 : ℕ).factorization 5 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  rw [h500, h441, zero_add] at hv
  have hsum : 0 ≤ ∑ p ∈ S, (1 + p).factorization 5 := Finset.sum_nonneg (fun q _ => Nat.zero_le _)
  split_ifs at hv <;> omega

lemma case529 (a : ℕ) (S : Finset ℕ) (hSp : ∀ p ∈ S, p.Prime)
    (heq : (2 ^ a + 1) * (∏ q ∈ (529 : ℕ).primeFactors, (1 + q ^ (529 : ℕ).factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * 529 * (∏ p ∈ S, p)) : False := by
  have hpf : (529 : ℕ).primeFactors = {23} := by
    rw [show (529 : ℕ) = 23 ^ 2 by norm_num]
    exact Nat.primeFactors_prime_pow (by norm_num) (by norm_num)
  have hv23 : (529 : ℕ).factorization 23 = 2 := by
    rw [show (529 : ℕ) = 23 ^ 2 by norm_num]
    exact Nat.factorization_pow_self (by norm_num)
  have hA : (∏ q ∈ (529 : ℕ).primeFactors, (1 + q ^ (529 : ℕ).factorization q)) = 530 := by
    rw [hpf, Finset.prod_singleton, hv23]; norm_num
  rw [hA] at heq
  have hc0 : (529 : ℕ) ≠ 0 := by norm_num
  have ha0 : (2 : ℕ) ^ a + 1 ≠ 0 := by positivity
  have hA0 : (530 : ℕ) ≠ 0 := by norm_num
  have h5S : (5 : ℕ) ∈ S :=
    mem_of_dvd hc0 ha0 hA0 hSp heq (r := 5) (by norm_num) (by norm_num) (by norm_num)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by norm_num : (5 : ℕ) ∣ 530) (2 ^ a + 1)) _)
  have h53S : (53 : ℕ) ∈ S :=
    mem_of_dvd hc0 ha0 hA0 hSp heq (r := 53) (by norm_num) (by norm_num) (by norm_num)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by norm_num : (53 : ℕ) ∣ 530) (2 ^ a + 1)) _)
  have h3S : (3 : ℕ) ∈ S :=
    clos_mem hc0 ha0 hA0 hSp heq (p := 53) h53S (r := 3) (by norm_num) (by norm_num)
      (by norm_num : ¬ (3 : ℕ) ∣ 529) (by norm_num : (3 : ℕ) ∣ 1 + 53)
  have hv := val_id (a := a) (c := 529) (A := 530) (S := S)
    hc0 ha0 hA0 hSp heq (r := 3) (by norm_num) (by norm_num)
  have h1 : (530 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  have h2 : (529 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  rw [h1, h2, zero_add, if_pos h3S] at hv
  have h54 : (1 + 53).factorization 3 = 3 :=
    fac_of_eq_mul (n := 1 + 53) (r := 3) (m := 2) (e := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hle : (1 + 53).factorization 3 ≤ ∑ p ∈ S, (1 + p).factorization 3 :=
    Finset.single_le_sum (f := fun p => (1 + p).factorization 3) (fun q _ => Nat.zero_le _) h53S
  omega

lemma case361 (a : ℕ) (S : Finset ℕ) (hSp : ∀ p ∈ S, p.Prime)
    (heq : (2 ^ a + 1) * (∏ q ∈ (361 : ℕ).primeFactors, (1 + q ^ (361 : ℕ).factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * 361 * (∏ p ∈ S, p)) : False := by
  have hpf : (361 : ℕ).primeFactors = {19} := by
    rw [show (361 : ℕ) = 19 ^ 2 by norm_num]
    exact Nat.primeFactors_prime_pow (by norm_num) (by norm_num)
  have hv19 : (361 : ℕ).factorization 19 = 2 := by
    rw [show (361 : ℕ) = 19 ^ 2 by norm_num]
    exact Nat.factorization_pow_self (by norm_num)
  have hA : (∏ q ∈ (361 : ℕ).primeFactors, (1 + q ^ (361 : ℕ).factorization q)) = 362 := by
    rw [hpf, Finset.prod_singleton, hv19]; norm_num
  rw [hA] at heq
  have hc0 : (361 : ℕ) ≠ 0 := by norm_num
  have ha0 : (2 : ℕ) ^ a + 1 ≠ 0 := by positivity
  have hA0 : (362 : ℕ) ≠ 0 := by norm_num
  have h181S : (181 : ℕ) ∈ S :=
    mem_of_dvd hc0 ha0 hA0 hSp heq (r := 181) (by norm_num) (by norm_num) (by norm_num)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by norm_num : (181 : ℕ) ∣ 362) (2 ^ a + 1)) _)
  have h7S : (7 : ℕ) ∈ S :=
    clos_mem hc0 ha0 hA0 hSp heq (p := 181) h181S (r := 7) (by norm_num) (by norm_num)
      (by norm_num : ¬ (7 : ℕ) ∣ 361) (by norm_num : (7 : ℕ) ∣ 1 + 181)
  have h13S : (13 : ℕ) ∈ S :=
    clos_mem hc0 ha0 hA0 hSp heq (p := 181) h181S (r := 13) (by norm_num) (by norm_num)
      (by norm_num : ¬ (13 : ℕ) ∣ 361) (by norm_num : (13 : ℕ) ∣ 1 + 181)
  have hv := val_id (a := a) (c := 361) (A := 362) (S := S)
    hc0 ha0 hA0 hSp heq (r := 7) (by norm_num) (by norm_num)
  have h1 : (362 : ℕ).factorization 7 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  have h2 : (361 : ℕ).factorization 7 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  rw [h1, h2, zero_add, if_pos h7S] at hv
  have hsub : ({181, 13} : Finset ℕ) ⊆ S := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  have hle2 : ∑ p ∈ ({181, 13} : Finset ℕ), (1 + p).factorization 7
      ≤ ∑ p ∈ S, (1 + p).factorization 7 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => Nat.zero_le _)
  have hsum2 : ∑ p ∈ ({181, 13} : Finset ℕ), (1 + p).factorization 7 = 2 := by
    rw [Finset.sum_pair (by norm_num : (181 : ℕ) ≠ 13)]
    have e1 : (1 + 181).factorization 7 = 1 :=
      fac_of_eq_mul (n := 1 + 181) (r := 7) (m := 26) (e := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have e2 : (1 + 13).factorization 7 = 1 :=
      fac_of_eq_mul (n := 1 + 13) (r := 7) (m := 2) (e := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [e1, e2]
  omega

lemma case343 (a : ℕ) (ha : 5 ≤ a) (S : Finset ℕ) (hSp : ∀ p ∈ S, p.Prime)
    (heq : (2 ^ a + 1) * (∏ q ∈ (343 : ℕ).primeFactors, (1 + q ^ (343 : ℕ).factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * 343 * (∏ p ∈ S, p))
    (hrout : ∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ 343 →
      r ∣ (2 ^ a + 1) * (∏ q ∈ (343 : ℕ).primeFactors, (1 + q ^ (343 : ℕ).factorization q)) →
      r ∈ S) : False := by
  have hpf : (343 : ℕ).primeFactors = {7} := by
    rw [show (343 : ℕ) = 7 ^ 3 by norm_num]
    exact Nat.primeFactors_prime_pow (by norm_num) (by norm_num)
  have hv7 : (343 : ℕ).factorization 7 = 3 := by
    rw [show (343 : ℕ) = 7 ^ 3 by norm_num]
    exact Nat.factorization_pow_self (by norm_num)
  have hA : (∏ q ∈ (343 : ℕ).primeFactors, (1 + q ^ (343 : ℕ).factorization q)) = 344 := by
    rw [hpf, Finset.prod_singleton, hv7]; norm_num
  have hrout' : ∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ 343 → r ∣ (2 ^ a + 1) * 344 → r ∈ S := by
    intro r hr hr2 hrc hd
    exact hrout r hr hr2 hrc (by rwa [← hA] at hd)
  rw [hA] at heq
  have hc0 : (343 : ℕ) ≠ 0 := by norm_num
  have ha0 : (2 : ℕ) ^ a + 1 ≠ 0 := by positivity
  have hA0 : (344 : ℕ) ≠ 0 := by norm_num
  have h43 : (43 : ℕ) ∈ S :=
    hrout' 43 (by norm_num) (by norm_num) (by norm_num)
      (dvd_mul_of_dvd_right (by norm_num : (43 : ℕ) ∣ 344) (2 ^ a + 1))
  have h11 : (11 : ℕ) ∈ S :=
    clos_mem hc0 ha0 hA0 hSp heq (p := 43) h43 (r := 11) (by norm_num) (by norm_num)
      (by norm_num : ¬ (11 : ℕ) ∣ 343) (by norm_num : (11 : ℕ) ∣ 1 + 43)
  have h3 : (3 : ℕ) ∈ S :=
    clos_mem hc0 ha0 hA0 hSp heq (p := 11) h11 (r := 3) (by norm_num) (by norm_num)
      (by norm_num : ¬ (3 : ℕ) ∣ 343) (by norm_num : (3 : ℕ) ∣ 1 + 11)
  -- valuation at 3
  have hv3 := val_id (a := a) (c := 343) (A := 344) (S := S)
    hc0 ha0 hA0 hSp heq (r := 3) (by norm_num) (by norm_num)
  have h344_3 : (344 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  have h343_3 : (343 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  rw [h344_3, h343_3, zero_add, if_pos h3] at hv3
  have h12 : (1 + 11).factorization 3 = 1 :=
    fac_of_eq_mul (n := 1 + 11) (r := 3) (m := 4) (e := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hle11 : (1 + 11).factorization 3 ≤ ∑ p ∈ S, (1 + p).factorization 3 :=
    Finset.single_le_sum (f := fun p => (1 + p).factorization 3) (fun q _ => Nat.zero_le _) h11
  have hN3 : (2 ^ a + 1).factorization 3 = 0 := by omega
  have hsum3 : ∑ p ∈ S, (1 + p).factorization 3 = 1 := by omega
  have h3nd : ¬ (3 : ℕ) ∣ 2 ^ a + 1 := not_dvd_of_fac_zero (r := 3) (by norm_num) ha0 hN3
  -- a is even
  have haeven : a % 2 = 0 := by
    by_contra h
    have h1 : a % 2 = 1 := by omega
    have hm := two_pow_mod3 a
    rw [if_neg (by omega : ¬ a % 2 = 0)] at hm
    have h0 : (2 ^ a + 1) % 3 = 0 := by rw [Nat.add_mod, hm]
    exact h3nd (Nat.dvd_iff_mod_eq_zero.mpr h0)
  have hNmod : (2 ^ a + 1) % 3 = 2 := by
    have hm := two_pow_mod3 a
    rw [if_pos haeven] at hm
    rw [Nat.add_mod, hm]
  have hN2 : 2 ≤ 2 ^ a + 1 := by
    have h1 : 2 ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 1 ≤ a)
    norm_num at h1
    omega
  obtain ⟨r, hrp, hr3, hrdvd⟩ := prime_dvd_of_mod3 (2 ^ a + 1) hN2 hNmod
  have hr2 : r ≠ 2 := by
    rintro rfl
    have h1 : (2 : ℕ) ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    have h2 : (2 : ℕ) ∣ (2 ^ a + 1) - 2 ^ a := Nat.dvd_sub hrdvd h1
    have h3 : 2 ^ a + 1 - 2 ^ a = 1 := by omega
    rw [h3] at h2
    omega
  have hrc : ¬ r ∣ 343 := by
    intro hd
    have h' : r ∣ (7 : ℕ) ^ 3 := by rwa [show (7 : ℕ) ^ 3 = 343 by norm_num]
    have h7 : r ∣ 7 := Nat.Prime.dvd_of_dvd_pow hrp h'
    have hr7 : r = 7 := (Nat.prime_dvd_prime_iff_eq hrp (by norm_num : (7 : ℕ).Prime)).mp h7
    omega
  have hrS : r ∈ S := hrout' r hrp hr2 hrc (dvd_mul_of_dvd_left hrdvd 344)
  -- valuation at 11
  have hv11 := val_id (a := a) (c := 343) (A := 344) (S := S)
    hc0 ha0 hA0 hSp heq (r := 11) (by norm_num) (by norm_num)
  have h344_11 : (344 : ℕ).factorization 11 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  have h343_11 : (343 : ℕ).factorization 11 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  rw [h344_11, h343_11, zero_add, if_pos h11] at hv11
  have h44 : (1 + 43).factorization 11 = 1 :=
    fac_of_eq_mul (n := 1 + 43) (r := 11) (m := 4) (e := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hle43 : (1 + 43).factorization 11 ≤ ∑ p ∈ S, (1 + p).factorization 11 :=
    Finset.single_le_sum (f := fun p => (1 + p).factorization 11) (fun q _ => Nat.zero_le _) h43
  have hN11 : (2 ^ a + 1).factorization 11 = 0 := by omega
  have hr11 : r ≠ 11 := by
    rintro rfl
    exact not_dvd_of_fac_zero (r := 11) (by norm_num) ha0 hN11 hrdvd
  -- contradiction with the valuation at 3
  have hexcl : ¬ (3 : ℕ) ∣ 1 + r := by
    intro hd
    have hpos : 1 ≤ (1 + r).factorization 3 :=
      fac_pos_of_dvd (r := 3) (by norm_num) (by positivity) hd
    have hsub : ({r, 11} : Finset ℕ) ⊆ S := by
      intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    have hle2 : ∑ p ∈ ({r, 11} : Finset ℕ), (1 + p).factorization 3
        ≤ ∑ p ∈ S, (1 + p).factorization 3 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => Nat.zero_le _)
    rw [Finset.sum_pair hr11] at hle2
    omega
  have h3d : (3 : ℕ) ∣ 1 + r := by
    rw [Nat.dvd_iff_mod_eq_zero]; omega
  exact hexcl h3d

end AuxR10

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R2_H2_R1_H2_R1.H1 := by
  intro c hlo hhi hodd h9 hcard hpow hne
  refine Set.finite_empty.subset ?_
  rintro a ⟨ha5, S, hS4, hSle, hcardS, hSprime, heq, hrout⟩
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => (hSprime p hp).1
  have hcls := AuxR10.classify c hlo hhi hodd hpow
  rcases hcls with hc | hc | hc | hc
  · subst hc
    exact AuxR10.case343 a ha5 S hSp heq hrout
  · subst hc
    exact AuxR10.case361 a S hSp heq
  · subst hc
    exact AuxR10.case441 a S hSp heq
  · subst hc
    exact AuxR10.case529 a S hSp heq
