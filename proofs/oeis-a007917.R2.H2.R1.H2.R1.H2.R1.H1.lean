import OMAReductions.R_oeis_a007917_R2_H2_R1_H2_R1_H2_R1

/-!
For 604 < n ≤ 1208, the log-sum-exp identity follows from the integer certificate
`∑_{k=2}^{n} 2^(φ(k)+1) < 2^(a n + 1)`: multiplying each summand by (e/2)^(φ(k)+1) ≤ (e/2)^(a n + 1)
turns it into the exponential bound.  The certificate splits the sum into a crude prefix
`2^p + (2^(p-20) - 4)`, a 20-term window below the prime `p = a n`, and the tail above `p`;
composite `k` are bounded by `2^(k - k / minFac(k) + 1)`.  A kernel check over `n ≤ 1208`
verifies the certificate at the (few) `n` where the prime gap is long.
-/

open Finset Real
open OMA.S_oeis_a007917 OMA.R_oeis_a007917_R2

namespace A007917H1

/-! ## trial division -/

private def noDivFrom (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else noDivFrom n (d + 1) f

private def isPrimeNat (n : ℕ) : Bool :=
  Nat.ble 2 n && noDivFrom n 2 n

private lemma noDivFrom_spec (n : ℕ) (f : ℕ) :
    ∀ (d : ℕ), 2 ≤ d → noDivFrom n d f = true →
      ∀ e, d ≤ e → e < d + f → e * e ≤ n → ¬ e ∣ n := by
  induction f with
  | zero => intro d hd h e hde hlt hsq; omega
  | succ f ih =>
    intro d hd h e hde hlt hsq
    unfold noDivFrom at h
    by_cases hbig : d * d > n
    · rw [if_pos hbig] at h
      nlinarith
    · rw [if_neg hbig] at h
      by_cases hm : (n % d == 0) = true
      · rw [if_pos hm] at h; exact absurd h (by decide)
      · rw [if_neg hm] at h
        have hnd : ¬ d ∣ n := fun hdvd => hm (by simp [Nat.dvd_iff_mod_eq_zero.mp hdvd])
        by_cases hed : e = d
        · subst hed; exact hnd
        · exact ih (d + 1) (by omega) h e (by omega) (by omega) hsq

private lemma isPrimeNat_spec {n : ℕ} (h : isPrimeNat n = true) : n.Prime := by
  unfold isPrimeNat at h
  rw [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h2, hnd⟩ := h
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
  intro m hm2 hmsqrt
  have hsq : m * m ≤ n := Nat.le_sqrt.mp hmsqrt
  exact noDivFrom_spec n n 2 (by decide) hnd m (by omega) (by nlinarith) hsq

private lemma noDivFrom_of_prime {n d f : ℕ} (hp : n.Prime) (hd : 2 ≤ d) :
    noDivFrom n d f = true := by
  induction f generalizing d with
  | zero => rfl
  | succ f ih =>
    unfold noDivFrom
    by_cases h1 : d * d > n
    · rw [if_pos h1]
    · rw [if_neg h1]
      by_cases h2 : (n % d == 0) = true
      · exfalso
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)
        rcases hp.eq_one_or_self_of_dvd d hdvd with h | h
        · omega
        · subst h; nlinarith [hp.two_le]
      · rw [if_neg h2]; exact ih (by omega)

private lemma isPrimeNat_of_prime {n : ℕ} (hp : n.Prime) : isPrimeNat n = true := by
  unfold isPrimeNat
  rw [Bool.and_eq_true, Nat.ble_eq]
  exact ⟨hp.two_le, noDivFrom_of_prime hp (by omega)⟩

/-! ## a small prime factor, by trial division -/

private def minFacFrom (n : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => n
  | d, f + 1 =>
    if d * d > n then n
    else if n % d == 0 then d
    else minFacFrom n (d + 1) f

private lemma minFacFrom_spec (n : ℕ) (f : ℕ) :
    ∀ (d : ℕ), 2 ≤ d → d ≤ n → d + f = n + 2 →
      (∀ e, 2 ≤ e → e < d → ¬ e ∣ n) →
      (minFacFrom n d f).Prime ∧ (minFacFrom n d f) ∣ n ∧
        d ≤ minFacFrom n d f ∧
        (∀ e, 2 ≤ e → e < minFacFrom n d f → ¬ e ∣ n) := by
  induction f with
  | zero => intro d hd hdn hsum hpre; omega
  | succ f ih =>
    intro d hd hdn hsum hpre
    unfold minFacFrom
    by_cases hbig : d * d > n
    · rw [if_pos hbig]
      have hmin : ∀ e, 2 ≤ e → e < n → ¬ e ∣ n := by
        intro e he2 helt hdvd
        rcases Nat.lt_or_ge e d with hlt | hge
        · exact hpre e he2 hlt hdvd
        · obtain ⟨k, hk⟩ := hdvd
          have hk2 : 2 ≤ k := by
            rcases Nat.lt_or_ge k 2 with hkl | hkg
            · interval_cases k
              · simp at hk; omega
              · simp at hk; omega
            · exact hkg
          have hklt : k < d := by nlinarith [hk, hbig, hge, hk2, he2]
          exact hpre k hk2 hklt ⟨e, by rw [hk]; ring⟩
      exact ⟨Nat.prime_def_lt'.mpr ⟨by omega, hmin⟩, dvd_refl n, hdn, hmin⟩
    · rw [if_neg hbig]
      by_cases hm : (n % d == 0) = true
      · rw [if_pos hm]
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hm)
        have hdprime : d.Prime :=
          Nat.prime_def_lt'.mpr ⟨by omega,
            fun m hm2 hmlt hmd => hpre m hm2 (by omega) (dvd_trans hmd hdvd)⟩
        exact ⟨hdprime, hdvd, le_rfl, hpre⟩
      · rw [if_neg hm]
        have hnd : ¬ d ∣ n := fun hdvd => hm (by simp [Nat.dvd_iff_mod_eq_zero.mp hdvd])
        have hd1 : 2 ≤ d + 1 := by omega
        have hn1 : d + 1 ≤ n := by nlinarith
        have hs1 : d + 1 + f = n + 2 := by omega
        have hp1 : ∀ e, 2 ≤ e → e < d + 1 → ¬ e ∣ n := by
          intro e he2 helt
          rcases Nat.lt_or_ge e d with hlt | hge
          · exact hpre e he2 hlt
          · have hed : e = d := by omega
            subst hed; exact hnd
        obtain ⟨h1', h2', h3', h4'⟩ := ih (d + 1) hd1 hn1 hs1 hp1
        exact ⟨h1', h2', by omega, h4'⟩

private lemma minFacFrom_two (n : ℕ) (hn : 2 ≤ n) :
    (minFacFrom n 2 n).Prime ∧ (minFacFrom n 2 n) ∣ n ∧
      (∀ e, 2 ≤ e → e < minFacFrom n 2 n → ¬ e ∣ n) := by
  have h := minFacFrom_spec n n 2 (by omega) (by omega) (by omega) (by omega)
  exact ⟨h.1, h.2.1, h.2.2.2⟩

/-! ## totients -/

private lemma totient_mul_prime_add_le {r m : ℕ} (hr : r.Prime) (hm : 0 < m) :
    (r * m).totient + m ≤ r * m := by
  have h := Nat.totient_eq_mul_prod_factors (r * m)
  have hmem : r ∈ (r * m).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hr, dvd_mul_right _ _, (Nat.mul_pos hr.pos hm).ne'⟩
  rw [← prod_erase_mul _ _ hmem] at h
  let b := ∏ q ∈ (r * m).primeFactors.erase r, (1 - (q : ℚ)⁻¹)
  have hb : b ≤ 1 := by
    apply prod_le_one
    · intro q hq
      have hpos := Nat.pos_of_mem_primeFactors (mem_of_mem_erase hq)
      have hq1 : (1 : ℚ) ≤ q := by exact_mod_cast hpos
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hq1)
    · intro q _
      exact sub_le_self _ (by positivity)
  have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne_zero
  have hr1 : (1 : ℚ) ≤ r := by exact_mod_cast hr.one_lt.le
  have hfac : 0 ≤ (1 - (r : ℚ)⁻¹) := sub_nonneg.mpr (inv_le_one_of_one_le₀ hr1)
  have hc : ((r * m).totient : ℚ) ≤ (r : ℚ) * m - m := by
    calc
      _ = ((r : ℚ) * m * (1 - (r : ℚ)⁻¹)) * b := by
        rw [h]
        change (↑(r * m : ℕ) : ℚ) * (b * (1 - (r : ℚ)⁻¹)) = _
        push_cast
        ring
      _ ≤ (r : ℚ) * m * (1 - (r : ℚ)⁻¹) := by
        simpa using mul_le_mul_of_nonneg_left hb
          (mul_nonneg (by positivity : (0 : ℚ) ≤ (r : ℚ) * m) hfac)
      _ = _ := by field_simp [hr0]
  have hout : ((r * m).totient : ℚ) + m ≤ (r : ℚ) * m := by linarith
  exact_mod_cast hout

private def phiUb (k : ℕ) : ℕ :=
  if isPrimeNat k then k - 1 else k - k / minFacFrom k 2 k

private lemma totient_le_phiUb {k : ℕ} (hk : 2 ≤ k) : k.totient ≤ phiUb k := by
  unfold phiUb
  by_cases h : isPrimeNat k = true
  · rw [if_pos h, Nat.totient_prime (isPrimeNat_spec h)]
  · rw [if_neg h]
    have hspec := minFacFrom_two k hk
    have hr : (minFacFrom k 2 k).Prime := hspec.1
    have hrd : minFacFrom k 2 k ∣ k := hspec.2.1
    have hpos : 0 < k / minFacFrom k 2 k :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hrd) hr.pos
    have hb := totient_mul_prime_add_le hr hpos
    rw [Nat.mul_div_cancel' hrd] at hb
    omega

/-! ## the integer certificate -/

private def termUb (k : ℕ) : ℕ := 2 ^ (phiUb k + 1)

private def rangeSum (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => rangeSum lo t + termUb (lo + t)

private def certVal (p n : ℕ) : ℕ :=
  2 ^ p + (2 ^ (p - 20) - 4) + rangeSum (p - 20) 20 + rangeSum (p + 1) (n - p)

private lemma rangeSum_eq (lo t : ℕ) :
    rangeSum lo t = ∑ j ∈ range t, termUb (lo + j) := by
  induction t with
  | zero => simp [rangeSum]
  | succ t ih =>
    rw [rangeSum, ih, Finset.sum_range_succ]

private lemma sum_two_pow_Ico (m : ℕ) (hm : 2 ≤ m) :
    (∑ k ∈ Ico 2 m, 2 ^ k) = 2 ^ m - 4 := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ m), ih]
    have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    have hge : 4 ≤ 2 ^ m := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    omega

private lemma sum_two_pow_cert {n : ℕ} (hn : 605 ≤ n) (hn2 : n ≤ 1208) {p : ℕ}
    (hp : p = a n) (hcert : certVal p n < 2 ^ (p + 1)) :
    (∑ k ∈ Icc 2 n, 2 ^ (k.totient + 1)) < 2 ^ (p + 1) := by
  have hn2' : 2 ≤ n := by omega
  have hpm := previousPrime_mem n hn2'
  have hpprime : p.Prime := by rw [hp]; exact hpm.1
  have hple : p ≤ n := by rw [hp]; exact hpm.2
  have hp601 : 601 ≤ p := by
    rw [hp]
    exact le_previousPrime_of_prime (by norm_num : Nat.Prime 601) (by omega)
  have htot : (∑ k ∈ Ico 2 (n + 1), 2 ^ (k.totient + 1))
      = (∑ k ∈ Ico 2 (p - 20), 2 ^ (k.totient + 1))
        + (∑ k ∈ Ico (p - 20) p, 2 ^ (k.totient + 1))
        + (∑ k ∈ Ico p (p + 1), 2 ^ (k.totient + 1))
        + (∑ k ∈ Ico (p + 1) (n + 1), 2 ^ (k.totient + 1)) := by
    have hA := sum_Ico_consecutive (f := fun k => 2 ^ (k.totient + 1))
      (by omega : 2 ≤ p - 20) (by omega : p - 20 ≤ p)
    have hB := sum_Ico_consecutive (f := fun k => 2 ^ (k.totient + 1))
      (by omega : 2 ≤ p) (by omega : p ≤ p + 1)
    have hC := sum_Ico_consecutive (f := fun k => 2 ^ (k.totient + 1))
      (by omega : 2 ≤ p + 1) (by omega : p + 1 ≤ n + 1)
    rw [← hC, ← hB, ← hA]
  have hA2 : (∑ k ∈ Ico 2 (p - 20), 2 ^ (k.totient + 1)) ≤ 2 ^ (p - 20) - 4 := by
    refine le_trans (Finset.sum_le_sum ?_) (le_of_eq (sum_two_pow_Ico (p - 20) (by omega)))
    intro k hk
    rw [Finset.mem_Ico] at hk
    refine Nat.pow_le_pow_right (by decide) ?_
    have := Nat.totient_lt k (by omega)
    omega
  have hW : (∑ k ∈ Ico (p - 20) p, 2 ^ (k.totient + 1)) ≤ rangeSum (p - 20) 20 := by
    have hidx : p - (p - 20) = 20 := by omega
    rw [sum_Ico_eq_sum_range, hidx, rangeSum_eq]
    apply Finset.sum_le_sum
    intro j hj
    have hk := totient_le_phiUb (k := p - 20 + j) (by omega)
    have hmono : 2 ^ ((p - 20 + j).totient + 1) ≤ 2 ^ (phiUb (p - 20 + j) + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact hmono
  have hM : (∑ k ∈ Ico p (p + 1), 2 ^ (k.totient + 1)) = 2 ^ p := by
    have hidx : p + 1 - p = 1 := by omega
    rw [sum_Ico_eq_sum_range, hidx, Finset.sum_range_one]
    simp only [Nat.add_zero]
    rw [Nat.totient_prime hpprime, Nat.sub_add_cancel hpprime.one_le]
  have hT : (∑ k ∈ Ico (p + 1) (n + 1), 2 ^ (k.totient + 1)) ≤ rangeSum (p + 1) (n - p) := by
    have hidx : n + 1 - (p + 1) = n - p := by omega
    rw [sum_Ico_eq_sum_range, hidx, rangeSum_eq]
    apply Finset.sum_le_sum
    intro j hj
    have hk := totient_le_phiUb (k := p + 1 + j) (by omega)
    have hmono : 2 ^ ((p + 1 + j).totient + 1) ≤ 2 ^ (phiUb (p + 1 + j) + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact hmono
  calc
    (∑ k ∈ Icc 2 n, 2 ^ (k.totient + 1))
        = ∑ k ∈ Ico 2 (n + 1), 2 ^ (k.totient + 1) := by rw [Ico_add_one_right_eq_Icc]
    _ = (∑ k ∈ Ico 2 (p - 20), 2 ^ (k.totient + 1))
          + (∑ k ∈ Ico (p - 20) p, 2 ^ (k.totient + 1))
          + (∑ k ∈ Ico p (p + 1), 2 ^ (k.totient + 1))
          + (∑ k ∈ Ico (p + 1) (n + 1), 2 ^ (k.totient + 1)) := htot
    _ ≤ (2 ^ (p - 20) - 4) + rangeSum (p - 20) 20 + 2 ^ p + rangeSum (p + 1) (n - p) := by
        rw [hM]
        exact add_le_add (add_le_add (add_le_add hA2 hW) le_rfl) hT
    _ = certVal p n := by unfold certVal; omega
    _ < 2 ^ (p + 1) := hcert

private lemma exp_bound (n p : ℕ)
    (hw : (∑ k ∈ Icc 2 n, 2 ^ (k.totient + 1) : ℕ) < 2 ^ (p + 1)) :
    (∑ k ∈ Icc 2 n, Real.exp ((k.totient : ℝ) + 1)) < Real.exp ((p : ℝ) + 1) := by
  let r := Real.exp 1 / 2
  have hr : 1 ≤ r := by
    apply (one_le_div (by norm_num : (0 : ℝ) < 2)).mpr
    simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
  have he (j : ℕ) : Real.exp ((j : ℝ) + 1) = 2 ^ (j + 1) * r ^ (j + 1) := by
    rw [← mul_pow, show 2 * r = Real.exp 1 from mul_div_cancel₀ _ (by norm_num),
      ← Real.exp_nat_mul, mul_one, Nat.cast_succ]
  have hwr : (∑ k ∈ Icc 2 n, (2 : ℝ) ^ (k.totient + 1)) < (2 : ℝ) ^ (p + 1) := by
    exact_mod_cast hw
  calc
    _ ≤ ∑ k ∈ Icc 2 n, (2 : ℝ) ^ (k.totient + 1) * r ^ (p + 1) := by
      apply sum_le_sum
      intro k hk
      have hk' : 2 ^ (k.totient + 1) < (2 : ℕ) ^ (p + 1) := by
        refine lt_of_le_of_lt ?_ hw
        exact single_le_sum (f := fun i : ℕ => 2 ^ (i.totient + 1)) (fun i _ => Nat.zero_le _) hk
      have hle := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hk'
      rw [he]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hle.le) (by positivity)
    _ < (2 : ℝ) ^ (p + 1) * r ^ (p + 1) := by
      rw [← sum_mul]
      exact mul_lt_mul_of_pos_right hwr (pow_pos (zero_lt_one.trans_le hr) _)
    _ = _ := (he p).symm

/-! ## the finite check -/

private def okN (n q : ℕ) : Bool :=
  decide (n < 605) || decide (1208 < n) || decide (¬ ((2 * (n - q) + 1) ^ 2 > q))
    || decide (certVal q n < 2 ^ (q + 1))

private def scanAux : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | t + 1, n, p =>
    let q := if isPrimeNat n then n else p
    okN n q && scanAux t (n + 1) q

set_option maxRecDepth 100000 in
private theorem scan_ok : scanAux 1206 3 2 = true := by decide +kernel

private lemma scanAux_spec (t : ℕ) : ∀ (n p : ℕ), 2 ≤ n → p = a (n - 1) →
    scanAux t n p = true →
      ∀ m, n ≤ m → m < n + t →
        m < 605 ∨ 1208 < m ∨ ¬ ((2 * (m - a m) + 1) ^ 2 > a m)
          ∨ certVal (a m) m < 2 ^ (a m + 1) := by
  induction t with
  | zero => intro n p _ _ _ m h1 h2; omega
  | succ t ih =>
    intro n p hn hp h
    simp only [scanAux, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    set q := (if isPrimeNat n then n else p) with hqdef
    have hq : q = a n := by
      by_cases hpn : isPrimeNat n = true
      · rw [hqdef, if_pos hpn]
        have hprime := isPrimeNat_spec hpn
        have h1' := (previousPrime_mem n hn).2
        have h2' := le_previousPrime_of_prime hprime le_rfl
        omega
      · rw [hqdef, if_neg hpn]
        have hnp : ¬ n.Prime := fun hh => hpn (isPrimeNat_of_prime hh)
        rw [hp]
        have hset : {p : ℕ | p.Prime ∧ p ≤ n} = {p : ℕ | p.Prime ∧ p ≤ n - 1} := by
          ext x
          constructor
          · rintro ⟨hx, hle⟩
            have hne : x ≠ n := fun hh => hnp (hh ▸ hx)
            exact ⟨hx, by omega⟩
          · rintro ⟨hx, hle⟩
            exact ⟨hx, by omega⟩
        show a (n - 1) = a n
        unfold a
        rw [hset]
    intro m hm1 hm2
    rcases Nat.eq_or_lt_of_le hm1 with hmeq | hmlt
    · unfold okN at h1
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
      rw [hq] at h1
      rw [hmeq] at h1
      tauto
    · refine ih (n + 1) q (by omega) ?_ h2 m (by omega) (by omega)
      rw [hq]
      congr 1

theorem main : OMA.R_oeis_a007917_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hlong _
  have hn2 : 2 ≤ n := by omega
  have h2eq : (2 : ℕ) = a (3 - 1) := by
    have h := previousPrime_mem 2 (by decide)
    have h1 : 2 ≤ a 2 := h.1.two_le
    have h2 : a 2 ≤ 2 := h.2
    show (2 : ℕ) = a 2
    omega
  have hspec := scanAux_spec 1206 3 2 (by decide) h2eq scan_ok n (by omega) (by omega)
  rcases hspec with h | h | h | h
  · omega
  · omega
  · exact absurd (lt_of_not_ge hlong) h
  · exact (floor_eq_iff_upper n hn2).mpr
      (exp_bound n (a n) (sum_two_pow_cert (by omega) hhi rfl h))

end A007917H1

theorem OMA.solution : OMA.R_oeis_a007917_R2_H2_R1_H2_R1_H2_R1.H1 :=
  A007917H1.main
