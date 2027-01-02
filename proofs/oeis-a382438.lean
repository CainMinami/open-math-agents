import OMAStatements.S_oeis_a382438
import Mathlib

theorem OMA.red {k n u i p : ℕ} (H : OMA.S_oeis_a382438.InSeq k) (hn : n ∣ k) (hu : u ∣ k ^ i)
    (hp : p.Prime) (hpr : p ∣ u % n) (hne : u % n ≠ 0) : p ∣ k := by
  have hk := Nat.zero_lt_of_lt H.1
  have hu0 := Nat.pos_of_dvd_of_pos hu (pow_pos hk i)
  obtain ⟨c, rfl⟩ := exists_eq_mul_left_of_dvd hn
  have hc := Nat.pos_of_mul_pos_right hk
  refine H.2.2 (c * u) (Nat.mul_pos hc hu0) (fun q h => ?_) p ?_
  · have hq := Nat.prime_of_mem_primeFactors h
    exact ((Nat.Prime.dvd_mul hq).1 (Nat.dvd_of_mem_primeFactors h)).elim (·.mul_right _)
      fun h => hq.dvd_of_dvd_pow (h.trans hu)
  · rw [Nat.mem_primeFactors, Nat.mul_mod_mul_left]
    exact ⟨hp, hpr.mul_left _, mul_ne_zero hc.ne' hne⟩

theorem OMA.f3 {k n p a b : ℕ} (H : OMA.S_oeis_a382438.InSeq k) (hp : p.Prime) (hpk : p ∣ k)
    (hnk : n ∣ k) (hn : 1 < n) (hpn : ¬ p ∣ n) (hc : k ∣ p ^ a * n ^ b) (i : ℕ) :
    ∃ g, p ^ i % n = p ^ g := by
  have hne : p ^ i % n ≠ 0 := fun h => by
    have := ((hp.coprime_iff_not_dvd.2 hpn).pow_left i).symm.eq_one_of_dvd (Nat.dvd_of_mod_eq_zero h)
    omega
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hne fun hd h => ?_⟩
  have h' := (OMA.red H hnk (pow_dvd_pow_of_dvd hpk i) hd h hne).trans hc
  refine (Nat.prime_dvd_prime_iff_eq hd hp).1
    (((Nat.Prime.dvd_mul hd).1 h').elim hd.dvd_of_dvd_pow fun h' => ?_)
  exact hd.dvd_of_dvd_pow ((Nat.dvd_mod_iff (hd.dvd_of_dvd_pow h')).1 h)

theorem OMA.f4 {p n : ℕ} (hp : p.Prime) (hn : 1 < n) (hn1 : n % p = 1)
    (hpow : ∀ i : ℕ, ∃ g, p ^ i % n = p ^ g) : ∃ f, (p - 1) * n + 1 = p ^ f := by
  obtain ⟨e, hle, hlt⟩ : ∃ e, p ^ e ≤ n ∧ n < p ^ (e + 1) :=
    ⟨_, Nat.pow_log_le_self p (by omega), Nat.lt_pow_succ_log_self hp.one_lt n⟩
  obtain ⟨g, hg⟩ := hpow (e + 1)
  have hdm := Nat.div_add_mod (p ^ (e + 1)) n
  have hgn := Nat.mod_lt (p ^ (e + 1)) (show 0 < n by omega)
  rw [hg] at hdm hgn
  generalize p ^ (e + 1) / n = c at hdm
  have h1 : p ^ (e + 1) ≤ n * p := (pow_succ p e).trans_le (Nat.mul_le_mul_right p hle)
  have hc : c < p := Nat.lt_of_mul_lt_mul_left (a := n) (by have := pow_pos hp.pos g; omega)
  have h2 : p ∣ n * c + p ^ g := by rw [hdm]; exact dvd_pow_self p (by omega)
  obtain rfl : g = 0 := by
    by_contra h0
    rcases (Nat.Prime.dvd_mul hp).1 ((Nat.dvd_add_left (dvd_pow_self p h0)).1 h2) with h | h
    · have := Nat.mod_eq_zero_of_dvd h
      omega
    · rw [Nat.eq_zero_of_dvd_of_lt h hc] at hdm
      omega
  have h3 : p ∣ c + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero] at h2 ⊢
    simpa [Nat.add_mod, Nat.mul_mod, hn1] using h2
  have := Nat.le_of_dvd (Nat.succ_pos _) h3
  exact ⟨e + 1, by rw [show p - 1 = c by omega, mul_comm, ← hdm, pow_zero]⟩

theorem OMA.core {k : ℕ} (H : OMA.S_oeis_a382438.InSeq k) (hsq : ¬ Squarefree k) :
    k = 12 ∨ k = 24 := by
  have hk1 := H.1
  obtain ⟨p, hp, hpk, hmin⟩ : ∃ p, p.Prime ∧ p ∣ k ∧ ∀ q, q.Prime → q ∣ k → p ≤ q :=
    ⟨_, Nat.minFac_prime (by omega), Nat.minFac_dvd k,
      fun q hq h => Nat.minFac_le_of_dvd hq.two_le h⟩
  obtain ⟨a, w, hpw, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : k ≠ 0) p hp.ne_one
  have ha : a ≠ 0 := fun h => hpw (by simpa [h] using hpk)
  have hw0 : 0 < w := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hk1)
  have hwk : w ∣ p ^ a * w := dvd_mul_left _ _
  have hw1 : 1 < w := by
    by_contra h
    obtain rfl : w = 1 := by omega
    exact H.2.1 ⟨p, a, hp.prime, Nat.pos_of_ne_zero ha, (mul_one _).symm⟩
  have G : ∀ n, n ∣ p ^ a * w → 1 < n → ¬ p ∣ n → p ^ a * w ∣ p ^ a * n ^ 2 →
      ∃ f, (p - 1) * n + 1 = p ^ f := by
    intro n hnk hn hpn hc
    refine OMA.f4 hp hn ?_ (OMA.f3 H hp hpk hnk hn hpn hc)
    by_contra h
    have hne := mt Nat.dvd_of_mod_eq_zero hpn
    obtain ⟨r, hr, hrn⟩ := Nat.exists_prime_and_dvd h
    have := hmin r hr (OMA.red H hpk (hnk.pow one_ne_zero) hr hrn hne)
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hrn
    have := Nat.mod_lt n hp.pos
    omega
  obtain ⟨f, hf⟩ := G w hwk hw1 hpw (mul_dvd_mul_left _ (dvd_pow_self w two_ne_zero))
  have hsqw : Squarefree w := by
    rw [Nat.squarefree_iff_prime_squarefree]
    rintro q hq ⟨t, rfl⟩
    have ht0 : 0 < t := Nat.pos_of_mul_pos_left hw0
    have hw' : q * t ∣ q * q * t := ⟨q, by ring⟩
    obtain ⟨e, he⟩ := G (q * t) (hw'.trans hwk)
      (hq.one_lt.trans_le (Nat.le_mul_of_pos_right _ ht0)) (fun h => hpw (h.trans hw'))
      (mul_dvd_mul_left _ ⟨t, by ring⟩)
    have := hp.two_le
    have := hq.two_le
    have hqx : q ≤ (p - 1) * (q * t) :=
      (Nat.le_mul_of_pos_right q ht0).trans (Nat.le_mul_of_pos_left _ (by omega))
    rw [mul_assoc, mul_left_comm] at hf
    generalize (p - 1) * (q * t) = x at *
    have h : p ^ e ∣ p ^ f := pow_dvd_pow p ((Nat.pow_le_pow_iff_right hp.one_lt).1
      (by rw [← he, ← hf]; exact Nat.succ_le_succ (Nat.le_mul_of_pos_left _ hq.pos)))
    rw [← he, ← hf] at h
    have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right h).1
      (show x + 1 ∣ q * x + 1 + (q - 1) from ⟨q, by rw [add_one_mul, mul_comm q]; omega⟩))
    omega
  have ha2 : 2 ≤ a := by
    by_contra h
    obtain rfl : a = 1 := by omega
    exact hsq (by
      rw [pow_one, Nat.squarefree_mul_iff]
      exact ⟨hp.coprime_iff_not_dvd.2 hpw, hp.squarefree, hsqw⟩)
  have hwp2 : w % p ^ 2 = p + 1 := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hp.pos
    rw [Nat.add_sub_cancel] at hf
    have hs := hp.two_le
    have hf2 : 1 < f := (Nat.pow_lt_pow_iff_right hs).1 (by rw [← hf, pow_one]; nlinarith)
    obtain ⟨P, hP⟩ : (s + 1) ^ 2 ∣ s * w + 1 := hf ▸ pow_dvd_pow _ hf2
    have := congrArg (· % (s + 1) ^ 2)
      (show w + (s + 1) ^ 2 * ((s + 2) * P) = s + 2 + (s + 1) ^ 2 * w by
        rw [mul_left_comm, ← hP]; ring)
    simpa [Nat.mod_eq_of_lt (show s + 2 < (s + 1) ^ 2 by nlinarith)] using this
  have R := fun r (hr : Nat.Prime r) =>
    OMA.red H ((pow_dvd_pow p ha2).mul_right w) (hwk.pow one_ne_zero) hr
  obtain rfl : p = 2 := by
    refine hp.eq_two_or_odd'.resolve_right fun ⟨j, hj⟩ => ?_
    have := hmin 2 Nat.prime_two (R 2 Nat.prime_two (by omega) (by omega))
    have := hp.two_le
    omega
  have h3k : 3 ∣ 2 ^ a * w := R 3 Nat.prime_three (by omega) (by omega)
  obtain ⟨z, rfl⟩ : 3 ∣ w := ((Nat.Prime.dvd_mul Nat.prime_three).1 h3k).resolve_left fun h => by
    have := Nat.prime_three.dvd_of_dvd_pow h
    omega
  have hz3 : ¬ 3 ∣ z := fun h => by simpa using hsqw 3 (mul_dvd_mul_left 3 h)
  have F : ∀ m, 2 ∣ m → m ∣ 2 ^ a → 1 < m * z → ¬ 3 ∣ m * z →
      ∀ i, ∃ g, 3 ^ i % (m * z) = 3 ^ g := fun m h2 hm h1 h3 =>
    OMA.f3 H Nat.prime_three h3k (mul_dvd_mul hm (dvd_mul_left z 3)) h1 h3 (a := 1) (b := a) (by
      rw [mul_pow, pow_one, mul_left_comm]
      exact mul_dvd_mul_left 3 (mul_dvd_mul (pow_dvd_pow_of_dvd h2 a) (dvd_pow_self z ha)))
  obtain rfl : z = 1 := by
    rcases (show z % 3 = 1 ∨ z % 3 = 2 by omega) with h | h
    · have F2 := F 2 dvd_rfl (dvd_pow_self 2 ha) (by omega) (by omega)
      obtain ⟨g, hg⟩ := OMA.f4 Nat.prime_three (show 1 < 4 * z by omega) (by omega)
        (F 4 (by norm_num) (pow_dvd_pow 2 ha2) (by omega) (by omega))
      rcases g with _ | g
      · simp at hg
        omega
      obtain ⟨j, hj⟩ := F2 g
      rw [pow_succ] at hg
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hj
      rcases j with _ | j
      · simp at hj
        omega
      rcases g with _ | g
      · simp at hg
      simp only [pow_succ] at hg hj
      omega
    · obtain ⟨g, hg⟩ := OMA.f4 Nat.prime_three (show 1 < 2 * z by omega) (by omega)
        (F 2 dvd_rfl (dvd_pow_self 2 ha) (by omega) (by omega))
      have h8 : ∀ x, 3 ^ x % 8 = 1 ∨ 3 ^ x % 8 = 3 := fun x => by
        induction x <;> simp [pow_succ, Nat.mul_mod] <;> omega
      have := h8 (g + 1)
      rw [pow_succ] at this
      rcases f with _ | f
      · simp at hf
        omega
      rw [pow_succ] at hf
      omega
  have : a ≤ 3 := by
    by_contra h
    have h11 := OMA.red (u := 27) (p := 11) H
      ((pow_dvd_pow 2 (show 4 ≤ a by omega)).mul_right _) (pow_dvd_pow_of_dvd h3k 3)
      (by norm_num) (by norm_num) (by norm_num)
    have := Nat.Coprime.dvd_of_dvd_mul_left ((show Nat.Coprime 11 2 by norm_num).pow_right a) h11
    norm_num at this
  interval_cases a <;> decide

theorem OMA.cl (k : ℕ) (hk : k ∣ 24) (h6 : 6 ∣ k) (m : ℕ) (hm : 0 < m)
    (h : ∀ p ∈ m.primeFactors, p ∣ k) : ∀ p ∈ (m % k).primeFactors, p ∣ k := by
  intro p hp
  obtain ⟨hp1, hp2, hp3⟩ := Nat.mem_primeFactors.1 hp
  have res : ∀ m : ℕ, (∀ p : ℕ, p.Prime → p ∣ m → p ∣ 24) →
      m % 24 ∈ [0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 18] := by
    intro m
    induction m using induction_on_primes with
    | prime_mul q b hq ih =>
      intro h
      rw [← Nat.mul_mod_mod]
      exact (show ∀ q ∈ Nat.divisors 24, ∀ r ∈ [0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 18],
          q * r % 24 ∈ [0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 18] by decide) q
        (Nat.mem_divisors.2 ⟨h q hq (dvd_mul_right _ _), by norm_num⟩) _
        (ih fun r hr hrb => h r hr (hrb.mul_left _))
    | _ => simp
  rw [← Nat.mod_mod_of_dvd m hk] at hp2 hp3
  refine (hp1.dvd_of_dvd_pow (n := 4) (hp2.trans ?_)).trans h6
  exact (show ∀ r ∈ [0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 18], ∀ k ∈ Nat.divisors 24,
      r % k ≠ 0 → r % k ∣ 6 ^ 4 by decide) _
    (res m fun q hq hqm => (h q (Nat.mem_primeFactors.2 ⟨hq, hqm, hm.ne'⟩)).trans hk) k
    (Nat.mem_divisors.2 ⟨hk, by norm_num⟩) hp3

theorem OMA.solution : type_of% @OMA.S_oeis_a382438.main := by
  refine fun k => ⟨fun h => OMA.core h.1 h.2, ?_⟩
  rintro (rfl | rfl) <;>
    refine ⟨⟨by norm_num, fun h => ?_, OMA.cl _ (by norm_num) (by norm_num)⟩, by decide⟩ <;>
    exact nomatch (isPrimePow_iff_unique_prime_dvd.1 h).unique ⟨Nat.prime_two, by norm_num⟩
      ⟨Nat.prime_three, by norm_num⟩
