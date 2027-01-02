import OMAStatements.S_oeis_a227284_c2
import Mathlib

/-! Step 1: the start p is at least k (else the term of index p is p (1 + d)), and a prime q ≤ k that does not
divide d divides the term of index i = -p/d mod q, which must then be q itself, so p = q = k. -/

namespace A227284C2

theorem prod_dvd (k d : ℕ) (h : ∀ q, q.Prime → q ≤ k → q ∣ d) : primorial k ∣ d := by
  unfold primorial
  apply Finset.prod_primes_dvd
  · intro a ha
    exact (Finset.mem_filter.mp ha).2.prime
  · intro a ha
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha
    exact h a h2 (by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp h1)

theorem start_ge (k d p : ℕ) (hd : 0 < d) (hp : ∀ i < k, (p + i * d).Prime) (hk : 0 < k) :
    k ≤ p := by
  have h0 : p.Prime := by simpa using hp 0 hk
  by_contra! h
  exact Nat.not_prime_of_mul_eq (mul_one_add p d) h0.ne_one (by omega) (hp p h)

theorem dvd_or_eq (k d p : ℕ) (hd : 0 < d) (hp : ∀ i < k, (p + i * d).Prime)
    (q : ℕ) (hq : q.Prime) (hqk : q ≤ k) : q ∣ d ∨ p = q := by
  have hk : 0 < k := lt_of_lt_of_le hq.pos hqk
  have hpk := start_ge k d p hd hp hk
  have := Fact.mk hq
  by_contra! h
  have hdz : (d : ZMod q) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact h.1
  set i := (-(p : ZMod q) / d).val with hi
  have hiq : i < q := ZMod.val_lt _
  have hdvd : q ∣ p + i * d := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hi, ZMod.natCast_zmod_val]
    field_simp
    ring
  have hpr := hp i (by omega)
  have heq : q = p + i * d := (Nat.prime_dvd_prime_iff_eq hq hpr).mp hdvd
  have : i * d = 0 := by omega
  have : i = 0 := by
    rcases Nat.mul_eq_zero.mp this with h' | h'
    · exact h'
    · omega
  rw [this, zero_mul, add_zero] at heq
  exact h.2 heq.symm

theorem part1 (k d p : ℕ) (hd : 0 < d) (hp : ∀ i < k, (p + i * d).Prime) :
    primorial k ∣ d ∨ (p = k ∧ primorial (k - 1) ∣ d) := by
  by_cases hall : ∀ q, q.Prime → q ≤ k → q ∣ d
  · exact Or.inl (prod_dvd k d hall)
  · push Not at hall
    obtain ⟨q, hq, hqk, hqd⟩ := hall
    have hpq : p = q := (dvd_or_eq k d p hd hp q hq hqk).resolve_left hqd
    have hk : 0 < k := lt_of_lt_of_le hq.pos hqk
    have hpk := start_ge k d p hd hp hk
    have hpk' : p = k := by omega
    refine Or.inr ⟨hpk', prod_dvd (k - 1) d fun r hr hrk => ?_⟩
    rcases dvd_or_eq k d p hd hp r hr (by omega) with h | h
    · exact h
    · omega

theorem part2 (k : ℕ) (hk : ¬ k.Prime) (d : ℕ) (hd : d ∈ {d : ℕ | OMA.S_oeis_a227284_c2.IsAPDiff k d}) :
    primorial k ≤ d := by
  obtain ⟨hd0, p, hp⟩ := hd
  rcases part1 k d p hd0 hp with h | ⟨rfl, _⟩
  · exact Nat.le_of_dvd hd0 h
  · by_cases hk0 : p = 0
    · subst hk0
      simp [primorial] at *
      exact hd0
    · exact absurd (by simpa using hp 0 (by omega)) hk

theorem p9 : primorial 9 = 210 := by decide
theorem p10 : primorial 10 = 210 := by decide
theorem p12 : primorial 12 = 2310 := by decide
theorem p13 : primorial 13 = 30030 := by decide

end A227284C2

open A227284C2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a227284_c2.main := by
  refine ⟨fun k d p hd hp => part1 k d p hd hp, fun k _ hk d hd => part2 k hk d hd, ?_, ?_, ?_⟩
  · refine ⟨⟨by norm_num [p9], 199, fun i hi => by rw [p9]; interval_cases i <;> norm_num⟩, ?_⟩
    exact fun d hd => part2 9 (by norm_num) d hd
  · refine ⟨⟨by norm_num [p10], 199, fun i hi => by rw [p10]; interval_cases i <;> norm_num⟩, ?_⟩
    exact fun d hd => part2 10 (by norm_num) d hd
  · refine ⟨⟨by norm_num [p13], 14933623, fun i hi => by rw [p13]; interval_cases i <;> norm_num⟩, ?_⟩
    rintro d ⟨hd0, p, hp⟩
    rw [p13]
    rcases part1 13 d p hd0 hp with h | ⟨rfl, h⟩
    · rw [p13] at h; exact Nat.le_of_dvd hd0 h
    · rw [show (13 - 1) = 12 from rfl, p12] at h
      obtain ⟨m, rfl⟩ := h
      by_contra! hlt
      have hm : m < 13 := by omega
      interval_cases m
      · omega
      · have := hp 1 (by norm_num); norm_num at this
      · have := hp 1 (by norm_num); norm_num at this
      · have := hp 1 (by norm_num); norm_num at this
      · have := hp 1 (by norm_num); norm_num at this
      · have := hp 1 (by norm_num); norm_num at this
      · have := hp 4 (by norm_num); norm_num at this
      · have := hp 6 (by norm_num); norm_num at this
      · have := hp 3 (by norm_num); norm_num at this
      · have := hp 1 (by norm_num); norm_num at this
      · have := hp 1 (by norm_num); norm_num at this
      · have := hp 5 (by norm_num); norm_num at this
      · have := hp 2 (by norm_num); norm_num at this
