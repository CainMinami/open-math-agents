import OMAStatements.S_oeis_a147302_c2
import Mathlib


namespace A147302
open OMA.S_oeis_a147302_c2 UniqueFactorizationMonoid

lemma ne (c : ℕ) (hc : 2 ≤ c) : (radicals c).Nonempty :=
  ⟨_, 1, by omega, by omega, Nat.coprime_one_left c, rfl⟩

lemma Rmem (c : ℕ) (hc : 2 ≤ c) : ∃ m : ℕ, 0 < m ∧ m < c ∧ Nat.Coprime m c ∧
    R c = radical (m * (c - m) * c) := Nat.sInf_mem (ne c hc)

lemma R2 (c : ℕ) (hc : 2 ≤ c) : 2 ≤ R c := by
  obtain ⟨m, h1, h2, _, h⟩ := Rmem c hc
  rw [h, Nat.two_le_radical_iff]
  have : 1 ≤ m * (c - m) := Nat.mul_pos h1 (by omega)
  nlinarith

lemma logR (c : ℕ) (hc : 2 ≤ c) : 0 < Real.log (R c) :=
  Real.log_pos (by exact_mod_cast R2 c hc)

/-- `x/y` bound on quality from integer powers -/
lemma q_le (c : ℕ) (hc : 2 ≤ c) (x y : ℕ) (hy : 0 < y) (h : c ^ y ≤ R c ^ x) :
    quality c ≤ x / y := by
  rw [quality, div_le_div_iff₀ (logR c hc) (by exact_mod_cast hy)]
  have h1 : Real.log ((c : ℝ) ^ y) ≤ Real.log ((R c : ℝ) ^ x) :=
    Real.log_le_log (by positivity) (by exact_mod_cast h)
  rw [Real.log_pow, Real.log_pow] at h1
  linarith

lemma lt_q (c : ℕ) (hc : 2 ≤ c) (x y : ℕ) (hy : 0 < y) (h : R c ^ x < c ^ y) :
    (x : ℝ) / y < quality c := by
  rw [quality, div_lt_div_iff₀ (by exact_mod_cast hy) (logR c hc)]
  have h0 : (0 : ℝ) < R c := by exact_mod_cast (by have := R2 c hc; omega : 0 < R c)
  have h1 : Real.log ((R c : ℝ) ^ x) < Real.log ((c : ℝ) ^ y) :=
    Real.log_lt_log (by positivity) (by exact_mod_cast h)
  rw [Real.log_pow, Real.log_pow] at h1
  linarith

def rd (n : ℕ) : ℕ := ((List.range (n + 1)).filter (fun p => decide (2 ≤ p) && n % p == 0 &&
  (List.range p).all (fun d => decide (d < 2) || p % d != 0))).prod

lemma rd_eq (n : ℕ) (hn : n ≠ 0) : rd n = radical n := by
  have key := List.prod_toFinset (fun p : ℕ => p) ((List.nodup_range (n := n + 1)).filter
    (fun p => decide (2 ≤ p) && n % p == 0 &&
      (List.range p).all (fun d => decide (d < 2) || p % d != 0)))
  rw [List.map_id'] at key
  rw [Nat.radical_eq_prod_primeFactors, rd, ← key]
  · refine Finset.prod_congr ?_ fun _ _ => rfl
    ext p
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, Nat.mem_primeFactors]
    constructor
    · rintro ⟨_, ⟨h2, hd⟩, h3⟩
      refine ⟨Nat.prime_def_lt.2 ⟨h2, fun m hm hmd => ?_⟩, Nat.dvd_of_mod_eq_zero hd, hn⟩
      rcases h3 m hm with h | h
      · rcases Nat.eq_zero_or_pos m with rfl | h0
        · have := Nat.eq_zero_of_zero_dvd hmd
          omega
        · omega
      · exact absurd (Nat.mod_eq_zero_of_dvd hmd) h
    · rintro ⟨hp, hd, _⟩
      refine ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd),
        ⟨hp.two_le, Nat.mod_eq_zero_of_dvd hd⟩, fun m hm => ?_⟩
      by_cases h2 : m < 2
      · exact Or.inl h2
      · refine Or.inr fun h => ?_
        rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega

lemma cop (m c : ℕ) (h1 : m < c) (h : Nat.Coprime m c) : Nat.Coprime m (c - m) :=
  (Nat.coprime_sub_self_right h1.le).2 h

lemma rad3 (m c : ℕ) (h0 : 0 < m) (h1 : m < c) (h : Nat.Coprime m c) :
    radical (m * (c - m) * c) = rd m * rd (c - m) * rd c := by
  have h2 := cop m c h1 h
  have h3 : Nat.Coprime (c - m) c := by
    have : Nat.Coprime (c - m) (c - (c - m)) := by
      rw [Nat.sub_sub_self h1.le]; exact h2.symm
    exact (Nat.coprime_sub_self_right (Nat.sub_le c m)).1 this
  rw [rd_eq _ (by omega), rd_eq _ (by omega), rd_eq _ (by omega),
    radical_mul (Nat.coprime_iff_isRelPrime.1 (Nat.Coprime.mul_left h h3)),
    radical_mul (Nat.coprime_iff_isRelPrime.1 h2)]

lemma Rge (c r : ℕ) (hc : 2 ≤ c)
    (h : ∀ m < c, 0 < m → Nat.gcd m c = 1 → r ≤ rd m * rd (c - m) * rd c) : r ≤ R c := by
  obtain ⟨m, h1, h2, h3, h4⟩ := Rmem c hc
  rw [h4, rad3 m c h1 h2 h3]
  exact h m h2 h1 h3

lemma Rle (c m : ℕ) (h0 : 0 < m) (h1 : m < c) (h : Nat.Coprime m c) :
    R c ≤ rd m * rd (c - m) * rd c :=
  Nat.sInf_le ⟨m, h0, h1, h, (rad3 m c h0 h1 h).symm⟩

lemma R9 : R 9 = 6 :=
  le_antisymm ((Rle 9 1 (by decide) (by decide) (by decide)).trans (by decide +kernel))
    (Rge 9 6 (by decide) (by decide +kernel))
lemma R2' : R 2 = 2 :=
  le_antisymm ((Rle 2 1 (by decide) (by decide) (by decide)).trans (by decide +kernel))
    (Rge 2 2 (by decide) (by decide +kernel))
lemma R81 : R 81 ≤ 30 := (Rle 81 1 (by decide) (by decide) (by decide)).trans (by decide +kernel)

lemma small1 : ∀ c < 9, 2 ≤ c → ∀ m < c, 0 < m → Nat.gcd m c = 1 →
    c ≤ rd m * rd (c - m) * rd c := by decide +kernel

lemma small2 : ∀ c < 81, 2 ≤ c → c = 9 ∨ ∀ m < c, 0 < m → Nat.gcd m c = 1 →
    c ^ 5 ≤ (rd m * rd (c - m) * rd c) ^ 6 := by decide +kernel

lemma q2 : quality 2 = 1 := by
  rw [quality, R2', div_self (Real.log_pos (by norm_num)).ne']

lemma q9 : ((6 : ℕ) : ℝ) / (5 : ℕ) < quality 9 := lt_q 9 (by decide) 6 5 (by decide) (by rw [R9]; norm_num)

lemma qs (c : ℕ) (h : c < 81) (h2 : 2 ≤ c) (h9 : c ≠ 9) : quality c ≤ ((6 : ℕ) : ℝ) / (5 : ℕ) := by
  refine q_le c h2 6 5 (by decide) ?_
  obtain ⟨m, h1, h2', h3, h4⟩ := Rmem c h2
  rw [h4, rad3 m c h1 h2' h3]
  exact (small2 c h h2).resolve_left h9 m h2' h1 h3

lemma q81 : quality 9 < quality 81 := by
  have h1 := logR 81 (by decide)
  have h2 : Real.log (R 81) ≤ Real.log 30 :=
    Real.log_le_log (by exact_mod_cast (by have := R2 81 (by decide); omega : 0 < R 81))
      (by exact_mod_cast R81)
  have h3 : Real.log 30 < 2 * Real.log 6 := by
    have : 2 * Real.log 6 = Real.log 36 := by
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]; exact Real.log_lt_log (by norm_num) (by norm_num)
  have h4 : Real.log ((81 : ℕ) : ℝ) = 2 * Real.log 9 := by
    rw [show ((81 : ℕ) : ℝ) = 9 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h9 : 0 < Real.log 9 := Real.log_pos (by norm_num)
  have h6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  rw [quality, quality, R9, h4, div_lt_div_iff₀ (by push_cast; exact h6) h1]
  push_cast
  nlinarith

lemma first : records ∩ Set.Iic 81 = {2, 9, 81} := by
  ext c
  simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h2, hr⟩, h81⟩
    by_contra hc
    push Not at hc
    obtain ⟨c2, c9, c81⟩ := hc
    rcases lt_or_ge c 9 with h | h
    · have h1 := hr 2 le_rfl (by omega)
      have h3 := q_le c h2 1 1 (by decide) (by
        rw [pow_one, pow_one]; exact Rge c c h2 (small1 c h h2))
      rw [q2] at h1
      norm_num at h3
      linarith
    · have h1 := hr 9 (by decide) (by omega)
      have h3 := qs c (by omega) h2 c9
      have := q9
      linarith
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨le_rfl, fun t h1 h2 => by omega⟩, by decide⟩
    · exact ⟨⟨by decide, fun t h1 h2 => (qs t (by omega) h1 (by omega)).trans_lt q9⟩, by decide⟩
    · refine ⟨⟨by decide, fun t h1 h2 => ?_⟩, le_rfl⟩
      by_cases h9 : t = 9
      · rw [h9]; exact q81
      · exact ((qs t h2 h1 h9).trans_lt q9).trans q81

lemma fin (h : ABC) : records.Finite := by
  have h1 := h (1 / 5) (by norm_num)
  refine (h1.union (Set.finite_Iic 9)).subset ?_
  rintro c ⟨h2, hr⟩
  rcases le_or_gt c 9 with h9 | h9
  · exact Or.inr h9
  · left
    obtain ⟨m, a1, a2, a3, a4⟩ := Rmem c h2
    refine ⟨m, c - m, a1, by omega, by omega, cop m c a2 a3, ?_⟩
    rw [← a4]
    have h3 := q9.trans (hr 9 (by decide) h9)
    rw [quality, lt_div_iff₀ (logR c h2)] at h3
    have h0 : (0 : ℝ) < R c := by exact_mod_cast (by have := R2 c h2; omega : 0 < R c)
    rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos h0 _) (by exact_mod_cast (by omega : 0 < c)),
      Real.log_rpow h0]
    push_cast at h3
    linarith

lemma inf : {c : ℕ | 2 ≤ c ∧ 1 < quality c}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 9 ^ (n + 1)) ?_ ?_
  · intro x y h
    have := Nat.pow_right_injective (le_refl 2 |>.trans (by norm_num : 2 ≤ 9)) h
    omega
  · intro n
    have h9 : 9 ≤ 9 ^ (n + 1) := by
      rw [pow_succ]; have := Nat.pos_of_ne_zero (pow_ne_zero n (by norm_num : (9 : ℕ) ≠ 0)); omega
    obtain ⟨k, hk⟩ : ∃ k, 9 ^ (n + 1) = 8 * k + 1 := by
      have : 9 ^ (n + 1) % 8 = 1 := by rw [Nat.pow_mod]; norm_num
      exact ⟨9 ^ (n + 1) / 8, by omega⟩
    have hk0 : 0 < k := by omega
    have h2 : 2 ≤ 9 ^ (n + 1) := by omega
    refine ⟨h2, ?_⟩
    have hR : R (9 ^ (n + 1)) ≤ 2 * k * 3 := by
      have h1 := Rle (9 ^ (n + 1)) 1 (by decide) (by omega) (Nat.coprime_one_left _)
      refine h1.trans ?_
      have e1 : rd 1 = 1 := by decide +kernel
      have e2 : rd (9 ^ (n + 1) - 1) ≤ 2 * k := by
        rw [rd_eq _ (by omega)]
        refine Nat.le_of_dvd (by omega) ?_
        rw [Nat.radical_dvd_iff (by omega)]
        intro p hp
        have h := Nat.mem_primeFactors.1 hp
        refine Nat.mem_primeFactors.2 ⟨h.1, ?_, by omega⟩
        have h3 : p ∣ (2 * k) ^ 3 := h.2.1.trans ⟨k ^ 2, by rw [hk, Nat.add_sub_cancel]; ring⟩
        exact h.1.dvd_of_dvd_pow h3
      have e3 : rd (9 ^ (n + 1)) ≤ 3 := by
        rw [rd_eq _ (by omega)]
        refine Nat.le_of_dvd (by omega) ?_
        rw [Nat.radical_dvd_iff (by omega)]
        intro p hp
        have h := Nat.mem_primeFactors.1 hp
        refine Nat.mem_primeFactors.2 ⟨h.1, ?_, by omega⟩
        have h3 : p ∣ 3 ^ 2 := h.1.dvd_of_dvd_pow h.2.1
        exact h.1.dvd_of_dvd_pow h3
      rw [e1, one_mul]
      exact Nat.mul_le_mul e2 e3
    have := lt_q (9 ^ (n + 1)) h2 1 1 (by decide) (by rw [pow_one, pow_one]; omega)
    simpa using this
end A147302

theorem OMA.solution : type_of% @OMA.S_oeis_a147302_c2.main :=
  ⟨A147302.first, A147302.inf, A147302.fin⟩
