import OMAStatements.S_oeis_a362552_c2

-- Reduction oeis-a362552-c2.R1 of OEIS A362552
-- Credit: @Nyovelt
-- Proves full permutation (H1) and exact composite-only reduction of prime ordering (H2 -> main).

namespace OMA.R_oeis_a362552_c2_R1

open OMA.S_oeis_a362552_c2

def H1 : Prop :=
  (∀ n : ℕ, 0 < a n) ∧ Function.Injective a ∧ ∀ m : ℕ, 0 < m → ∃ n : ℕ, a n = m

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → ∀ n : ℕ, p ∣ a n → (∀ i < n, ¬ p ∣ a i) →
    ∀ k : ℕ, 4 ≤ k → k < p → ¬ k.Prime → k ∈ terms n

section Helpers

open OMA.S_oeis_a362552_c2

lemma a_zero : a 0 = 1 := rfl
lemma a_one : a 1 = 2 := rfl
lemma terms_zero : terms 0 = [] := rfl
lemma terms_one : terms 1 = [1] := rfl
lemma terms_succ (n : ℕ) : terms (n + 1) = a n :: terms n := rfl
lemma terms_add_two (n : ℕ) : terms (n + 2) = a (n + 1) :: a n :: terms n := rfl

lemma next_add_two (n : ℕ) :
    a (n + 2) = sInf {k | 0 < k ∧ k ∉ terms (n + 2) ∧ k.primeFactors ≠ (a (n + 1)).primeFactors ∧
      (1 < Nat.gcd k (a (n + 1)) ↔ ¬ 1 < Nat.gcd k (a n))} := rfl

lemma mem_terms_iff (n z : ℕ) : z ∈ terms n ↔ ∃ i < n, a i = z := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    rw [terms_succ, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨n, Nat.lt_succ_self n, rfl⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact Or.inr ⟨i, hlt, rfl⟩
      · exact Or.inl rfl

lemma one_lt_gcd_iff_prime_dvd {u v : ℕ} (hu : 0 < u) :
    1 < Nat.gcd u v ↔ ∃ p, p.Prime ∧ p ∣ u ∧ p ∣ v := by
  constructor
  · intro h
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd u v ≠ 1)
    exact ⟨p, hp, dvd_trans hd (Nat.gcd_dvd_left u v), dvd_trans hd (Nat.gcd_dvd_right u v)⟩
  · rintro ⟨p, hp, hdu, hdv⟩
    have hd : p ∣ Nat.gcd u v := Nat.dvd_gcd hdu hdv
    have hgpos : 0 < Nat.gcd u v := Nat.gcd_pos_of_pos_left v hu
    exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hgpos hd)

lemma one_lt_gcd_congr_left {u₁ u₂ v : ℕ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂)
    (hpf : u₁.primeFactors = u₂.primeFactors) :
    1 < Nat.gcd u₁ v ↔ 1 < Nat.gcd u₂ v := by
  rw [one_lt_gcd_iff_prime_dvd hu₁, one_lt_gcd_iff_prime_dvd hu₂]
  constructor
  · rintro ⟨p, hp, hd1, hdv⟩
    have hmem : p ∈ u₂.primeFactors := hpf ▸ Nat.mem_primeFactors.mpr ⟨hp, hd1, hu₁.ne'⟩
    exact ⟨p, hp, (Nat.mem_primeFactors.mp hmem).2.1, hdv⟩
  · rintro ⟨p, hp, hd2, hdv⟩
    have hmem : p ∈ u₁.primeFactors := hpf.symm ▸ Nat.mem_primeFactors.mpr ⟨hp, hd2, hu₂.ne'⟩
    exact ⟨p, hp, (Nat.mem_primeFactors.mp hmem).2.1, hdv⟩

lemma exists_symmDiff_prime {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hne : x.primeFactors ≠ y.primeFactors) :
    ∃ p, p.Prime ∧ ((p ∣ x ∧ ¬ p ∣ y) ∨ (p ∣ y ∧ ¬ p ∣ x)) := by
  have hnot : ¬ (x.primeFactors ⊆ y.primeFactors ∧ y.primeFactors ⊆ x.primeFactors) := by
    intro h
    exact hne (Finset.Subset.antisymm h.1 h.2)
  rcases not_and_or.mp hnot with h1 | h2
  · obtain ⟨p, hpx, hpy⟩ := Finset.not_subset.mp h1
    rw [Nat.mem_primeFactors] at hpx
    refine ⟨p, hpx.1, Or.inl ⟨hpx.2.1, ?_⟩⟩
    intro hdy
    exact hpy (Nat.mem_primeFactors.mpr ⟨hpx.1, hdy, hy.ne'⟩)
  · obtain ⟨p, hpy, hpx⟩ := Finset.not_subset.mp h2
    rw [Nat.mem_primeFactors] at hpy
    refine ⟨p, hpy.1, Or.inr ⟨hpy.2.1, ?_⟩⟩
    intro hdx
    exact hpx (Nat.mem_primeFactors.mpr ⟨hpy.1, hdx, hx.ne'⟩)

lemma one_lt_gcd_prime_left {p z : ℕ} (hp : p.Prime) :
    1 < Nat.gcd p z ↔ p ∣ z := by
  rw [one_lt_gcd_iff_prime_dvd hp.pos]
  constructor
  · rintro ⟨r, hr, hrp, hrz⟩
    have := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
    rwa [← this]
  · intro hd
    exact ⟨p, hp, dvd_rfl, hd⟩

lemma one_lt_gcd_mul_of_not_dvd {q m z : ℕ} (hq : q.Prime) (hm : 0 < m) (hqz : ¬ q ∣ z) :
    1 < Nat.gcd (q * m) z ↔ 1 < Nat.gcd m z := by
  rw [one_lt_gcd_iff_prime_dvd (Nat.mul_pos hq.pos hm), one_lt_gcd_iff_prime_dvd hm]
  constructor
  · rintro ⟨r, hr, hrm, hrz⟩
    rcases hr.dvd_mul.mp hrm with hrq | hrm'
    · have hreq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp hrq
      subst hreq
      exact False.elim (hqz hrz)
    · exact ⟨r, hr, hrm', hrz⟩
  · rintro ⟨r, hr, hrm, hrz⟩
    exact ⟨r, hr, dvd_mul_of_dvd_right hrm q, hrz⟩

lemma one_lt_gcd_pow_mul_of_not_dvd {q e m z : ℕ} (hq : q.Prime) (hm : 0 < m) (hqz : ¬ q ∣ z) :
    1 < Nat.gcd (q ^ e * m) z ↔ 1 < Nat.gcd m z := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hpow_pos : 0 < q ^ e * m := Nat.mul_pos (Nat.pow_pos hq.pos) hm
    have heq : q ^ (e + 1) * m = q * (q ^ e * m) := by
      rw [pow_succ', mul_assoc]
    rw [heq, one_lt_gcd_mul_of_not_dvd hq hpow_pos hqz, ih]

lemma candSet_nonempty (l : List ℕ) {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hne : x.primeFactors ≠ y.primeFactors) :
    ({k | 0 < k ∧ k ∉ l ∧ k.primeFactors ≠ x.primeFactors ∧
      (1 < Nat.gcd k x ↔ ¬ 1 < Nat.gcd k y)} : Set ℕ).Nonempty := by
  obtain ⟨p, hp, hp_xy⟩ := exists_symmDiff_prime hx hy hne
  obtain ⟨q, hq_ge, hq⟩ := Nat.exists_infinite_primes (l.sum + x + y + 2)
  refine ⟨q * p, ?_⟩
  have hqp_pos : 0 < q * p := Nat.mul_pos hq.pos hp.pos
  have hqx : ¬ q ∣ x := by
    intro hd
    have := Nat.le_of_dvd hx hd
    omega
  have hqy : ¬ q ∣ y := by
    intro hd
    have := Nat.le_of_dvd hy hd
    omega
  refine ⟨hqp_pos, ?_, ?_, ?_⟩
  · intro hmem
    have hle : q * p ≤ l.sum := List.le_sum_of_mem hmem
    have hq_le : q ≤ q * p := Nat.le_mul_of_pos_right q hp.pos
    omega
  · intro hpf
    have hq_in : q ∈ (q * p).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_right q p, hqp_pos.ne'⟩
    rw [hpf, Nat.mem_primeFactors] at hq_in
    exact hqx hq_in.2.1
  · rw [one_lt_gcd_mul_of_not_dvd hq hp.pos hqx, one_lt_gcd_mul_of_not_dvd hq hp.pos hqy,
        one_lt_gcd_prime_left hp, one_lt_gcd_prime_left hp]
    rcases hp_xy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun _ => h2, fun _ => h1⟩
    · exact ⟨fun h => False.elim (h2 h), fun h => False.elim (h h1)⟩

lemma stepInv_all (n : ℕ) :
    (∀ i ≤ n, 0 < a i) ∧ (∀ i < n, (a (i + 1)).primeFactors ≠ (a i).primeFactors) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro i hi
      have : i = 0 := by omega
      subst this
      decide
    · intro i hi
      omega
  | succ n ih =>
    rcases n with _ | m
    · refine ⟨?_, ?_⟩
      · intro i hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> decide
      · intro i hi
        have : i = 0 := by omega
        subst this
        rw [a_one, a_zero]
        intro h
        have h2 : 2 ∈ (2 : ℕ).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_rfl, by omega⟩
        rw [h, Nat.mem_primeFactors] at h2
        exact Nat.prime_two.not_dvd_one h2.2.1
    · have h1 : 0 < a (m + 1) := ih.1 (m + 1) (le_refl _)
      have h0 : 0 < a m := ih.1 m (Nat.le_succ m)
      have hne : (a (m + 1)).primeFactors ≠ (a m).primeFactors := ih.2 m (Nat.lt_succ_self m)
      have hmem : a (m + 2) ∈ {k | 0 < k ∧ k ∉ terms (m + 2) ∧
          k.primeFactors ≠ (a (m + 1)).primeFactors ∧
          (1 < Nat.gcd k (a (m + 1)) ↔ ¬ 1 < Nat.gcd k (a m))} := by
        rw [next_add_two]
        exact Nat.sInf_mem (candSet_nonempty (terms (m + 2)) h1 h0 hne)
      refine ⟨?_, ?_⟩
      · intro i hi
        rcases Nat.le_iff_lt_or_eq.mp hi with hlt | rfl
        · exact ih.1 i (Nat.lt_succ_iff.mp hlt)
        · exact hmem.1
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact ih.2 i hlt
        · exact hmem.2.2.1

theorem a_pos (n : ℕ) : 0 < a n := (stepInv_all n).1 n (le_refl n)

lemma a_primeFactors_ne (n : ℕ) : (a (n + 1)).primeFactors ≠ (a n).primeFactors :=
  (stepInv_all (n + 1)).2 n (Nat.lt_succ_self n)

lemma a_add_two_mem (n : ℕ) :
    0 < a (n + 2) ∧ a (n + 2) ∉ terms (n + 2) ∧
    (a (n + 2)).primeFactors ≠ (a (n + 1)).primeFactors ∧
    (1 < Nat.gcd (a (n + 2)) (a (n + 1)) ↔ ¬ 1 < Nat.gcd (a (n + 2)) (a n)) := by
  have h : a (n + 2) ∈ {k | 0 < k ∧ k ∉ terms (n + 2) ∧
      k.primeFactors ≠ (a (n + 1)).primeFactors ∧
      (1 < Nat.gcd k (a (n + 1)) ↔ ¬ 1 < Nat.gcd k (a n))} := by
    rw [next_add_two]
    exact Nat.sInf_mem (candSet_nonempty (terms (n + 2)) (a_pos (n + 1)) (a_pos n) (a_primeFactors_ne n))
  exact h

lemma a_add_two_le {n k : ℕ}
    (hk : 0 < k ∧ k ∉ terms (n + 2) ∧ k.primeFactors ≠ (a (n + 1)).primeFactors ∧
      (1 < Nat.gcd k (a (n + 1)) ↔ ¬ 1 < Nat.gcd k (a n))) :
    a (n + 2) ≤ k := by
  rw [next_add_two]
  exact Nat.sInf_le hk

lemma a_not_mem_terms (n : ℕ) : a n ∉ terms n := by
  rcases n with _ | _ | m
  · decide
  · decide
  · exact (a_add_two_mem m).2.1

theorem a_injective : Function.Injective a := by
  have hlt_ne : ∀ {i j : ℕ}, i < j → a i ≠ a j := by
    intro i j hij heq
    have hmem : a j ∈ terms j := (mem_terms_iff j (a j)).mpr ⟨i, hij, heq⟩
    exact a_not_mem_terms j hmem
  intro i j hij
  rcases lt_trichotomy i j with h | rfl | h
  · exact False.elim (hlt_ne h hij)
  · rfl
  · exact False.elim (hlt_ne h hij.symm)

lemma eventually_gt_of_injective (B : ℕ) : ∃ N, ∀ n ≥ N, B < a n := by
  induction B with
  | zero =>
    refine ⟨0, fun n _ => a_pos n⟩
  | succ B ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases hex : ∃ n ≥ N, a n = B + 1
    · obtain ⟨n₀, _, hn₀⟩ := hex
      refine ⟨max N (n₀ + 1), fun n hn => ?_⟩
      have hgt : B < a n := hN n (le_trans (le_max_left _ _) hn)
      have hne : a n ≠ B + 1 := by
        intro heq
        have : n = n₀ := a_injective (heq.trans hn₀.symm)
        have : n₀ + 1 ≤ n := le_trans (le_max_right _ _) hn
        omega
      omega
    · refine ⟨N, fun n hn => ?_⟩
      have hgt : B < a n := hN n hn
      have hne : a n ≠ B + 1 := fun heq => hex ⟨n, hn, heq⟩
      omega

-- Within any fixed radical class (same primeFactors), terms appear in strictly increasing order.
theorem radical_monotone {i j : ℕ} (hpf : (a i).primeFactors = (a j).primeFactors)
    (hlt : a i < a j) : i < j := by
  by_contra hnot
  have hji : j < i := by
    rcases lt_trichotomy i j with h | rfl | h
    · exact False.elim (hnot h)
    · exact False.elim ((lt_irrefl _) hlt)
    · exact h
  rcases j with _ | _ | k
  · rw [a_zero] at hlt
    have := a_pos i
    omega
  · rw [a_one] at hlt hpf
    have hai1 : a i = 1 := by
      have := a_pos i
      omega
    rw [hai1] at hpf
    have h2 : 2 ∈ (2 : ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_rfl, by omega⟩
    rw [← hpf, Nat.mem_primeFactors] at h2
    exact Nat.prime_two.not_dvd_one h2.2.1
  · have hcand_j := a_add_two_mem k
    have hle : a (k + 2) ≤ a i := by
      apply a_add_two_le
      refine ⟨a_pos i, ?_, ?_, ?_⟩
      · rw [mem_terms_iff]
        rintro ⟨t, ht, hat⟩
        have hti : t = i := a_injective hat
        omega
      · rw [hpf]
        exact hcand_j.2.2.1
      · rw [one_lt_gcd_congr_left (a_pos i) (a_pos (k + 2)) hpf,
            one_lt_gcd_congr_left (a_pos i) (a_pos (k + 2)) hpf]
        exact hcand_j.2.2.2
    exact False.elim ((lt_irrefl _) (lt_of_lt_of_le hlt hle))

-- Prime divisor entry order: if p < q are primes and q ∣ a n, then ∃ i < n, p ∣ a i.
theorem prime_dvd_order {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    ∀ n, q ∣ a n → ∃ i < n, p ∣ a i := by
  intro n0 hqn0
  have hex : ∃ n, q ∣ a n := ⟨n0, hqn0⟩
  let n := Nat.find hex
  have hqn : q ∣ a n := Nat.find_spec hex
  have hn_le : n ≤ n0 := Nat.find_min' hex hqn0
  have hq_prev : ∀ i < n, ¬ q ∣ a i := fun i hi => Nat.find_min hex hi
  by_contra hno
  have hp_prev : ∀ i < n, ¬ p ∣ a i := fun i hi hpi =>
    hno ⟨i, lt_of_lt_of_le hi hn_le, hpi⟩
  have hn_ge2 : 2 ≤ n := by
    by_cases hn0 : n = 0
    · have h0 : q ∣ a 0 := hn0 ▸ hqn
      rw [a_zero] at h0
      exact False.elim (hq.not_dvd_one h0)
    · by_cases hn1 : n = 1
      · have h1 : q ∣ a 1 := hn1 ▸ hqn
        rw [a_one] at h1
        have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h1
        have := hp.two_le
        omega
      · omega
  obtain ⟨k, hnk⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hqn' : q ∣ a (k + 2) := hnk ▸ hqn
  let e := (a (k + 2)).factorization q
  let m := a (k + 2) / q ^ e
  have han_pos : 0 < a (k + 2) := a_pos (k + 2)
  have hdecomp : q ^ e * m = a (k + 2) := Nat.ordProj_mul_ordCompl_eq_self (a (k + 2)) q
  have hqm : ¬ q ∣ m := Nat.not_dvd_ordCompl hq han_pos.ne'
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hpos
    · rw [hm0, mul_zero] at hdecomp
      omega
    · exact hpos
  have he_pos : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with he0 | hpos
    · have : q ^ e = 1 := by rw [he0, pow_zero]
      rw [this, one_mul] at hdecomp
      rw [hdecomp] at hqm
      exact False.elim (hqm hqn')
    · exact hpos
  have hpm_lt : p * m < a (k + 2) := by
    rw [← hdecomp]
    have hq_le_pow : q ^ 1 ≤ q ^ e := Nat.pow_le_pow_right hq.pos he_pos
    rw [pow_one] at hq_le_pow
    have hplt : p < q ^ e := lt_of_lt_of_le hpq hq_le_pow
    exact (Nat.mul_lt_mul_right hm_pos).mpr hplt
  have hpm_pos : 0 < p * m := Nat.mul_pos hp.pos hm_pos
  have hpx : ¬ p ∣ a (k + 1) := hp_prev (k + 1) (by omega)
  have hpy : ¬ p ∣ a k := hp_prev k (by omega)
  have hqx : ¬ q ∣ a (k + 1) := hq_prev (k + 1) (by omega)
  have hqy : ¬ q ∣ a k := hq_prev k (by omega)
  have hcand_an := a_add_two_mem k
  have hle : a (k + 2) ≤ p * m := by
    apply a_add_two_le
    refine ⟨hpm_pos, ?_, ?_, ?_⟩
    · rw [mem_terms_iff]
      rintro ⟨i, hi, hai⟩
      exact hp_prev i (by omega) (hai ▸ dvd_mul_right p m)
    · intro hpf
      have hp_in : p ∈ (p * m).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right p m, hpm_pos.ne'⟩
      rw [hpf, Nat.mem_primeFactors] at hp_in
      exact hpx hp_in.2.1
    · rw [one_lt_gcd_mul_of_not_dvd hp hm_pos hpx,
          one_lt_gcd_mul_of_not_dvd hp hm_pos hpy]
      have hg1 := one_lt_gcd_pow_mul_of_not_dvd (e := e) hq hm_pos hqx
      have hg2 := one_lt_gcd_pow_mul_of_not_dvd (e := e) hq hm_pos hqy
      rw [hdecomp] at hg1 hg2
      rw [← hg1, ← hg2]
      exact hcand_an.2.2.2
  omega

-- Every prime divides at least one term of `a`.
theorem exists_dvd_of_prime {p : ℕ} (hp : p.Prime) : ∃ n, p ∣ a n := by
  by_contra hno
  have hno' : ∀ n, ¬ p ∣ a n := fun n hd => hno ⟨n, hd⟩
  have hall_lt : ∀ n r, r.Prime → r ∣ a n → r < p := by
    intro n r hr hrd
    rcases lt_trichotomy r p with hlt | rfl | hgt
    · exact hlt
    · exact False.elim (hno' n hrd)
    · obtain ⟨i, _, hpi⟩ := prime_dvd_order hp hr hgt n hrd
      exact False.elim (hno' i hpi)
  have hbdd : ∀ k, a (k + 2) < p * p := by
    intro k
    obtain ⟨r, hr, hr_xy⟩ :=
      exists_symmDiff_prime (a_pos (k + 1)) (a_pos k) (a_primeFactors_ne k)
    have hr_lt : r < p := by
      rcases hr_xy with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hall_lt (k + 1) r hr h1
      · exact hall_lt k r hr h1
    have hpr_pos : 0 < p * r := Nat.mul_pos hp.pos hr.pos
    have hle : a (k + 2) ≤ p * r := by
      apply a_add_two_le
      refine ⟨hpr_pos, ?_, ?_, ?_⟩
      · rw [mem_terms_iff]
        rintro ⟨i, _, hai⟩
        exact hno' i (hai ▸ dvd_mul_right p r)
      · intro hpf
        have hp_in : p ∈ (p * r).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right p r, hpr_pos.ne'⟩
        rw [hpf, Nat.mem_primeFactors] at hp_in
        exact hno' (k + 1) hp_in.2.1
      · rw [one_lt_gcd_mul_of_not_dvd hp hr.pos (hno' (k + 1)),
            one_lt_gcd_mul_of_not_dvd hp hr.pos (hno' k),
            one_lt_gcd_prime_left hr, one_lt_gcd_prime_left hr]
        rcases hr_xy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨fun _ => h2, fun _ => h1⟩
        · exact ⟨fun h => False.elim (h2 h), fun h => False.elim (h h1)⟩
    have hpr_lt : p * r < p * p := (Nat.mul_lt_mul_left hp.pos).mpr hr_lt
    exact lt_of_le_of_lt hle hpr_lt
  obtain ⟨N, hN⟩ := eventually_gt_of_injective (p * p)
  have h1 := hbdd N
  have h2 := hN (N + 2) (by omega)
  omega

lemma exists_pow_gt {p : ℕ} (hp : 1 < p) (B : ℕ) : ∃ t ≥ 1, B < p ^ t := by
  refine ⟨B + 1, by omega, ?_⟩
  have : B + 1 < p ^ (B + 1) := Nat.lt_pow_self hp
  omega

-- Every prime divides infinitely many terms of `a`.
theorem infinitely_many_dvd_of_prime {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∃ n ≥ N, p ∣ a n := by
  by_contra hno
  have hno' : ∀ n ≥ N, ¬ p ∣ a n := fun n hn hd => hno ⟨n, hn, hd⟩
  obtain ⟨t, ht1, hpt_gt⟩ := exists_pow_gt hp.one_lt (terms N).sum
  obtain ⟨q, hq_ge, hq⟩ :=
    Nat.exists_infinite_primes (p ^ t + (terms (N + 2)).sum + 1)
  have hex_q : ∃ n, q ∣ a n := exists_dvd_of_prime hq
  let n := Nat.find hex_q
  have hqn : q ∣ a n := Nat.find_spec hex_q
  have hq_prev : ∀ i < n, ¬ q ∣ a i := fun i hi => Nat.find_min hex_q hi
  have hn_ge : N + 2 ≤ n := by
    by_contra hlt
    have hlt' : n < N + 2 := by omega
    have hmem : a n ∈ terms (N + 2) := (mem_terms_iff (N + 2) (a n)).mpr ⟨n, hlt', rfl⟩
    have hle_sum : a n ≤ (terms (N + 2)).sum := List.le_sum_of_mem hmem
    have hq_le_an : q ≤ a n := Nat.le_of_dvd (a_pos n) hqn
    omega
  obtain ⟨k, hnk⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hkN : N ≤ k := by omega
  have hqn' : q ∣ a (k + 2) := hnk ▸ hqn
  let e := (a (k + 2)).factorization q
  let m := a (k + 2) / q ^ e
  have han_pos : 0 < a (k + 2) := a_pos (k + 2)
  have hdecomp : q ^ e * m = a (k + 2) := Nat.ordProj_mul_ordCompl_eq_self (a (k + 2)) q
  have hqm : ¬ q ∣ m := Nat.not_dvd_ordCompl hq han_pos.ne'
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hpos
    · rw [hm0, mul_zero] at hdecomp
      omega
    · exact hpos
  have he_pos : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with he0 | hpos
    · have : q ^ e = 1 := by rw [he0, pow_zero]
      rw [this, one_mul] at hdecomp
      rw [hdecomp] at hqm
      exact False.elim (hqm hqn')
    · exact hpos
  have hptm_lt : p ^ t * m < a (k + 2) := by
    rw [← hdecomp]
    have hq_le_pow : q ^ 1 ≤ q ^ e := Nat.pow_le_pow_right hq.pos he_pos
    rw [pow_one] at hq_le_pow
    have hpt_lt_q : p ^ t < q := by omega
    exact (Nat.mul_lt_mul_right hm_pos).mpr (lt_of_lt_of_le hpt_lt_q hq_le_pow)
  have hpt_pos : 0 < p ^ t := Nat.pow_pos hp.pos
  have hptm_pos : 0 < p ^ t * m := Nat.mul_pos hpt_pos hm_pos
  have hpx : ¬ p ∣ a (k + 1) := hno' (k + 1) (by omega)
  have hpy : ¬ p ∣ a k := hno' k hkN
  have hqx : ¬ q ∣ a (k + 1) := hq_prev (k + 1) (by omega)
  have hqy : ¬ q ∣ a k := hq_prev k (by omega)
  have hp_dvd_ptm : p ∣ p ^ t * m :=
    dvd_mul_of_dvd_left (dvd_pow_self p (by omega : t ≠ 0)) m
  have hcand_an := a_add_two_mem k
  have hle : a (k + 2) ≤ p ^ t * m := by
    apply a_add_two_le
    refine ⟨hptm_pos, ?_, ?_, ?_⟩
    · rw [mem_terms_iff]
      rintro ⟨i, hi, hai⟩
      by_cases hiN : i < N
      · have hmemN : a i ∈ terms N := (mem_terms_iff N (a i)).mpr ⟨i, hiN, rfl⟩
        have hle_sum : a i ≤ (terms N).sum := List.le_sum_of_mem hmemN
        have hpt_le : p ^ t ≤ p ^ t * m := Nat.le_mul_of_pos_right (p ^ t) hm_pos
        omega
      · exact hno' i (by omega) (hai ▸ hp_dvd_ptm)
    · intro hpf
      have hp_in : p ∈ (p ^ t * m).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_ptm, hptm_pos.ne'⟩
      rw [hpf, Nat.mem_primeFactors] at hp_in
      exact hpx hp_in.2.1
    · rw [one_lt_gcd_pow_mul_of_not_dvd hp hm_pos hpx,
          one_lt_gcd_pow_mul_of_not_dvd hp hm_pos hpy]
      have hg1 := one_lt_gcd_pow_mul_of_not_dvd (e := e) hq hm_pos hqx
      have hg2 := one_lt_gcd_pow_mul_of_not_dvd (e := e) hq hm_pos hqy
      rw [hdecomp] at hg1 hg2
      rw [← hg1, ← hg2]
      exact hcand_an.2.2.2
  omega

-- No prime divides three consecutive terms.
lemma not_dvd_three_consecutive {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ¬ (p ∣ a k ∧ p ∣ a (k + 1) ∧ p ∣ a (k + 2)) := by
  rintro ⟨h0, h1, h2⟩
  have hcand := (a_add_two_mem k).2.2.2
  have hg1 : 1 < Nat.gcd (a (k + 2)) (a (k + 1)) :=
    (one_lt_gcd_iff_prime_dvd (a_pos (k + 2))).mpr ⟨p, hp, h2, h1⟩
  have hg0 : 1 < Nat.gcd (a (k + 2)) (a k) :=
    (one_lt_gcd_iff_prime_dvd (a_pos (k + 2))).mpr ⟨p, hp, h2, h0⟩
  exact (hcand.mp hg1) hg0

-- Every prime power p^t (t ≥ 1) appears in `a`.
theorem exists_eq_prime_pow {p : ℕ} (hp : p.Prime) {t : ℕ} (ht : 1 ≤ t) :
    ∃ n, a n = p ^ t := by
  by_contra hno
  have hno' : ∀ n, a n ≠ p ^ t := fun n heq => hno ⟨n, heq⟩
  obtain ⟨N, hN⟩ := eventually_gt_of_injective (p ^ t)
  obtain ⟨k, hkN, hpk⟩ := infinitely_many_dvd_of_prime hp N
  have hex_trans : ∃ s ≥ N, p ∣ a s ∧ ¬ p ∣ a (s + 1) := by
    by_cases h1 : p ∣ a (k + 1)
    · have h2 : ¬ p ∣ a (k + 2) := fun hd =>
        not_dvd_three_consecutive hp k ⟨hpk, h1, hd⟩
      exact ⟨k + 1, by omega, h1, h2⟩
    · exact ⟨k, hkN, hpk, h1⟩
  obtain ⟨s, hsN, hps, hnps1⟩ := hex_trans
  have hpt_pos : 0 < p ^ t := Nat.pow_pos hp.pos
  have hp_dvd_pt : p ∣ p ^ t := dvd_pow_self p (by omega : t ≠ 0)
  have hle : a (s + 2) ≤ p ^ t := by
    apply a_add_two_le
    refine ⟨hpt_pos, ?_, ?_, ?_⟩
    · rw [mem_terms_iff]
      rintro ⟨i, _, hai⟩
      exact hno' i hai
    · intro hpf
      have hp_in : p ∈ (p ^ t).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_pt, hpt_pos.ne'⟩
      rw [hpf, Nat.mem_primeFactors] at hp_in
      exact hnps1 hp_in.2.1
    · have hnot_gx : ¬ 1 < Nat.gcd (p ^ t) (a (s + 1)) := by
        rw [one_lt_gcd_iff_prime_dvd hpt_pos]
        rintro ⟨r, hr, hrpt, hrs⟩
        have hrp : r ∣ p := hr.dvd_of_dvd_pow hrpt
        have hreq : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
        exact hnps1 (hreq ▸ hrs)
      have hgy : 1 < Nat.gcd (p ^ t) (a s) :=
        (one_lt_gcd_iff_prime_dvd hpt_pos).mpr ⟨p, hp, hp_dvd_pt, hps⟩
      exact ⟨fun h => False.elim (hnot_gx h), fun h => False.elim (h hgy)⟩
  have hgt : p ^ t < a (s + 2) := hN (s + 2) (by omega)
  omega

-- Full surjectivity: every positive integer m appears in `a`.
theorem a_surjective (m : ℕ) (hm : 0 < m) : ∃ n, a n = m := by
  rcases (by omega : m = 1 ∨ 2 ≤ m) with rfl | hm2
  · exact ⟨0, rfl⟩
  · by_contra hno
    have hno' : ∀ n, a n ≠ m := fun n heq => hno ⟨n, heq⟩
    obtain ⟨N, hN⟩ := eventually_gt_of_injective m
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    obtain ⟨k₁, hk₁N, hpk₁⟩ := infinitely_many_dvd_of_prime hp N
    have hstep : ∀ s ≥ N, 1 < Nat.gcd m (a s) → 1 < Nat.gcd m (a (s + 1)) := by
      intro s hsN hgs
      by_contra hngs1
      have hle : a (s + 2) ≤ m := by
        apply a_add_two_le
        refine ⟨hm, ?_, ?_, ?_⟩
        · rw [mem_terms_iff]
          rintro ⟨i, _, hai⟩
          exact hno' i hai
        · intro hpf
          have hp_in : p ∈ m.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hp, hpm, hm.ne'⟩
          have hp_in' : p ∈ (a (s + 1)).primeFactors := hpf ▸ hp_in
          rw [Nat.mem_primeFactors] at hp_in'
          have hgm : 1 < Nat.gcd m (a (s + 1)) :=
            (one_lt_gcd_iff_prime_dvd hm).mpr ⟨p, hp, hpm, hp_in'.2.1⟩
          exact hngs1 hgm
        · exact ⟨fun h => False.elim (hngs1 h), fun h => False.elim (h hgs)⟩
      have hgt : m < a (s + 2) := hN (s + 2) (by omega)
      omega
    have hall_gcd : ∀ d, 1 < Nat.gcd m (a (k₁ + d)) := by
      intro d
      induction d with
      | zero =>
        simpa using (one_lt_gcd_iff_prime_dvd hm).mpr ⟨p, hp, hpm, hpk₁⟩
      | succ d ih =>
        have := hstep (k₁ + d) (by omega) ih
        simpa [Nat.add_assoc] using this
    obtain ⟨q, hq_gt, hq⟩ := Nat.exists_infinite_primes (m + 1)
    obtain ⟨t, ht1, hqt_gt⟩ := exists_pow_gt hq.one_lt (terms k₁).sum
    obtain ⟨k₂, hk₂⟩ := exists_eq_prime_pow hq ht1
    have hk₂_ge : k₁ ≤ k₂ := by
      by_contra hlt
      have hlt' : k₂ < k₁ := by omega
      have hmem : a k₂ ∈ terms k₁ := (mem_terms_iff k₁ (a k₂)).mpr ⟨k₂, hlt', rfl⟩
      have hle : a k₂ ≤ (terms k₁).sum := List.le_sum_of_mem hmem
      omega
    have hg_k2 : 1 < Nat.gcd m (a k₂) := by
      have := hall_gcd (k₂ - k₁)
      rwa [Nat.add_sub_of_le hk₂_ge] at this
    rw [hk₂, one_lt_gcd_iff_prime_dvd hm] at hg_k2
    obtain ⟨r, hr, hrm, hrqt⟩ := hg_k2
    have hrq : r ∣ q := hr.dvd_of_dvd_pow hrqt
    have hreq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp hrq
    have hqm : q ∣ m := hreq ▸ hrm
    have := Nat.le_of_dvd hm hqm
    omega

-- Part 1 of `main`: `a` is a permutation of the positive integers!
theorem a_is_permutation :
    (∀ n : ℕ, 0 < a n) ∧ Function.Injective a ∧ ∀ m : ℕ, 0 < m → ∃ n : ℕ, a n = m :=
  ⟨a_pos, a_injective, a_surjective⟩

-- Unique minimal index `n` where prime `p` first divides `a n` (without needing an extra `def`).
theorem exists_unique_first_dvd {p : ℕ} (hp : p.Prime) :
    ∃ n, p ∣ a n ∧ ∀ i < n, ¬ p ∣ a i :=
  ⟨Nat.find (exists_dvd_of_prime hp),
   Nat.find_spec (exists_dvd_of_prime hp),
   fun _ hi => Nat.find_min (exists_dvd_of_prime hp) hi⟩

lemma first_dvd_unique {p n₁ n₂ : ℕ} (h1 : p ∣ a n₁) (h1min : ∀ i < n₁, ¬ p ∣ a i)
    (h2 : p ∣ a n₂) (h2min : ∀ i < n₂, ¬ p ∣ a i) : n₁ = n₂ := by
  rcases lt_trichotomy n₁ n₂ with h | rfl | h
  · exact False.elim (h2min n₁ h h1)
  · rfl
  · exact False.elim (h1min n₂ h h2)

lemma two_le_of_first_dvd {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hpd : p ∣ a n) : 2 ≤ n := by
  rcases n with _ | _ | k
  · rw [a_zero] at hpd
    exact False.elim (hp.not_dvd_one hpd)
  · rw [a_one] at hpd
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hpd
    omega
  · omega

-- Exact structure at the first term divisible by odd prime `p`: `a n = p * r` for some prime `r < p`,
-- and at the very next step `a (n + 1) ≤ p`.
theorem first_dvd_mul_prime_and_succ_le {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hpd : p ∣ a n) (hmin : ∀ i < n, ¬ p ∣ a i) :
    (∃ r, r.Prime ∧ r < p ∧ a n = p * r) ∧ a (n + 1) ≤ p := by
  have hn2 : 2 ≤ n := two_le_of_first_dvd hp hp2 hpd
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hpx : ¬ p ∣ a (k + 1) := hmin (k + 1) (by omega)
  have hpy : ¬ p ∣ a k := hmin k (by omega)
  let e := (a (k + 2)).factorization p
  let m := a (k + 2) / p ^ e
  have han_pos : 0 < a (k + 2) := a_pos (k + 2)
  have hdecomp : p ^ e * m = a (k + 2) := Nat.ordProj_mul_ordCompl_eq_self (a (k + 2)) p
  have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp han_pos.ne'
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hpos
    · rw [hm0, mul_zero] at hdecomp
      omega
    · exact hpos
  have he_pos : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with he0 | hpos
    · have : p ^ e = 1 := by rw [he0, pow_zero]
      rw [this, one_mul] at hdecomp
      rw [hdecomp] at hpm
      exact False.elim (hpm hpd)
    · exact hpos
  have hcand_an := a_add_two_mem k
  have hg1 := one_lt_gcd_pow_mul_of_not_dvd (e := e) hp hm_pos hpx
  have hg2 := one_lt_gcd_pow_mul_of_not_dvd (e := e) hp hm_pos hpy
  rw [hdecomp] at hg1 hg2
  have hm_xor : 1 < Nat.gcd m (a (k + 1)) ↔ ¬ 1 < Nat.gcd m (a k) := by
    rw [← hg1, ← hg2]
    exact hcand_an.2.2.2
  have hex_r : ∃ r, r.Prime ∧ r ∣ m ∧
      ((r ∣ a (k + 1) ∧ ¬ r ∣ a k) ∨ (r ∣ a k ∧ ¬ r ∣ a (k + 1))) := by
    by_cases hmx : 1 < Nat.gcd m (a (k + 1))
    · have hmy : ¬ 1 < Nat.gcd m (a k) := hm_xor.mp hmx
      rw [one_lt_gcd_iff_prime_dvd hm_pos] at hmx hmy
      obtain ⟨r, hr, hrm, hrx⟩ := hmx
      refine ⟨r, hr, hrm, Or.inl ⟨hrx, ?_⟩⟩
      intro hry
      exact hmy ⟨r, hr, hrm, hry⟩
    · have hmy : 1 < Nat.gcd m (a k) := by
        by_contra hny
        exact hmx (hm_xor.mpr hny)
      rw [one_lt_gcd_iff_prime_dvd hm_pos] at hmx hmy
      obtain ⟨r, hr, hrm, hry⟩ := hmy
      refine ⟨r, hr, hrm, Or.inr ⟨hry, ?_⟩⟩
      intro hrx
      exact hmx ⟨r, hr, hrm, hrx⟩
  obtain ⟨r, hr, hrm, hr_xy⟩ := hex_r
  have hr_lt_p : r < p := by
    rcases lt_trichotomy r p with hlt | rfl | hgt
    · exact hlt
    · exact False.elim (hpm hrm)
    · rcases hr_xy with ⟨hrx, _⟩ | ⟨hry, _⟩
      · obtain ⟨i, hi, hpi⟩ := prime_dvd_order hp hr hgt (k + 1) hrx
        exact False.elim (hmin i (by omega) hpi)
      · obtain ⟨i, hi, hpi⟩ := prime_dvd_order hp hr hgt k hry
        exact False.elim (hmin i (by omega) hpi)
  have hpr_pos : 0 < p * r := Nat.mul_pos hp.pos hr.pos
  have hle1 : a (k + 2) ≤ p * r := by
    apply a_add_two_le
    refine ⟨hpr_pos, ?_, ?_, ?_⟩
    · rw [mem_terms_iff]
      rintro ⟨i, hi, hai⟩
      exact hmin i hi (hai ▸ dvd_mul_right p r)
    · intro hpf
      have hp_in : p ∈ (p * r).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right p r, hpr_pos.ne'⟩
      rw [hpf, Nat.mem_primeFactors] at hp_in
      exact hpx hp_in.2.1
    · rw [one_lt_gcd_mul_of_not_dvd hp hr.pos hpx,
          one_lt_gcd_mul_of_not_dvd hp hr.pos hpy,
          one_lt_gcd_prime_left hr, one_lt_gcd_prime_left hr]
      rcases hr_xy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨fun _ => h2, fun _ => h1⟩
      · exact ⟨fun h => False.elim (h2 h), fun h => False.elim (h h1)⟩
  have hle2 : p * r ≤ a (k + 2) := by
    rw [← hdecomp]
    have hp_le : p ^ 1 ≤ p ^ e := Nat.pow_le_pow_right hp.pos he_pos
    rw [pow_one] at hp_le
    have hr_le : r ≤ m := Nat.le_of_dvd hm_pos hrm
    exact Nat.mul_le_mul hp_le hr_le
  have han_eq : a (k + 2) = p * r := by omega
  refine ⟨⟨r, hr, hr_lt_p, han_eq⟩, ?_⟩
  apply a_add_two_le (n := k + 1)
  refine ⟨hp.pos, ?_, ?_, ?_⟩
  · rw [mem_terms_iff]
    rintro ⟨i, hi, hai⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact hmin i hlt (hai ▸ dvd_rfl)
    · rw [han_eq] at hai
      have : 2 ≤ r := hr.two_le
      have : p * 2 ≤ p * r := Nat.mul_le_mul_left p this
      have := hp.pos
      omega
  · intro hpf
    have hr_in : r ∈ (a (k + 2)).primeFactors := by
      rw [han_eq]
      exact Nat.mem_primeFactors.mpr ⟨hr, dvd_mul_left r p, hpr_pos.ne'⟩
    rw [← hpf, hp.primeFactors, Finset.mem_singleton] at hr_in
    omega
  · rw [one_lt_gcd_prime_left hp, one_lt_gcd_prime_left hp]
    exact ⟨fun _ => hpx, fun _ => hpd⟩

-- Golden Facts before a prime `p` appears at `a pos = p`:
-- (1) No term before `pos` has `primeFactors = {p}` (follows immediately from `radical_monotone`);
-- (2) `p` never divides two consecutive terms before `pos`;
-- (3) Every occurrence of `p ∣ a s` for `s < pos` is isolated (`¬ p ∣ a (s-1)` and `¬ p ∣ a (s-2)`).
theorem primeFactors_ne_singleton_before_prime {p pos t : ℕ} (hp : p.Prime)
    (hpos : a pos = p) (ht : t < pos) : (a t).primeFactors ≠ {p} := by
  intro hpf
  have hpd : p ∣ a t := by
    have hp_in : p ∈ (a t).primeFactors := by simp [hpf]
    exact (Nat.mem_primeFactors.mp hp_in).2.1
  have hple : p ≤ a t := Nat.le_of_dvd (a_pos t) hpd
  rcases eq_or_lt_of_le hple with heq | hlt
  · have : pos = t := a_injective (hpos.trans heq)
    omega
  · have hpf' : (a pos).primeFactors = (a t).primeFactors := by
      rw [hpos, hp.primeFactors, hpf]
    have hlt' : a pos < a t := hpos ▸ hlt
    have : pos < t := radical_monotone hpf' hlt'
    omega

theorem not_dvd_two_consecutive_before_prime {p pos t : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hpos : a pos = p) (ht : t + 1 < pos) : ¬ (p ∣ a t ∧ p ∣ a (t + 1)) := by
  intro hboth
  have hex : ∃ s, s + 1 < pos ∧ p ∣ a s ∧ p ∣ a (s + 1) := ⟨t, ht, hboth⟩
  let s := Nat.find hex
  have hs_spec : s + 1 < pos ∧ p ∣ a s ∧ p ∣ a (s + 1) := Nat.find_spec hex
  have hs_ge2 : 2 ≤ s := two_le_of_first_dvd hp hp2 hs_spec.2.1
  obtain ⟨k, hsk⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  have hnot_prev : ¬ p ∣ a k := by
    intro hpk
    have hmin := Nat.find_min hex (m := k) (by omega)
    exact hmin ⟨by omega, hpk, hsk ▸ hs_spec.2.1⟩
  have hs1_lt : k + 2 < pos := by omega
  have hpf_ne : (a (k + 1)).primeFactors ≠ p.primeFactors := by
    rw [hp.primeFactors]
    exact primeFactors_ne_singleton_before_prime hp hpos (by omega)
  have hle : a (k + 2) ≤ p := by
    apply a_add_two_le
    refine ⟨hp.pos, ?_, hpf_ne.symm, ?_⟩
    · rw [mem_terms_iff]
      rintro ⟨i, hi, hai⟩
      have : i = pos := a_injective (hai.trans hpos.symm)
      omega
    · rw [one_lt_gcd_prime_left hp, one_lt_gcd_prime_left hp]
      have hps : p ∣ a (k + 1) := hsk ▸ hs_spec.2.1
      exact ⟨fun _ => hnot_prev, fun _ => hps⟩
  have hd2 : p ∣ a (k + 2) := by
    have : s + 1 = k + 2 := by omega
    exact this ▸ hs_spec.2.2
  have hge : p ≤ a (k + 2) := Nat.le_of_dvd (a_pos (k + 2)) hd2
  have heq : a (k + 2) = p := by omega
  have : k + 2 = pos := a_injective (heq.trans hpos.symm)
  omega

theorem isolated_dvd_before_prime {p pos s : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hpos : a pos = p) (hs : s < pos) (hd : p ∣ a s) :
    2 ≤ s ∧ ¬ p ∣ a (s - 1) ∧ ¬ p ∣ a (s - 2) := by
  have hs2 : 2 ≤ s := two_le_of_first_dvd hp hp2 hd
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 2 := ⟨s - 2, by omega⟩
  have hn1 : ¬ p ∣ a (k + 1) := fun h1 =>
    not_dvd_two_consecutive_before_prime hp hp2 hpos hs ⟨h1, hd⟩
  have hn0 : ¬ p ∣ a k := by
    intro h0
    have hpf_ne : (a (k + 1)).primeFactors ≠ p.primeFactors := by
      rw [hp.primeFactors]
      exact primeFactors_ne_singleton_before_prime hp hpos (by omega)
    have hle : a (k + 2) ≤ p := by
      apply a_add_two_le
      refine ⟨hp.pos, ?_, hpf_ne.symm, ?_⟩
      · rw [mem_terms_iff]
        rintro ⟨i, hi, hai⟩
        have : i = pos := a_injective (hai.trans hpos.symm)
        omega
      · rw [one_lt_gcd_prime_left hp, one_lt_gcd_prime_left hp]
        exact ⟨fun h => False.elim (hn1 h), fun h => False.elim (h h0)⟩
    have hge : p ≤ a (k + 2) := Nat.le_of_dvd (a_pos (k + 2)) hd
    have heq : a (k + 2) = p := by omega
    have : k + 2 = pos := a_injective (heq.trans hpos.symm)
    omega
  refine ⟨by omega, ?_, ?_⟩
  · simpa using hn1
  · simpa using hn0

-- Complete reduction of `main` to COMPOSITE-ONLY exhaustion below `p` at the first multiple of `p`:
-- Primes `< p` are handled automatically by strong induction on `p`!
theorem main_of_composite_only_exhaustion
    (hcomp : ∀ p : ℕ, p.Prime → 2 < p →
      ∀ n : ℕ, p ∣ a n → (∀ i < n, ¬ p ∣ a i) →
      ∀ k : ℕ, 4 ≤ k → k < p → ¬ k.Prime → k ∈ terms n) :
    ((∀ n : ℕ, 0 < a n) ∧ Function.Injective a ∧ ∀ m : ℕ, 0 < m → ∃ n : ℕ, a n = m) ∧
    (∀ i j : ℕ, (a i).Prime → (a j).Prime → i < j → a i < a j) := by
  refine ⟨a_is_permutation, ?_⟩
  -- By strong induction on `p`, for every odd prime `p` and its first multiple `a n`, `a (n + 1) = p`.
  have hsucc_eq : ∀ p : ℕ, p.Prime → 2 < p →
      ∀ n : ℕ, p ∣ a n → (∀ i < n, ¬ p ∣ a i) → a (n + 1) = p := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp hp2 n hpd hmin
      have hle : a (n + 1) ≤ p := (first_dvd_mul_prime_and_succ_le hp hp2 hpd hmin).2
      rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · set k := a (n + 1)
        have hk_pos : 0 < k := a_pos (n + 1)
        have hk_not_mem1 : k ∉ terms (n + 1) := a_not_mem_terms (n + 1)
        have hk_not_mem : k ∉ terms n := by
          intro hm
          apply hk_not_mem1
          rw [terms_succ]
          exact List.mem_cons_of_mem _ hm
        have hn2 : 2 ≤ n := two_le_of_first_dvd hp hp2 hpd
        have hk_ne1 : k ≠ 1 := by
          intro h1
          apply hk_not_mem
          rw [h1, mem_terms_iff]
          exact ⟨0, by omega, a_zero⟩
        have hk_ne2 : k ≠ 2 := by
          intro h2
          apply hk_not_mem
          rw [h2, mem_terms_iff]
          exact ⟨1, by omega, a_one⟩
        by_cases hkp : k.Prime
        · have hk2 : 2 < k := by
            have := hkp.two_le
            omega
          obtain ⟨i, hi_lt, hki⟩ := prime_dvd_order hkp hp hlt n hpd
          have hex_k : ∃ m, k ∣ a m := ⟨i, hki⟩
          let m := Nat.find hex_k
          have hkm : k ∣ a m := Nat.find_spec hex_k
          have hm_min : ∀ j < m, ¬ k ∣ a j := fun j hj => Nat.find_min hex_k hj
          have hm_le_i : m ≤ i := Nat.find_min' hex_k hki
          have ham1 : a (m + 1) = k := ih k hlt hkp hk2 m hkm hm_min
          rcases (by omega : m + 1 < n ∨ m + 1 = n) with hmn_lt | hmn_eq
          · exact False.elim (hk_not_mem ((mem_terms_iff n k).mpr ⟨m + 1, hmn_lt, ham1⟩))
          · have hpd' : p ∣ k := by
              rw [← ham1, hmn_eq]
              exact hpd
            have := Nat.le_of_dvd hk_pos hpd'
            omega
        · have hk_ge4 : 4 ≤ k := by
            by_cases hk3 : k = 3
            · exact False.elim (hkp (hk3 ▸ Nat.prime_three))
            · omega
          exact False.elim (hk_not_mem (hcomp p hp hp2 n hpd hmin k hk_ge4 hlt hkp))
      · exact heq
  have hpos_form : ∀ u : ℕ, (a u).Prime →
      (a u = 2 ∧ u = 1) ∨
      (2 < a u ∧ ∃ n, a u ∣ a n ∧ (∀ k < n, ¬ a u ∣ a k) ∧ u = n + 1) := by
    intro u hu
    rcases (by have := hu.two_le; omega : a u = 2 ∨ 2 < a u) with h2 | hgt2
    · left
      exact ⟨h2, a_injective (h2.trans a_one.symm)⟩
    · right
      refine ⟨hgt2, ?_⟩
      obtain ⟨n, hdn, hmin⟩ := exists_unique_first_dvd hu
      have heq : a (n + 1) = a u := hsucc_eq (a u) hu hgt2 n hdn hmin
      exact ⟨n, hdn, hmin, a_injective heq.symm⟩
  intro i j hi hj hij
  by_contra hnot
  have hle : a j ≤ a i := by omega
  rcases Nat.eq_or_lt_of_le hle with heq | hlt
  · have : i = j := a_injective heq.symm
    omega
  · rcases hpos_form j hj with ⟨_, rfl⟩ | ⟨_, nj, hdnj, hminj, rfl⟩
    · have higt2 : 2 < a i := by omega
      rcases hpos_form i hi with ⟨hi2, _⟩ | ⟨_, ni, hdni, _, rfl⟩
      · omega
      · have := two_le_of_first_dvd hi higt2 hdni
        omega
    · have higt2 : 2 < a i := by omega
      rcases hpos_form i hi with ⟨hi2, _⟩ | ⟨_, ni, hdni, hmini, rfl⟩
      · omega
      · obtain ⟨s, hs_lt, hds⟩ := prime_dvd_order hj hi hlt ni hdni
        have hnj_le_s : nj ≤ s := by
          by_contra hgt
          exact hminj s (by omega) hds
        omega

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a362552_c2.main := by
  intro _ hcomp
  exact main_of_composite_only_exhaustion hcomp

end OMA.R_oeis_a362552_c2_R1
