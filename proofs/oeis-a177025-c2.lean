import OMAStatements.S_oeis_a177025_c2
import Mathlib

/-!
Proof of both conjectures of A177025.

Both parts rest on one count (`a_eq`): for `n ≥ 3`, `a n` is the number of `k` with `2 ≤ k < n` and
`k (k - 1) / 2 ∣ n - k` (the pair `(s, k)` with `n = k + (s - 2) k (k - 1) / 2` is determined by `k`).

First part (every positive integer `v` is a value): `n = 2 ^ (2 ^ v)` has `a n = v`. If `k (k - 1) ∣ 2 (n - k)`
then `k ∣ 2 n`, so `k = 2 ^ e` with `1 ≤ e < 2 ^ v`, and `2 ^ e - 1 ∣ 2 (n - 1)`, so `2 ^ e - 1 ∣ 2 ^ (2 ^ v) - 1`,
which by `gcd (2 ^ e - 1) (2 ^ j - 1) = 2 ^ gcd e j - 1` forces `e ∣ 2 ^ v`, that is `e = 2 ^ i` with `i < v`.
Conversely each `k = 2 ^ (2 ^ i)`, `i < v`, works, since `n = k ^ (2 ^ (v - i))` and `k - 1 ∣ k ^ q - 1`.
So the admissible `k` are the `v` numbers `2 ^ (2 ^ i)`, `i < v`.

Second part (generating function): the coefficient of `x ^ n` in `x * x ^ k / (1 - x ^ (k (k + 1) / 2))` is `1`
when `k + 1 ≤ n` and `k (k + 1) / 2 ∣ n - (k + 1)`, else `0`. With `k' = k + 1` these are the `k'` in `[3, n]`
with `k' (k' - 1) / 2 ∣ n - k'`; against `a_eq` the value `k' = n` (always admissible) replaces `k' = 2`
(always admissible), so the two counts agree. The same argument, in another arrangement, is in the proof of the
parent statement oeis-a177025 by @ceejcake.
-/

open Filter
open scoped Topology PowerSeries.WithPiTopology

namespace A177025c2

open OMA.S_oeis_a177025_c2

/-- `m (m - 1) / 2 ≥ 1` for `m ≥ 2`. -/
lemma tri_pos (m : ℕ) (hm : 2 ≤ m) : 1 ≤ m * (m - 1) / 2 := by
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have : 1 ≤ m - 1 := by omega
  nlinarith

/-- For `n ≥ 3`, `a n` counts the `k` in `[2, n)` with `k (k - 1) / 2 ∣ n - k`. -/
lemma a_eq (n : ℕ) (hn : 3 ≤ n) :
    a n = ((Finset.Ico 2 n).filter (fun k => k * (k - 1) / 2 ∣ n - k)).card := by
  unfold a
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    obtain ⟨s, m⟩ := p
    obtain ⟨⟨⟨hs1, hs2⟩, hm1, hm2⟩, hP⟩ := hp
    simp only [polygonal] at hs1 hs2 hm1 hm2 hP ⊢
    have hm : 2 ≤ m := by
      by_contra hm
      have : m = 1 := by omega
      subst this
      simp at hP
      omega
    have ht := tri_pos m hm
    have hu1 : 1 * 1 ≤ (s - 2) * (m * (m - 1) / 2) := Nat.mul_le_mul (by omega) ht
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨hm, by omega⟩, ?_⟩
    have : n - m = (s - 2) * (m * (m - 1) / 2) := by omega
    rw [this]
    exact Dvd.intro_left _ rfl
  · intro p1 hp1 p2 hp2 h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp1 hp2
    obtain ⟨s1, m1⟩ := p1
    obtain ⟨s2, m2⟩ := p2
    simp only [polygonal] at hp1 hp2 h
    subst h
    have hm : 2 ≤ m1 := by
      by_contra hm
      have h1 : m1 = 1 := by omega
      subst h1
      have h2 := hp1.2
      simp at h2
      omega
    have ht := tri_pos m1 hm
    have h' : (s1 - 2) * (m1 * (m1 - 1) / 2) = (s2 - 2) * (m1 * (m1 - 1) / 2) := by omega
    have h'' := Nat.eq_of_mul_eq_mul_right (by omega) h'
    exact Prod.ext (by simp only; omega) rfl
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ico] at hk
    obtain ⟨⟨hk1, hk2⟩, c, hc⟩ := hk
    have ht := tri_pos k hk1
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with rfl | h
      · simp at hc
        omega
      · exact h
    have hcle : c ≤ k * (k - 1) / 2 * c := Nat.le_mul_of_pos_left c ht
    refine ⟨(c + 2, k), ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, polygonal]
    refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, ?_⟩
    rw [Nat.add_sub_cancel, mul_comm c, ← hc]
    omega

/-- The admissible `k` for `n = 2 ^ (2 ^ v)` are exactly the numbers `2 ^ (2 ^ i)` with `i < v`. -/
lemma filter_pow (v : ℕ) :
    (Finset.Ico 2 (2 ^ 2 ^ v)).filter (fun k => k * (k - 1) / 2 ∣ 2 ^ 2 ^ v - k) =
      (Finset.range v).image (fun i => 2 ^ 2 ^ i) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨hk1, hk2⟩, hd⟩
    have heven : 2 ∣ k * (k - 1) := (Nat.even_mul_pred_self k).two_dvd
    have h2 : k * (k - 1) ∣ 2 * (2 ^ 2 ^ v - k) := by
      have h := Nat.mul_dvd_mul_left 2 hd
      rwa [Nat.mul_div_cancel' heven] at h
    have hkN : k ∣ 2 ^ (2 ^ v + 1) := by
      have h3 : k ∣ 2 * (2 ^ 2 ^ v - k) := (Dvd.intro _ rfl).trans h2
      have h4 : k ∣ 2 * (2 ^ 2 ^ v - k) + 2 * k := Dvd.dvd.add h3 (Dvd.intro_left _ rfl)
      have h5 : 2 * (2 ^ 2 ^ v - k) + 2 * k = 2 ^ (2 ^ v + 1) := by
        rw [pow_succ]
        omega
      rwa [h5] at h4
    obtain ⟨e, he, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hkN
    have heJ : e < 2 ^ v := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hk2
    have hpe : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    have h5 : 2 ^ e - 1 ∣ 2 * (2 ^ 2 ^ v - 1) := by
      have h3 : 2 ^ e - 1 ∣ 2 * (2 ^ 2 ^ v - 2 ^ e) := (Dvd.intro_left _ rfl).trans h2
      have h4 : 2 ^ e - 1 ∣ 2 * (2 ^ 2 ^ v - 2 ^ e) + 2 * (2 ^ e - 1) :=
        Dvd.dvd.add h3 (Dvd.intro_left _ rfl)
      have h6 : 2 * (2 ^ 2 ^ v - 2 ^ e) + 2 * (2 ^ e - 1) = 2 * (2 ^ 2 ^ v - 1) := by omega
      rwa [h6] at h4
    have hodd : Nat.Coprime (2 ^ e - 1) 2 := by
      rw [Nat.coprime_two_right]
      have he0 : e ≠ 0 := by
        rintro rfl
        simp at hk1
      exact Nat.Even.sub_odd hpe ((Nat.even_pow' he0).mpr even_two) odd_one
    have h6 : 2 ^ e - 1 ∣ 2 ^ 2 ^ v - 1 := hodd.dvd_of_dvd_mul_left h5
    have h7 : e ∣ 2 ^ v := by
      have hg := Nat.pow_sub_one_gcd_pow_sub_one 2 e (2 ^ v)
      rw [Nat.gcd_eq_left h6] at hg
      have hpg : 1 ≤ 2 ^ Nat.gcd e (2 ^ v) := Nat.one_le_two_pow
      have h8 : 2 ^ e = 2 ^ Nat.gcd e (2 ^ v) := by omega
      have h9 := Nat.pow_right_injective (le_refl 2) h8
      rw [h9]
      exact Nat.gcd_dvd_right _ _
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h7
    exact ⟨i, (Nat.pow_lt_pow_iff_right (by norm_num)).mp heJ, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    have hlt : 2 ^ i < 2 ^ v := Nat.pow_lt_pow_right (by norm_num) hi
    refine ⟨⟨?_, Nat.pow_lt_pow_right (by norm_num) hlt⟩, ?_⟩
    · calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ 2 ^ i := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
    · have hN : 2 ^ 2 ^ v = (2 ^ 2 ^ i) ^ (2 ^ (v - i)) := by
        rw [← pow_mul, ← pow_add]
        congr 2
        omega
      obtain ⟨q, hq⟩ : ∃ q, 2 ^ (v - i) = q + 1 :=
        ⟨2 ^ (v - i) - 1, by have := Nat.one_le_two_pow (n := v - i); omega⟩
      rw [hN, hq]
      generalize 2 ^ 2 ^ i = K
      obtain ⟨c, hc⟩ := Nat.sub_one_dvd_pow_sub_one (x := K) (n := q)
      have heven : 2 ∣ K * (K - 1) := (Nat.even_mul_pred_self K).two_dvd
      have h1 : K ^ (q + 1) - K = K * (K - 1) / 2 * (2 * c) := by
        rw [← mul_assoc, Nat.div_mul_cancel heven, mul_assoc, ← hc, pow_succ', Nat.mul_sub, mul_one]
      rw [h1]
      exact Dvd.intro _ rfl

/-- First conjecture: `a (2 ^ (2 ^ v)) = v`, so every positive integer is a value. -/
lemma part_one (v : ℕ) (hv : 1 ≤ v) : ∃ n : ℕ, 3 ≤ n ∧ a n = v := by
  have h3 : 3 ≤ 2 ^ 2 ^ v := by
    have h2 : 2 ^ 1 ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) hv
    calc 3 ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ 2 ^ v := Nat.pow_le_pow_right (by norm_num) h2
  refine ⟨2 ^ 2 ^ v, h3, ?_⟩
  rw [a_eq _ h3, filter_pow, Finset.card_image_of_injective, Finset.card_range]
  intro i j h
  exact Nat.pow_right_injective (le_refl 2) (Nat.pow_right_injective (le_refl 2) h)

/-- `1 / (1 - x ^ d)` has coefficient `1` at the multiples of `d` and `0` elsewhere. -/
lemma inv_one_sub_X_pow (d : ℕ) (hd : 0 < d) :
    ((1 : PowerSeries ℚ) - PowerSeries.X ^ d)⁻¹ =
      PowerSeries.mk (fun i => if d ∣ i then (1 : ℚ) else 0) := by
  rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp [hd.ne'])]
  ext i
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk,
    PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hdi : d ≤ i
  · have hiff : d ∣ i - d ↔ d ∣ i := by
      constructor
      · intro h
        have h' := Nat.dvd_add h (dvd_refl d)
        rwa [Nat.sub_add_cancel hdi] at h'
      · intro h
        exact Nat.dvd_sub h dvd_rfl
    have hi0 : i ≠ 0 := by omega
    simp [hdi, hiff, hi0]
  · have hnd : ¬ d ∣ i ∨ i = 0 := by
      by_cases hi : i = 0
      · exact Or.inr hi
      · exact Or.inl (fun h => hdi (Nat.le_of_dvd (by omega) h))
    rcases hnd with h | rfl
    · have hi0 : i ≠ 0 := by
        rintro rfl
        exact h (dvd_zero d)
      simp [hdi, h, hi0]
    · simp [hdi]

/-- The coefficient of `x ^ n` in the `k`-th term of the conjectured generating function. -/
lemma coeff_term (n k : ℕ) (hk : 2 ≤ k) :
    PowerSeries.coeff n (PowerSeries.X *
        (PowerSeries.X ^ k * (1 - PowerSeries.X ^ (k * (k + 1) / 2))⁻¹ : PowerSeries ℚ)) =
      if k + 1 ≤ n ∧ k * (k + 1) / 2 ∣ n - (k + 1) then (1 : ℚ) else 0 := by
  have hpos : 0 < k * (k + 1) / 2 := by
    have h := tri_pos (k + 1) (by omega)
    rw [Nat.add_sub_cancel, mul_comm] at h
    omega
  rw [← mul_assoc, ← pow_succ', inv_one_sub_X_pow _ hpos, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_mk]
  by_cases h : k + 1 ≤ n <;> simp [h]

/-- Second conjecture: the generating function. -/
lemma part_two :
    Tendsto
      (fun N : ℕ => (PowerSeries.X : PowerSeries ℚ) *
        ∑ k ∈ Finset.Ico 2 N,
          (PowerSeries.X : PowerSeries ℚ) ^ k * (1 - PowerSeries.X ^ (k * (k + 1) / 2))⁻¹)
      atTop
      (𝓝 (PowerSeries.mk (fun n : ℕ => if 3 ≤ n then (a n : ℚ) else 0))) := by
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  apply tendsto_atTop_of_eventually_const (i₀ := n + 1)
  intro N hN
  rw [Finset.mul_sum, map_sum,
    Finset.sum_congr rfl (fun k hk => coeff_term n k (Finset.mem_Ico.mp hk).1),
    Finset.sum_boole, PowerSeries.coeff_mk]
  split_ifs with h3
  · norm_cast
    rw [a_eq n h3]
    refine Finset.card_bij (fun k _ => if k + 1 = n then 2 else k + 1) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
      obtain ⟨⟨h1, h2⟩, h4, h5⟩ := hk
      split_ifs with h
      · exact ⟨⟨le_refl 2, by omega⟩, by norm_num⟩
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [Nat.add_sub_cancel, mul_comm]
        exact h5
    · intro k1 hk1 k2 hk2 h
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk1 hk2
      split_ifs at h <;> omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk
      obtain ⟨⟨h1, h2⟩, h5⟩ := hk
      by_cases h : k = 2
      · subst h
        refine ⟨n - 1, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_Ico]
          refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
          rw [show n - (n - 1 + 1) = 0 by omega]
          exact dvd_zero _
        · exact if_pos (by omega)
      · refine ⟨k - 1, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_Ico]
          refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
          rw [show k - 1 + 1 = k by omega, mul_comm]
          exact h5
        · show (if k - 1 + 1 = n then 2 else k - 1 + 1) = k
          rw [if_neg (by omega)]
          omega
  · norm_cast
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k hk h
    simp only [Finset.mem_Ico] at hk
    omega

end A177025c2

theorem OMA.solution : type_of% @OMA.S_oeis_a177025_c2.main :=
  ⟨A177025c2.part_one, A177025c2.part_two⟩
