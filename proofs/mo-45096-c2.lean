import OMAStatements.S_mo_45096_c2
import Mathlib

open OMA.S_mo_45096_c2

namespace Brocard

lemma rad_le (n m : ℕ) (hm : m ≠ 0) :
    rad (1 * n.factorial * m ^ 2) ≤ 4 ^ n * m := by
  unfold rad
  have h1 : (1 * n.factorial * m ^ 2).primeFactors = n.factorial.primeFactors ∪ m.primeFactors := by
    rw [one_mul, Nat.primeFactors_mul n.factorial_ne_zero (pow_ne_zero _ hm),
      Nat.primeFactors_pow _ two_ne_zero]
  rw [h1]
  have h2 : ∏ p ∈ n.factorial.primeFactors ∪ m.primeFactors, p ≤
      (∏ p ∈ n.factorial.primeFactors, p) * ∏ p ∈ m.primeFactors, p := by
    rw [← Finset.prod_union_inter]
    refine Nat.le_mul_of_pos_right _ (Finset.prod_pos fun p hp => ?_)
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos
  refine h2.trans (Nat.mul_le_mul ?_ (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)))
  refine le_trans ?_ (primorial_le_four_pow n)
  unfold primorial
  refine Finset.prod_le_prod_of_subset_of_one_le' ?_ ?_
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have := (hp'.dvd_factorial).1 (Nat.dvd_of_mem_primeFactors hp)
    simp [hp']; omega
  · intro p hp _
    exact (Finset.mem_filter.1 hp).2.one_lt.le

lemma finite_of_abc (e K : ℝ) (he : 0 < e) (he1 : e < 1) (h : ABCInequality e K) :
    {s : ℕ × ℕ | s.1.factorial + 1 = s.2 ^ 2}.Finite := by
  -- exponential bound on `m ^ 2`
  set L : ℝ := max K 1 with hL
  have hL1 : 1 ≤ L := le_max_right _ _
  set t : ℝ := 2 / (1 - e) with ht
  have h1e : 0 < 1 - e := by linarith
  have key : ∀ n m : ℕ, n.factorial + 1 = m ^ 2 →
      (n.factorial : ℝ) ≤ L ^ t * (((4 : ℝ) ^ (1 + e)) ^ t) ^ n := by
    intro n m hnm
    have hm : m ≠ 0 := by rintro rfl; simp at hnm
    have hm0 : (0 : ℝ) < m := by positivity
    have h3 := h 1 n.factorial (m ^ 2) one_pos n.factorial_pos (Nat.coprime_one_left _) (by omega)
    have h4 : ((rad (1 * n.factorial * m ^ 2) : ℕ) : ℝ) ≤ 4 ^ n * m := by
      exact_mod_cast rad_le n m hm
    have h5 : (m : ℝ) ^ (2 : ℝ) ≤ L * ((4 ^ n) ^ (1 + e) * (m : ℝ) ^ (1 + e)) := by
      have : ((m ^ 2 : ℕ) : ℝ) = (m : ℝ) ^ (2 : ℝ) := by push_cast; rw [Real.rpow_two]
      rw [← this]
      refine h3.trans ?_
      rw [← Real.mul_rpow (by positivity) hm0.le]
      refine mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow (by positivity) h4 (by linarith))
        (by positivity) (by positivity)
    have h6 : (m : ℝ) ^ (1 - e) ≤ L * (4 ^ n) ^ (1 + e) := by
      have h7 : (m : ℝ) ^ (2 : ℝ) = (m : ℝ) ^ (1 - e) * (m : ℝ) ^ (1 + e) := by
        rw [← Real.rpow_add hm0]; ring_nf
      rw [h7, ← mul_assoc] at h5
      exact le_of_mul_le_mul_right h5 (by positivity)
    have h8 := Real.rpow_le_rpow (z := t) (by positivity) h6 (by positivity)
    rw [← Real.rpow_mul hm0.le, show (1 - e) * t = 2 by rw [ht]; field_simp,
      Real.mul_rpow (by positivity) (by positivity), Real.rpow_two] at h8
    have h9 : (((4 : ℝ) ^ n) ^ (1 + e)) ^ t = (((4 : ℝ) ^ (1 + e)) ^ t) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul, ← Real.rpow_mul,
        ← Real.rpow_mul, ← Real.rpow_mul] <;> first | positivity | (congr 1; ring)
    rw [h9] at h8
    have : (n.factorial : ℝ) + 1 = (m : ℝ) ^ 2 := by exact_mod_cast hnm
    linarith
  -- factorials beat exponentials
  set C : ℝ := ((4 : ℝ) ^ (1 + e)) ^ t with hC
  have hlim := (FloorSemiring.tendsto_pow_div_factorial_atTop C).const_mul (L ^ t)
  rw [mul_zero] at hlim
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds one_pos))
  refine ((Set.finite_Iio N).prod (Set.finite_Iic (N.factorial + 1))).subset ?_
  rintro ⟨n, m⟩ hnm
  simp only [Set.mem_setOf_eq] at hnm
  have hn : n < N := by
    by_contra hc
    have h1 := hN n (not_lt.1 hc)
    have h2 := key n m hnm
    have h3 : (0 : ℝ) < n.factorial := by positivity
    rw [← mul_div_assoc, div_lt_one h3] at h1
    linarith
  refine ⟨hn, ?_⟩
  have h1 : n.factorial ≤ N.factorial := Nat.factorial_le hn.le
  have h2 : m ≤ m ^ 2 := Nat.le_self_pow two_ne_zero m
  simp only [Set.mem_Iic]; omega

lemma check : ∀ n ∈ Finset.range 301, n = 4 ∨ n = 5 ∨ n = 7 ∨
    (n.factorial + 1).sqrt * (n.factorial + 1).sqrt ≠ n.factorial + 1 := by
  decide +kernel

end Brocard

theorem OMA.solution : type_of% @OMA.S_mo_45096_c2.main := by
  refine ⟨fun ⟨e, K, he, he1, h⟩ => Brocard.finite_of_abc e K he he1 h, fun n m hn => ⟨fun h => ?_, ?_⟩⟩
  · have hs : (n.factorial + 1).sqrt = m := by rw [h, sq, Nat.sqrt_eq]
    rcases Brocard.check n (by simp; omega) with rfl | rfl | rfl | h1
    · have : m = 5 := by rw [← hs]; decide +kernel
      simp [this]
    · have : m = 11 := by rw [← hs]; decide +kernel
      simp [this]
    · have : m = 71 := by rw [← hs]; decide +kernel
      simp [this]
    · rw [hs, h, sq] at h1; exact absurd rfl h1
  · rintro (h | h | h) <;> (obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; decide +kernel)
