import OMAStatements.S_oeis_a320142
-- Credit: @LordMike. Shortened from the proof by @yhay81.
import Mathlib

open Finset OMA.S_oeis_a320142 in
theorem OMA.solution : type_of% @OMA.S_oeis_a320142.main := by
  intro n hn
  have n0 : n ≠ 0 := by omega
  -- m is a length iff m divides 2n, m ^ 2 < 2n, and m is odd when it divides n
  have len : ∀ m, m ∈ consecutiveLengths n ↔ m ∣ 2 * n ∧ m ^ 2 < 2 * n ∧ (m ∣ n → Odd m) := by
    intro m
    have S : ∀ a k, (∑ i ∈ range k, (a + i)) * 2 + k = k * (2 * a + k) := fun a k => by
      rw [sum_add_distrib, add_mul, sum_range_id_mul_two]
      cases k <;> simp
      ring
    simp only [consecutiveLengths, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hm, -⟩, a, ⟨ha, -⟩, e⟩
      have e2 : 2 * n = m * (2 * a + m - 1) := by
        rw [Nat.mul_sub_one, ← S, e]; omega
      refine ⟨⟨_, e2⟩, ?_, fun ⟨k, hk⟩ => ?_⟩
      · rw [e2, sq]
        exact Nat.mul_lt_mul_of_pos_left (by omega) hm
      · have : 2 * a + m - 1 = 2 * k := Nat.eq_of_mul_eq_mul_left hm (by rw [← e2, hk]; ring)
        exact Nat.odd_iff.2 (by omega)
    · rintro ⟨⟨c, e⟩, hlt, hp⟩
      have h0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
      have : m < c := Nat.lt_of_mul_lt_mul_left (a := m) (by rwa [← e, ← sq])
      obtain ⟨k, hk⟩ : Odd (m + c) := by
        rcases Nat.even_or_odd c with ⟨r, rfl⟩ | h
        · exact (hp ⟨r, by linarith⟩).add_even ⟨r, rfl⟩
        · exact ((Nat.even_mul.1 (e ▸ even_two_mul n)).resolve_right (Nat.not_even_iff_odd.2 h)).add_odd h
      have := S (k + 1 - m) m
      rw [show 2 * (k + 1 - m) + m = c + 1 by omega, mul_add_one, ← e] at this
      have : m * 2 ≤ 2 * n := e ▸ Nat.mul_le_mul_left m (by omega : 2 ≤ c)
      have : c ≤ 2 * n := e ▸ Nat.le_mul_of_pos_left c h0
      exact ⟨⟨h0, by omega⟩, k + 1 - m, by omega, by omega⟩
  have h1 : (n.divisors.filter (· ^ 2 < 2 * n)).card =
      (middleDivisors n).card + (n.divisors.filter (2 * · ^ 2 < n)).card := by
    rw [← card_union_of_disjoint, middleDivisors, ← filter_or]
    · exact congrArg card (filter_congr fun d _ => by omega)
    · exact disjoint_filter.2 fun d _ _ => by omega
  -- doubled divisors below sqrt(n/2) and odd lengths, versus divisors below sqrt(2n) and even lengths
  have h2 : (n.divisors.filter (2 * · ^ 2 < n)).image (2 * ·) ∪ (consecutiveLengths n).filter (fun m => Odd m)
      = n.divisors.filter (· ^ 2 < 2 * n) ∪ (consecutiveLengths n).filter (fun m => Even m) := by
    ext m
    simp only [mem_union, mem_image, mem_filter, Nat.mem_divisors, len]
    obtain ⟨c, rfl | rfl⟩ := Nat.even_or_odd' m
    · have : (2 * c) ^ 2 < 2 * n ↔ 2 * c ^ 2 < n := by rw [mul_pow]; omega
      have : 2 * c ∣ n → c ∣ n := dvd_of_mul_left_dvd
      simp [mul_dvd_mul_iff_left, parity_simps, *]
      tauto
    · have : 2 * c + 1 ∣ 2 * n ↔ 2 * c + 1 ∣ n :=
        (Nat.coprime_two_right.2 (odd_two_mul_add_one c)).dvd_mul_left
      have : ∀ a, 2 * a ≠ 2 * c + 1 := by omega
      simp [*, parity_simps]
  have h3 := congrArg card h2
  rw [card_union_of_disjoint, card_union_of_disjoint,
    card_image_of_injective _ (mul_right_injective₀ two_ne_zero)] at h3
  · omega
  · refine disjoint_left.2 fun a h h' => ?_
    rw [mem_filter, len] at h'
    exact Nat.not_odd_iff_even.2 h'.2 (h'.1.2.2 (Nat.dvd_of_mem_divisors (mem_filter.1 h).1))
  · refine disjoint_left.2 fun a h h' => ?_
    obtain ⟨c, -, rfl⟩ := mem_image.1 h
    exact Nat.not_odd_iff_even.2 (even_two_mul c) (mem_filter.1 h').2
