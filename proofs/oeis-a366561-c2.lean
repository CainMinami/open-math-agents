import OMAStatements.S_oeis_a366561_c2

namespace OMA.P_oeis_a366561_c2

open OMA.S_oeis_a366561_c2 Finset

private lemma gcd_dvd_aux {a b n : ℤ} (h : n ∣ a - b) : Int.gcd a n ∣ Int.gcd b n := by
  have h1 : ((Int.gcd a n : ℕ) : ℤ) ∣ a := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have h2 : ((Int.gcd a n : ℕ) : ℤ) ∣ n := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have h3 : ((Int.gcd a n : ℕ) : ℤ) ∣ b := by
    have := dvd_sub h1 (h2.trans h)
    rwa [sub_sub_cancel] at this
  exact Nat.dvd_gcd (Int.natCast_dvd.mp h3) (Int.natCast_dvd.mp h2)

private lemma gcd_congr {a b n : ℤ} (h : n ∣ a - b) : Int.gcd a n = Int.gcd b n :=
  Nat.dvd_antisymm (gcd_dvd_aux h) (gcd_dvd_aux (by rw [← neg_sub]; exact (dvd_neg).mpr h))

/-- Every residue class has a representative in 1..n. -/
private lemma rep (n : ℕ) (hn : 1 ≤ n) (X : ℤ) : ∃ x ∈ Icc 1 n, (n : ℤ) ∣ (x : ℤ) - X := by
  have h0 := Int.emod_nonneg (X - 1) (by omega : (n : ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos (X - 1) (by omega : (0 : ℤ) < n)
  have h2 := Int.emod_add_mul_ediv (X - 1) n
  refine ⟨((X - 1) % n).toNat + 1, by rw [mem_Icc]; omega, -((X - 1) / n), ?_⟩
  push_cast
  rw [Int.toNat_of_nonneg h0]
  linear_combination h2

private lemma zero_iff (n k : ℕ) : T n k = 0 ↔ ∀ y ∈ Icc 1 n, ∀ x ∈ Icc 1 n,
    Int.gcd ((x : ℤ) ^ 2 - (y : ℤ) ^ 2) (n : ℤ) ≠ k := by
  unfold T
  simp only [sum_eq_zero_iff, ite_eq_right_iff, one_ne_zero, imp_false, ne_eq]

/-- It is enough to hit the value k by a difference of two integer squares. -/
private lemma hit (n k : ℕ) (hn : 1 ≤ n) (X Y : ℤ) (h : Int.gcd (X ^ 2 - Y ^ 2) (n : ℤ) = k) :
    T n k ≠ 0 := by
  rw [Ne, zero_iff]
  intro hz
  obtain ⟨x, hx, c, hc⟩ := rep n hn X
  obtain ⟨y, hy, d, hd⟩ := rep n hn Y
  refine hz y hy x hx ?_
  rw [← h]
  refine gcd_congr ⟨c * (x + X) - d * (y + Y), ?_⟩
  linear_combination (x + X) * hc - (y + Y) * hd

private lemma no_two (a b : ℤ) (h : 2 ∣ a ^ 2 - b ^ 2) : 4 ∣ a ^ 2 - b ^ 2 := by
  rcases Int.even_or_odd' a with ⟨s, rfl | rfl⟩ <;> rcases Int.even_or_odd' b with ⟨t, rfl | rfl⟩
  · exact ⟨s ^ 2 - t ^ 2, by ring⟩
  · exfalso
    obtain ⟨c, hc⟩ := h
    have : 2 * (c - 2 * s ^ 2 + 2 * t ^ 2 + 2 * t) = -1 := by linear_combination -hc
    omega
  · exfalso
    obtain ⟨c, hc⟩ := h
    have : 2 * (c - 2 * s ^ 2 - 2 * s + 2 * t ^ 2) = 1 := by linear_combination -hc
    omega
  · exact ⟨s ^ 2 + s - t ^ 2 - t, by ring⟩

end OMA.P_oeis_a366561_c2

open OMA.P_oeis_a366561_c2 OMA.S_oeis_a366561_c2 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a366561_c2.main := by
  intro n k hk hkn
  have hn : 1 ≤ n := hk.trans hkn
  constructor
  · intro hz
    by_contra hc
    rw [not_or, not_not] at hc
    obtain ⟨hd, h4⟩ := hc
    have hself : Nat.gcd k n = k := Nat.gcd_eq_left hd
    rcases (by omega : k % 2 = 1 ∨ k % 4 = 0 ∨ k % 4 = 2) with h | h | h
    · obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
      refine hit n _ hn ((j : ℤ) + 1) j ?_ hz
      rw [show ((j : ℤ) + 1) ^ 2 - (j : ℤ) ^ 2 = ((2 * j + 1 : ℕ) : ℤ) by push_cast; ring]
      exact hself
    · obtain ⟨j, rfl⟩ : ∃ j, k = 4 * j := ⟨k / 4, by omega⟩
      refine hit n _ hn ((j : ℤ) + 1) ((j : ℤ) - 1) ?_ hz
      rw [show ((j : ℤ) + 1) ^ 2 - ((j : ℤ) - 1) ^ 2 = ((4 * j : ℕ) : ℤ) by push_cast; ring]
      exact hself
    · have h4n : ¬ 4 ∣ n := fun hh => h4 ⟨h, hh⟩
      obtain ⟨j, rfl⟩ : ∃ j, k = 4 * j + 2 := ⟨k / 4, by omega⟩
      obtain ⟨m, rfl⟩ := hd
      have hm : Odd m := by
        rw [← Nat.not_even_iff_odd]
        rintro ⟨r, rfl⟩
        exact h4n ⟨(2 * j + 1) * r, by ring⟩
      refine hit _ _ hn (2 * (j : ℤ) + 2) (2 * (j : ℤ)) ?_ hz
      rw [show (2 * (j : ℤ) + 2) ^ 2 - (2 * (j : ℤ)) ^ 2 = (((4 * j + 2) * 2 : ℕ) : ℤ) by
        push_cast; ring]
      change Nat.gcd ((4 * j + 2) * 2) ((4 * j + 2) * m) = 4 * j + 2
      rw [Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one (Nat.coprime_two_left.mpr hm), mul_one]
  · intro h
    rw [zero_iff]
    intro y _ x _ hg
    have h1 : (k : ℤ) ∣ (x : ℤ) ^ 2 - (y : ℤ) ^ 2 := by
      rw [← hg]; exact Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have h2 : k ∣ n := by rw [← hg]; exact Nat.gcd_dvd_right _ _
    rcases h with h | ⟨h3, h4⟩
    · exact h h2
    · have h5 : (4 : ℤ) ∣ (x : ℤ) ^ 2 - (y : ℤ) ^ 2 :=
        no_two _ _ ((Int.natCast_dvd_natCast.mpr (by omega : 2 ∣ k)).trans h1)
      have h6 : 4 ∣ k := by
        rw [← hg]
        exact Nat.dvd_gcd (Int.natCast_dvd.mp (by exact_mod_cast h5)) h4
      omega
