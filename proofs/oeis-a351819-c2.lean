import OMAStatements.S_oeis_a351819_c2

namespace OMA.P_oeis_a351819_c2

open OMA.S_oeis_a351819_c2 Finset

private lemma top_eq (k : ℕ) (hk : 1 ≤ k) : (2 * k - 1) * (2 * k - 1 + 1) / 2 = firstRow k := by
  rw [show 2 * k - 1 + 1 = 2 * k by omega, firstRow,
    show (2 * k - 1) * (2 * k) = 2 * (k * (2 * k - 1)) by ring,
    Nat.mul_div_cancel_left _ (by norm_num)]

private lemma pos_iff (n k : ℕ) (hk : 1 ≤ k) :
    0 < subparts n k ↔ firstRow k ≤ n ∧ (n - firstRow k) % (2 * k - 1) = 0 := by
  have hs : steps n (2 * k - 1) = 0 ↔
      ¬ (firstRow k ≤ n ∧ (n - firstRow k) % (2 * k - 1) = 0) := by
    unfold steps
    simp only [top_eq k hk]
    split_ifs with h
    · simp [h]
    · simp [h]
  unfold subparts
  simp only []
  by_cases h : steps n (2 * k - 1) = 0
  · rw [if_pos h]
    exact ⟨fun h0 => absurd h0 (lt_irrefl 0), fun h1 => absurd h1 (hs.mp h)⟩
  · rw [if_neg h]
    refine ⟨fun _ => not_not.mp (fun h1 => h (hs.mpr h1)), fun _ => ?_⟩
    split_ifs <;> norm_num

private lemma dvd_iff (n k : ℕ) (h : firstRow k ≤ n) :
    (n - firstRow k) % (2 * k - 1) = 0 ↔ (2 * k - 1) ∣ n := by
  rw [← Nat.dvd_iff_mod_eq_zero]
  exact (Nat.dvd_sub_iff_left h ⟨k, by rw [firstRow, mul_comm]⟩)

private lemma count (n : ℕ) (hn : 1 ≤ n) :
    #{k ∈ Icc 1 n | 0 < subparts n k} = representations n := by
  unfold representations
  rw [← card_image_of_injOn (s := {k ∈ Icc 1 n | 0 < subparts n k}) (f := fun k => 2 * k - 1)]
  · congr 1
    ext d
    simp only [mem_image, mem_filter, mem_Icc, Nat.mem_divisors, decide_eq_true_eq]
    constructor
    · rintro ⟨k, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      rw [pos_iff n k h1] at h3
      refine ⟨⟨(dvd_iff n k h3.1).mp h3.2, by omega⟩, by omega, ⟨k - 1, by omega⟩, ?_⟩
      rw [top_eq k h1]
      exact h3.1
    · rintro ⟨⟨h1, h2⟩, h3, ⟨j, rfl⟩, h5⟩
      have e : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
      have h6 : firstRow (j + 1) ≤ n := by
        rw [← top_eq (j + 1) (by omega), e]; exact h5
      refine ⟨j + 1, ⟨⟨by omega, ?_⟩, ?_⟩, e⟩
      · have := Nat.le_of_dvd hn h1
        omega
      · rw [pos_iff n (j + 1) (by omega)]
        exact ⟨h6, (dvd_iff n (j + 1) h6).mpr (by rw [e]; exact h1)⟩
  · intro x hx y hy h
    have hx' := (mem_Icc.mp (mem_filter.mp hx).1).1
    have hy' := (mem_Icc.mp (mem_filter.mp hy).1).1
    simp only at h
    omega

end OMA.P_oeis_a351819_c2

open OMA.P_oeis_a351819_c2 OMA.S_oeis_a351819_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a351819_c2.main := by
  refine ⟨count, ?_⟩
  intro k n hk h
  rw [pos_iff n k hk]
  exact ⟨fun h1 => h1.2, fun h1 => ⟨h, h1⟩⟩
