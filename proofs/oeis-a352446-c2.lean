import OMAStatements.S_oeis_a352446_c2

open OMA.S_oeis_a352446_c2 Finset
open scoped Classical

private lemma triangular (d : ℕ) :
    2 * (d * (d + 1) / 2) = d * (d + 1) := by
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd d with h | h
  · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) _
  · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp (by
      obtain ⟨k, hk⟩ := h
      exact ⟨k+1, by omega⟩)) _

private lemma coeff (n d : ℕ) : realizes n d ↔
    ∃ j : ℕ, d * (d + 1) / 2 + d * j = n := by
  have hs (j : ℕ) : ∑ i ∈ range d, (j+1+i) = d * (d+1)/2 + d*j := by
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, sum_range_id]
    have ht := triangular d
    cases d with
    | zero => simp
    | succ k =>
      rw [Nat.succ_sub_one]
      have he : 2 * ((k+1)*k/2) = (k+1)*k := by
        rw [mul_comm (k+1) k]
        exact triangular k
      nlinarith
  constructor
  · rintro ⟨m, hm, hm'⟩
    obtain ⟨j, rfl⟩ : ∃ j, m = j+1 := ⟨m-1, by omega⟩
    exact ⟨j, (hs j).symm.trans hm'⟩
  · rintro ⟨j, hj⟩
    exact ⟨j+1, by omega, (hs j).trans hj⟩

private lemma oddPart (n d : ℕ) (hd : Odd d) :
    realizes n d ↔ d ∣ n ∧ d * (d + 1) / 2 ≤ n := by
  rw [coeff]
  obtain ⟨k, hk⟩ := hd
  have ht : d * (d+1)/2 = d*(k+1) := by
    have h := triangular d
    have he : d*(d+1) = 2*(d*(k+1)) := by rw [hk]; ring
    nlinarith
  rw [ht]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨⟨k+1+j, by ring⟩, by omega⟩
  · rintro ⟨⟨q, rfl⟩, h⟩
    exact ⟨q-(k+1), by rw [Nat.mul_sub, Nat.add_sub_of_le h]⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a352446_c2.main := by
  intro n hn
  constructor
  · unfold a352446 a341309 a204217
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    simp only [← coeff]
    by_cases h : Even d
    · have no : ¬ Odd d := by
        rintro ⟨k, hk⟩
        obtain ⟨j, hj⟩ := h
        omega
      simp [h, no]
    · have ho := (Nat.even_or_odd d).resolve_left h
      simp [h, ho, oddPart n d ho]
  · unfold a352446
    rw [← sum_filter, ← sum_filter]
    symm
    apply sum_bij (fun k _ => 2*k)
    · intro k hk
      simp only [mem_filter, mem_Icc] at hk ⊢
      obtain ⟨⟨hl, _⟩, j, hj⟩ := hk
      refine ⟨⟨by omega, by nlinarith⟩, even_two_mul _, (coeff _ _).mpr ⟨j, ?_⟩⟩
      have ht := triangular (2*k)
      nlinarith
    · intro a _ b _ hab
      omega
    · intro d hd
      simp only [mem_filter, mem_Icc] at hd
      obtain ⟨⟨hl, hu⟩, ⟨k, hk⟩, hr⟩ := hd
      obtain ⟨j, hj⟩ := (coeff _ _).mp hr
      refine ⟨k, ?_, by omega⟩
      simp only [mem_filter, mem_Icc]
      refine ⟨⟨by omega, by omega⟩, j, ?_⟩
      rw [show d = 2*k by omega] at hj
      have ht := triangular (2*k)
      nlinarith
    · intros
      rfl
