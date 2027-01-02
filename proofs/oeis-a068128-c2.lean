import OMAStatements.S_oeis_a068128_c2

open OMA.S_oeis_a068128_c2

private lemma zeroDigits (l : List ℕ) (h : l.sum = 0) : Nat.ofDigits 10 l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.sum_cons] at h
    simp [Nat.ofDigits_cons, ih (by omega), show a = 0 by omega]

private lemma oneDigit (l : List ℕ) (h : l.sum = 1) :
    ∃ m : ℕ, Nat.ofDigits 10 l = 10 ^ m := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.sum_cons] at h
    by_cases ha : a = 0
    · obtain ⟨m, hm⟩ := ih (by omega)
      exact ⟨m + 1, by simp [Nat.ofDigits_cons, ha, hm, pow_succ']⟩
    · exact ⟨0, by simp [Nat.ofDigits_cons, zeroDigits l (by omega), show a = 1 by omega]⟩

private lemma growth (m : ℕ) : 4 * 10 ^ (m + 2) < 25 ^ (m + 2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show m.succ + 2 = (m + 2) + 1 by omega, pow_succ 10 (m + 2), pow_succ 25 (m + 2)]
    omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a068128_c2.main) := by
  intro h
  apply h 1 (by decide)
  apply (Set.finite_Iic (10 : ℕ)).subset
  rintro t ⟨⟨n, ht⟩, hs⟩
  change (Nat.digits 10 t).sum = 1 at hs
  obtain ⟨m, hm⟩ := oneDigit _ hs
  rw [Nat.ofDigits_digits] at hm
  change t ≤ 10
  rw [hm]
  have he : (n + 1) * n = 10 ^ m * 2 := by
    rw [← hm, ht]
    simpa [triangular] using Nat.add_one_mul_choose_eq n 1
  have hn : 0 < n := by
    by_contra! hz
    have hp : 0 < 10 ^ m := by positivity
    rw [show n = 0 by omega, mul_zero] at he
    omega
  have hd : 5 ^ m ∣ (n + 1) * n := by
    rw [he]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) m) _
  have hp : Nat.Prime 5 := by decide
  have hb : 5 ^ m ≤ n + 1 := by
    by_cases ha : 5 ∣ n
    · have hc := (hp.coprime_iff_not_dvd.mpr (show ¬ 5 ∣ n + 1 by omega)).pow_left m
      exact (Nat.le_of_dvd hn (hc.dvd_of_dvd_mul_left hd)).trans (by omega)
    · have hc := (hp.coprime_iff_not_dvd.mpr ha).pow_left m
      exact Nat.le_of_dvd (by omega) (hc.dvd_of_dvd_mul_right hd)
  have hu : 25 ^ m ≤ 4 * 10 ^ m := by
    calc
      _ = 5 ^ m * 5 ^ m := by rw [← mul_pow]; rfl
      _ ≤ (n + 1) * (2 * n) := Nat.mul_le_mul hb (by omega)
      _ = 4 * 10 ^ m := by rw [mul_left_comm, he]; ring
  match m with
  | 0 => decide
  | 1 => decide
  | k + 2 => exact False.elim ((growth k).not_ge hu)

