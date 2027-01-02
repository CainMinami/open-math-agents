import OMAReductions.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2_H1_R1_H2_R1_H1_R1

/-!
# Pell witnesses for 300 < d ≤ 450

For each radicand congruent to 7 modulo 8, the chosen Y is not divisible by d.
Thus no multiple d * z can belong to Y.divisors.
-/

-- Credit: @Qwert-ly

private abbrev PellCheck (d x y : ℕ) : Prop :=
  0 < y ∧ x ^ 2 = 1 + d * y ^ 2 ∧ ¬ d ∣ y

private theorem checksFrom303 :
    (PellCheck 303 2524 145 ∧ PellCheck 311 16883880 957397) ∧
    (PellCheck 319 12901780 722361 ∧
      (PellCheck 327 217 12 ∧ PellCheck 335 604 33)) := by
  decide +kernel

private theorem checksFrom343 :
    (PellCheck 343 130576328 7050459 ∧ PellCheck 351 62425 3332) ∧
    (PellCheck 359 360 19 ∧
      (PellCheck 367 19019995568 992835687 ∧ PellCheck 375 15124 781)) := by
  decide +kernel

private theorem checksFrom383 :
    (PellCheck 383 18768 959 ∧ PellCheck 391 7338680 371133) ∧
    (PellCheck 399 20 1 ∧
      (PellCheck 407 2663 132 ∧ PellCheck 415 18412804 903849)) := by
  decide +kernel

private theorem checksFrom423 :
    (PellCheck 423 4607 224 ∧ PellCheck 431 151560720 7300423) ∧
    (PellCheck 439 440 21 ∧ PellCheck 447 148 7) := by
  decide +kernel

private theorem pellPoints (k : ℕ) (lo : 37 ≤ k) (hi : k ≤ 55) :
    ∃ x y : ℕ, PellCheck (8 * k + 7) x y := by
  interval_cases k
  · exact ⟨_, _, checksFrom303.1.1⟩
  · exact ⟨_, _, checksFrom303.1.2⟩
  · exact ⟨_, _, checksFrom303.2.1⟩
  · exact ⟨_, _, checksFrom303.2.2.1⟩
  · exact ⟨_, _, checksFrom303.2.2.2⟩
  · exact ⟨_, _, checksFrom343.1.1⟩
  · exact ⟨_, _, checksFrom343.1.2⟩
  · exact ⟨_, _, checksFrom343.2.1⟩
  · exact ⟨_, _, checksFrom343.2.2.1⟩
  · exact ⟨_, _, checksFrom343.2.2.2⟩
  · exact ⟨_, _, checksFrom383.1.1⟩
  · exact ⟨_, _, checksFrom383.1.2⟩
  · exact ⟨_, _, checksFrom383.2.1⟩
  · exact ⟨_, _, checksFrom383.2.2.1⟩
  · exact ⟨_, _, checksFrom383.2.2.2⟩
  · exact ⟨_, _, checksFrom423.1.1⟩
  · exact ⟨_, _, checksFrom423.1.2⟩
  · exact ⟨_, _, checksFrom423.2.1⟩
  · exact ⟨_, _, checksFrom423.2.2⟩

theorem OMA.solution : OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro d hlo hhi _ hmod _ _
  have hd : d = 8 * (d / 8) + 7 := by omega
  have point : ∃ x y : ℕ, PellCheck d x y := by
    rw [hd]
    exact pellPoints (d / 8) (by omega) (by omega)
  obtain ⟨x, y, hy, heq, hnd⟩ := point
  refine ⟨x, y, hy, heq, ?_⟩
  intro s z _ hz _ _
  exact hnd (dvd_trans (dvd_mul_right d z) (Nat.mem_divisors.mp hz).1)
