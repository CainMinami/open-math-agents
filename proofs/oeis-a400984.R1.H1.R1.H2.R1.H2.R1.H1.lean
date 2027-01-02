import OMAReductions.R_oeis_a400984_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a400984

private theorem iter_low (j n : ℕ) (hn : n = 1 ∨ n = 2) :
    T^[j] n = 1 ∨ T^[j] n = 2 := by
  induction j generalizing n with
  | zero => exact hn
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    rcases hn with rfl | rfl
    · exact ih (T 1) (by decide)
    · exact ih (T 2) (by decide)

private theorem escape (k N : ℕ) (hk : 2 < k)
    (hlow : T^[N] k = 1 ∨ T^[N] k = 2)
    (havoid : ∀ j, j < N → T^[j] k ≠ k + 1) :
    ¬ ∃ j, T^[j] k = k + 1 := by
  rintro ⟨j, hj⟩
  by_cases hjN : j < N
  · exact havoid j hjN hj
  · have hle : N ≤ j := Nat.le_of_not_gt hjN
    have hsplit : T^[j] k = T^[j - N] (T^[N] k) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
    rw [hsplit] at hj
    rcases iter_low (j - N) (T^[N] k) hlow with h1 | h1
    · omega
    · omega

private theorem classified :
    ∀ i < 300,
      (301 + i) % 3 = 2 ∨
      301 + i = 333 ∨ 301 + i = 376 ∨ 301 + i = 432 ∨ 301 + i = 487 ∨
      ((T^[100] (301 + i) = 1 ∨ T^[100] (301 + i) = 2) ∧
        ∀ j < 100, T^[j] (301 + i) ≠ 301 + i + 1) := by
  decide +kernel

private theorem in_list (k : ℕ) (h : k = 333 ∨ k = 376 ∨ k = 432 ∨ k = 487) :
    k = 3 ∨ k = 7 ∨ k = 9 ∨ k = 19 ∨ k = 25 ∨ k = 91 ∨ k = 121 ∨ k = 166 ∨
      k = 243 ∨ k = 250 ∨ k = 333 ∨ k = 376 ∨ k = 432 ∨ k = 487 ∨ k = 649 ∨
      k = 667 ∨ k = 865 ∨ k = 889 ∨ k = 1153 ∨ k = 2307 ∨ k = 3643 := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem OMA.solution : OMA.R_oeis_a400984_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro k hklo hkhi hmod hhyp
  have hex : ∃ j, T^[j] k = k + 1 := hhyp.2
  have hi : k - 301 < 300 := by omega
  have hclass := classified (k - 301) hi
  have hk : 301 + (k - 301) = k := by omega
  rw [hk] at hclass
  rcases hclass with h2 | h333 | h376 | h432 | h487 | ⟨hlow, havoid⟩
  · exact (hmod h2).elim
  · exact in_list k (Or.inl h333)
  · exact in_list k (Or.inr (Or.inl h376))
  · exact in_list k (Or.inr (Or.inr (Or.inl h432)))
  · exact in_list k (Or.inr (Or.inr (Or.inr h487)))
  · exact (escape k 100 (by omega) hlow havoid hex).elim

