import OMAReductions.R_Erdos422_erdos_422_variants_well_defined_R1_H2_R1

/-!
Two one-sided jump inequalities on already valid prefixes suffice for
Hofstadter Q. The safety step uses the shared argument one position
earlier in the preceding recurrence. No lower jump estimate is needed.
-/

-- Reduction Erdos422.erdos_422.variants.well_defined.R1.H2.R1.H2.R1 of step Erdos422.erdos_422.variants.well_defined.R1.H2.R1.H2
-- Credit: @winsid96

namespace OMA.R_Erdos422_erdos_422_variants_well_defined_R1_H2_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f5c4cab3b15bf4422aa5c990c7159e0cc9dcb8d7/reductions/Erdos422.erdos_422.variants.well_defined.R1.H2.R2.lean#L24-L44 (via LTS Wiki)
-- Adapted to also check the one-step inequality starting at five.
private theorem initial_band {q : ℕ → ℕ} (h : q 1 = 1 ∧ q 2 = 1 ∧ ∀ n : ℕ, 2 < n → q n =
    if 0 < q (n-1) ∧ q (n-1) < n ∧ 0 < q (n-2) ∧ q (n-2) < n then
      q (n - q (n-1)) + q (n - q (n-2)) else 0) :
    ∀ n, 0 < n → n < 10 → 0 < q n ∧ q n ≤ n ∧ 3*q n ≤ 2*n+1 ∧
      (5 ≤ n → 3*q n ≤ n + 2*q (n-1)) := by
  obtain ⟨h1,h2,rec⟩ := h
  have h3 : q 3 = 2 := by
    simpa [Nat.reduceSub, h1, h2] using rec 3 (by decide)
  have h4 : q 4 = 3 := by
    simpa [Nat.reduceSub, h1, h2, h3] using rec 4 (by decide)
  have h5 : q 5 = 3 := by
    simpa [Nat.reduceSub, h1, h2, h3, h4] using rec 5 (by decide)
  have h6 : q 6 = 4 := by
    simpa [Nat.reduceSub, h1, h2, h3, h4, h5] using rec 6 (by decide)
  have h7 : q 7 = 5 := by
    simpa [Nat.reduceSub, h1, h2, h3, h4, h5, h6] using rec 7 (by decide)
  have h8 : q 8 = 5 := by
    simpa [Nat.reduceSub, h1, h2, h3, h4, h5, h6, h7] using rec 8 (by decide)
  have h9 : q 9 = 6 := by
    simpa [Nat.reduceSub, h1, h2, h3, h4, h5, h6, h7, h8] using rec 9 (by decide)
  intro n hn hsmall
  interval_cases n <;> norm_num [h1, h2, h3, h4, h5, h6, h7, h8, h9]

-- At the second recursive argument j = n - q(n-2), its predecessor
-- j-1 contributes to q(n-1). Thus a one-sided bound at j is enough to
-- prove safety *before* using either safe-prefix hypothesis at n.
private theorem next_safe {q : ℕ → ℕ}
    (rec : ∀ n : ℕ, 2 < n → q n =
      if 0 < q (n-1) ∧ q (n-1) < n ∧ 0 < q (n-2) ∧ q (n-2) < n then
        q (n - q (n-1)) + q (n - q (n-2)) else 0)
    {n : ℕ} (hn : 10 ≤ n)
    (ih : ∀ j, j < n → 0 < j → 0 < q j ∧ q j ≤ j ∧ 3*q j ≤ 2*j+1 ∧
      (5 ≤ j → 3*q j ≤ j + 2*q (j-1))) :
    0 < q n ∧ q n ≤ n ∧ 3*q n + 2*(q (n-1) + q (n-2)) ≤ 4*n + 2 := by
  have ha := ih (n-1) (by omega) (by omega)
  have hb := ih (n-2) (by omega) (by omega)
  have hc := ih (n-3) (by omega) (by omega)
  have hprev := rec (n-1) (by omega)
  rw [show n-1-1 = n-2 by omega, show n-1-2 = n-3 by omega,
    if_pos (by omega)] at hprev
  have hlink : q (n - q (n-2) - 1) ≤ q (n-1) := by
    rw [show n - q (n-2) - 1 = n-1 - q (n-2) by omega, hprev]
    exact Nat.le_add_right _ _
  have hnow := rec n (by omega)
  rw [if_pos (by omega)] at hnow
  have hleft := ih (n - q (n-1)) (by omega) (by omega)
  have hright := ih (n - q (n-2)) (by omega) (by omega)
  have hjump := hright.2.2.2 (by omega)
  omega

-- A rise following a rise. Only small predecessor sums matter.
def H1 : Prop :=
  ∀ q : ℕ → ℕ, q 1 = 1 → q 2 = 1 →
    (∀ n : ℕ, 2 < n → q n =
      if 0 < q (n-1) ∧ q (n-1) < n ∧ 0 < q (n-2) ∧ q (n-2) < n then
        q (n - q (n-1)) + q (n - q (n-2)) else 0) →
    ∀ n, 10 ≤ n → (∀ j, 0 < j → j ≤ n → 0 < q j ∧ q j ≤ j) →
      q (n-2) < q (n-1) → q (n-1) < q n → q (n-1) + q (n-2) ≤ n →
      3*q n ≤ n + q (n-1) + q (n-2)

-- A rise from a low local minimum, allowing a plateau on the left.
def H2 : Prop :=
  ∀ q : ℕ → ℕ, q 1 = 1 → q 2 = 1 →
    (∀ n : ℕ, 2 < n → q n =
      if 0 < q (n-1) ∧ q (n-1) < n ∧ 0 < q (n-2) ∧ q (n-2) < n then
        q (n - q (n-1)) + q (n - q (n-2)) else 0) →
    ∀ n, 10 ≤ n → (∀ j, 0 < j → j ≤ n → 0 < q j ∧ q j ≤ j) →
      q (n-1) ≤ q (n-2) → q (n-1) < q n → 2*q (n-1) ≤ n →
      3*q n ≤ n + 2*q (n-1)

theorem main : H1 → H2 → OMA.R_Erdos422_erdos_422_variants_well_defined_R1_H2_R1.H2 := by
  intro rise rebound q h1 h2 rec
  have band (n : ℕ) : 0 < n → 0 < q n ∧ q n ≤ n ∧ 3*q n ≤ 2*n+1 ∧
      (5 ≤ n → 3*q n ≤ n + 2*q (n-1)) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases he : n < 10
      · exact initial_band ⟨h1, h2, rec⟩ n hn he
      have late : 10 ≤ n := by omega
      obtain ⟨hpos, hle, hsum⟩ := next_safe rec late ih
      have safe : ∀ j, 0 < j → j ≤ n → 0 < q j ∧ q j ≤ j := by
        intro j hj hjn
        rcases lt_or_eq_of_le hjn with hlt | rfl
        · exact ⟨(ih j hlt hj).1, (ih j hlt hj).2.1⟩
        · exact ⟨hpos, hle⟩
      have hprev := ih (n-1) (by omega) (by omega)
      refine ⟨hpos, hle, ?_⟩
      by_cases up : q (n-1) < q n
      · rcases lt_or_ge (q (n-2)) (q (n-1)) with h | h
        · by_cases small : q (n-1) + q (n-2) ≤ n
          · have hu := rise q h1 h2 rec n late safe h up small
            omega
          · omega
        · by_cases small : 2*q (n-1) ≤ n
          · have hu := rebound q h1 h2 rec n late safe h up small
            omega
          · omega
      · omega
  intro n hn
  exact (band n (by omega)).2.1

end OMA.R_Erdos422_erdos_422_variants_well_defined_R1_H2_R1_H2_R1
