import OMAStatements.S_oeis_a004001_c2

open OMA.S_oeis_a004001_c2
namespace Conway

lemma bounds (n : ℕ) : a n ≤ n ∧ (0 < n → 0 < a n) := (entry n).property

lemma one : a 1 = 1 := by unfold a; rw [entry]
lemma two : a 2 = 1 := by unfold a; rw [entry]

lemma recEq (n : ℕ) (h : 3 ≤ n) :
    a n = a (a (n-1)) + a (n - a (n-1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  unfold a
  rw [entry]
  rfl

lemma slow (n : ℕ) (hn : 1 ≤ n) :
    a n ≤ a (n+1) ∧ a (n+1) ≤ a n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 2
    · interval_cases n
      · simp [one, two]
      · norm_num [recEq 3 (by decide), one, two]
    have hb := bounds (n-1)
    have hs := ih (n-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel hn] at hs
    have e := recEq n (by omega)
    rw [recEq (n+1) (by omega), Nat.add_sub_cancel]
    rcases show a n = a (n-1) ∨ a n = a (n-1)+1 by omega with he | he
    · have t := ih (n - a (n-1)) (by omega) (by omega)
      rw [he, show n+1-a (n-1) = n-a (n-1)+1 by omega]
      omega
    · have t := ih (a (n-1)) (by omega) (by omega)
      rw [he, Nat.add_sub_add_right]
      omega

lemma half (n : ℕ) (hn : 1 ≤ n) : n ≤ a n * 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 2
    · interval_cases n <;> simp [one, two]
    have hb := bounds (n-1)
    have x := ih (a (n-1)) (by omega) (by omega)
    have y := ih (n-a (n-1)) (by omega) (by omega)
    rw [recEq n (by omega)]
    omega

lemma mono {i j : ℕ} (hi : 1 ≤ i) (h : i ≤ j) : a i ≤ a j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact ih.trans (slow j (by omega)).1

lemma upper (p : ℕ) (hp : a p * 2 = p) (n : ℕ) (hn : 1 ≤ n)
    (hle : n ≤ p*2) : a n ≤ p := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 2
    · interval_cases n <;> simp only [one, two] <;> omega
    have hb := bounds (n-1)
    have u := ih (n-1) (by omega) (by omega) (by omega)
    have l := half (n-1) (by omega)
    have x := mono (i := a (n-1)) (by omega) u
    have y := mono (i := n-a (n-1)) (j := p) (by omega) (by omega)
    rw [recEq n (by omega)]
    omega

lemma powers (k : ℕ) (hk : 1 ≤ k) : a (2^k) * 2 = 2^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [two]
  | succ k hk ih =>
    rw [pow_succ]
    have hp : 0 < (2:ℕ)^k := by positivity
    have h : 1 ≤ (2:ℕ)^k * 2 := by omega
    have u := upper _ ih _ h le_rfl
    have l := half _ h
    omega

lemma onlyPowers (n : ℕ) (hn : 1 ≤ n) (he : a n * 2 = n) : IsPowTwo n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 2
    · have : n = 2 := by omega
      exact ⟨1, le_rfl, by omega⟩
    have hb := bounds (n-1)
    have hs := (slow (n-1) (by omega)).1
    rw [Nat.sub_add_cancel hn] at hs
    have l := half (n-1) (by omega)
    have e := recEq n (by omega)
    rw [show n-a (n-1) = a (n-1) by omega] at e
    obtain ⟨k, hk, ek⟩ := ih (a (n-1)) (by omega) (by omega) (by omega)
    exact ⟨k+1, by omega, by rw [pow_succ, ← ek]; omega⟩

end Conway

theorem OMA.solution : type_of% @OMA.S_oeis_a004001_c2.main := by
  intro n hn
  refine ⟨Conway.onlyPowers n hn, ?_⟩
  rintro ⟨k, hk, rfl⟩
  exact Conway.powers k hk
