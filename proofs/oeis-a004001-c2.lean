import OMAStatements.S_oeis_a004001_c2

section
open OMA.S_oeis_a004001_c2

lemma bounds (n) : a n ≤ n ∧ (0 < n → 0 < a n) := (entry n).2

lemma vals : a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 1 := by simp [a, entry]

lemma recEq (m) : a (m+3) = a (a (m+2)) + a (m+3 - a (m+2)) := by
  simp [a, entry]

lemma slow : ∀ n, a n ≤ a (n+1) ∧ a (n+1) ≤ a n + 1
  | 0 | 1 | 2 => by simp [vals, recEq 0]
  | m+3 => by
    have hb := bounds (m+2)
    have h := slow (m+2)
    have s := slow (a (m+2))
    have t := slow (m+3 - a (m+2))
    have e := recEq m
    have f := recEq (m+1)
    obtain he | he := h.1.eq_or_lt
    · rw [← he, show m+4 - a (m+2) = m+3 - a (m+2) + 1 by omega] at f
      ring_nf at *
      omega
    · rw [le_antisymm h.2 he, Nat.succ_sub_succ] at f
      ring_nf at *
      omega

lemma mono : Monotone a := monotone_nat_of_le_succ fun n => (slow n).1

lemma half : ∀ n, n ≤ a n * 2
  | 0 | 1 | 2 => by simp [vals]
  | m+3 => by
    have hb := bounds (m+2)
    have x := half (a (m+2))
    have y := half (m+3 - a (m+2))
    rw [recEq]
    omega

lemma upper (p) (hp : a p * 2 = p) : ∀ n ≤ p*2, a n ≤ p
  | 0, _ | 1, _ | 2, _ => by simp [vals] <;> omega
  | m+3, _ => by
    have x := mono (upper p hp (m+2) (by omega))
    have l := half (m+2)
    have y := mono (show m+3 - a (m+2) ≤ p by omega)
    rw [recEq]
    omega

lemma onlyPowers : ∀ n ≥ 1, a n * 2 = n → IsPowTwo n
  | 1, _, he => by simp [vals] at he
  | 2, _, _ => ⟨1, le_rfl, rfl⟩
  | m+3, _, he => by
    have hb := bounds (m+2)
    have hs := mono (by omega : m+2 ≤ m+3)
    have l := half (m+2)
    have e := recEq m
    rw [show m+3 - a (m+2) = a (m+2) by omega] at e
    obtain ⟨k, _, ek⟩ := onlyPowers (a (m+2)) (by omega) (by omega)
    exact ⟨k+1, by omega, by rw [pow_succ]; omega⟩

end

theorem OMA.solution : type_of% @OMA.S_oeis_a004001_c2.main := by
  intro n hn
  refine ⟨onlyPowers n hn, ?_⟩
  clear hn
  rintro ⟨k, hk, rfl⟩
  induction k, hk using Nat.le_induction with
  | base => simp [vals]
  | succ k _ ih =>
    rw [pow_succ]
    linarith [upper _ ih _ le_rfl, half (2^k*2)]
