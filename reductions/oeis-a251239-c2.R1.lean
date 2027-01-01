import OMAStatements.S_oeis_a251239_c2

-- Credit: @thatoneguy006
-- Source: https://oeis.org/A251239 (Sudharsan Rajendiran)
-- Source: https://oeis.org/A098550 (N. J. A. Sloane on first multiples)
-- Credit: @vavo for the placement strategy and earlier blockers, notes 3421432 and 3421470.
-- Credit: @vick33 for the first-multiple strategy on the original statement.
-- Source: https://arxiv.org/abs/1501.01669 (Applegate et al.)

namespace OMA.R_oeis_a251239_c2_R1

open OMA.S_oeis_a251239_c2

/-- The short prefix covers the four exceptional primes. -/
def H1 : Prop :=
  Y 1 = 1 ∧ Y 2 = 2 ∧ Y 3 = 3 ∧ Y 9 = 5 ∧ Y 15 = 7 ∧
  ∀ i : ℕ, 1 ≤ i → i ≤ 15 → (Y i).Prime → i = 2 ∨ i = 3 ∨ i = 9 ∨ i = 15

/-- Existence and order for multiples, independently of the positions of primes. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 < p →
    4 ≤ first p ∧ p ∣ Y (first p) ∧
    ∀ q : ℕ, q.Prime → p < q → first p < first q

/-- Unfold the list recurrence into its one-based greedy rule. -/
def H3 : Prop :=
  ∀ i : ℕ, 4 ≤ i →
    0 < Y i ∧ (Y i).Coprime (Y (i - 1)) ∧ ¬ (Y i).Coprime (Y (i - 2)) ∧
    (∀ j : ℕ, 1 ≤ j → j < i → Y j ≠ Y i) ∧
    ∀ m : ℕ, 0 < m → m < Y i → m.Coprime (Y (i - 1)) → ¬ m.Coprime (Y (i - 2)) →
      ∃ j : ℕ, 1 ≤ j ∧ j < i ∧ Y j = m

/-- The remaining coverage problem. For each small competitor the two gcd
tests must have held together at some earlier choice reaching its size.
This condition uses only the prefix ending one place after the first hit. -/
def H4 : Prop :=
  ∀ p : ℕ, p.Prime → 7 < p → ∀ x : ℕ, 3 < x → x < p →
    x.Coprime (Y (first p + 1)) → ¬ x.Coprime (Y (first p)) →
    ∃ j : ℕ, 4 ≤ j ∧ j ≤ first p ∧ x ≤ Y j ∧
      x.Coprime (Y (j - 1)) ∧ ¬ x.Coprime (Y (j - 2))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a251239_c2.main := by
  intro seed multiples greedy cover
  obtain ⟨y1, y2, y3, y5, y7, front⟩ := seed
  have unique (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (h : Y i = Y j) : i = j := by
    by_cases hi4 : 4 ≤ i
    · rcases lt_trichotomy i j with hij | hij | hij
      · exact ((greedy j (by omega)).2.2.2.1 i hi hij h).elim
      · exact hij
      · exact ((greedy i hi4).2.2.2.1 j hj hij h.symm).elim
    by_cases hj4 : 4 ≤ j
    · exact ((greedy j hj4).2.2.2.1 i hi (by omega) h).elim
    interval_cases i <;> interval_cases j <;> omega
  have placement (p : ℕ) (hp : p.Prime) (hl : 7 < p) : Y (first p + 2) = p := by
    obtain ⟨hn, hd, -⟩ := multiples p hp hl
    obtain ⟨hpos, hc, hb, fresh, least⟩ := greedy (first p + 2) (by omega)
    simp only [Nat.add_sub_cancel, show first p + 2 - 1 = first p + 1 by omega] at hc hb least
    apply le_antisymm
    · by_contra! h
      have adj := (greedy (first p + 1) (by omega)).2.1
      rw [Nat.add_sub_cancel] at adj
      obtain ⟨j, hj, hj', hy⟩ := least p hp.pos h (adj.symm.coprime_dvd_left hd)
        (hp.dvd_iff_not_coprime.mp hd)
      have hj4 : 4 ≤ j := by
        by_contra! ht
        interval_cases j <;> omega
      have prev : p ∣ Y (j - 2) := hp.dvd_iff_not_coprime.mpr (by
        have := (greedy j hj4).2.2.1
        rwa [hy] at this)
      have : first p ≤ j - 2 := Nat.sInf_le
        (s := {i : ℕ | 1 ≤ i ∧ p ∣ Y i}) ⟨by omega, prev⟩
      omega
    · by_contra! h
      have hx : 3 < Y (first p + 2) := by
        have := fresh 1 (by decide) (by omega)
        have h2 := fresh 2 (by decide) (by omega)
        have h3 := fresh 3 (by decide) (by omega)
        omega
      obtain ⟨j, hj, hj', hle, hc', hb'⟩ := cover p hp hl _ hx h hc hb
      rcases hle.eq_or_lt with he | ht
      · exact fresh j (by omega) (by omega) he.symm
      obtain ⟨k, hk, hk', hy⟩ := (greedy j hj).2.2.2.2 _ hpos ht hc' hb'
      exact fresh k hk (by omega) hy
  have large (i : ℕ) (hi : 1 ≤ i) (hp : (Y i).Prime) (h : 7 < Y i) :
      15 < i ∧ i = first (Y i) + 2 := by
    refine ⟨?_, unique i _ hi (by omega) (placement _ hp h).symm⟩
    by_contra! h'
    rcases front i hi h' hp with rfl | rfl | rfl | rfl <;> omega
  have small (i : ℕ) (hi : 1 ≤ i) (hp : (Y i).Prime) (h : Y i ≤ 7) :
      (i = 2 ∧ Y i = 2) ∨ (i = 3 ∧ Y i = 3) ∨
      (i = 9 ∧ Y i = 5) ∨ (i = 15 ∧ Y i = 7) := by
    have vals : Y i = 2 ∨ Y i = 3 ∨ Y i = 5 ∨ Y i = 7 := by
      generalize Y i = m at hp h ⊢
      interval_cases m <;> first | omega | norm_num at hp
    rcases vals with e | e | e | e
    · exact .inl ⟨unique i 2 hi (by decide) (e.trans y2.symm), e⟩
    · exact .inr (.inl ⟨unique i 3 hi (by decide) (e.trans y3.symm), e⟩)
    · exact .inr (.inr (.inl ⟨unique i 9 hi (by decide) (e.trans y5.symm), e⟩))
    · exact .inr (.inr (.inr ⟨unique i 15 hi (by decide) (e.trans y7.symm), e⟩))
  constructor
  · intro i j hi hj hp hq hlt
    by_cases smalli : Y i ≤ 7
    · have u := small i hi hp smalli
      by_cases smallj : Y j ≤ 7
      · have v := small j hj hq smallj
        omega
      · have := large j hj hq (by omega)
        omega
    have ei := large i hi hp (by omega)
    have ej := large j hj hq (by omega)
    have hf := (multiples _ hp (by omega)).2.2 _ hq hlt
    omega
  · intro n hn
    let p := Nat.nth Nat.Prime (n - 1)
    have hp : p.Prime := Nat.prime_nth_prime _
    have hl : 7 < p := by
      rw [← Nat.nth_prime_three_eq_seven]
      exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (show 3 < n - 1 by omega)
    have h := placement p hp hl
    exact ⟨h, fun i hi e => unique i (first p + 2) hi (by omega) (e.trans h.symm)⟩

end OMA.R_oeis_a251239_c2_R1
