import OMAStatements.S_oeis_a226857

open Nat

open OMA.S_oeis_a226857

namespace A226857

-- Adapted from the accepted proof in PR #36410. Share the shift identities
-- and use the value itself as its index throughout the initial segment.
lemma shifts (u : ℕ) :
    fib (u + 2) = fib u + fib (u + 1) ∧
    fib (u + 3) = fib (u + 1) + fib (u + 2) ∧
    fib (u + 4) = fib (u + 2) + fib (u + 3) ∧
    fib (u + 5) = fib (u + 3) + fib (u + 4) :=
  ⟨fib_add_two, fib_add_two, fib_add_two, fib_add_two⟩

-- Vajda identity with n = 4: F(a+4) F(b+4) = 3 F(a+b+4) + F(a) F(b).
theorem vajda (a b : ℕ) :
    fib (a + 4) * fib (b + 4) = 3 * fib (a + b + 4) + fib a * fib b := by
  have h : fib (a + b + 4) =
      fib (a + 2) * fib (b + 1) + fib (a + 3) * fib (b + 2) := by
    convert fib_add (a + 2) (b + 1) using 2
    ring
  obtain ⟨e2a,e3a,e4a,_⟩ := shifts a
  obtain ⟨e2b,e3b,e4b,_⟩ := shifts b
  rw [h, e4a, e4b, e3a, e3b, e2a, e2b]
  ring

-- No sum of two Fibonacci numbers lies strictly between F(u+4)+F(u) and F(u+4)+F(u+1).
theorem gap (u a b N : ℕ) (hba : b ≤ a)
    (hlo : fib (u + 4) + fib u < N) (hhi : N < fib (u + 4) + fib (u + 1)) :
    fib a + fib b ≠ N := by
  intro hN
  obtain ⟨f2,f3,f4,f5⟩ := shifts u
  rcases lt_or_ge a (u + 4) with ha | ha
  · rcases lt_or_ge b (u + 3) with hb | hb
    · have m1 := fib_mono (show a ≤ u + 3 by omega)
      have m2 := fib_mono (show b ≤ u + 2 by omega)
      omega
    · have ea : a = u + 3 := by omega
      have eb : b = u + 3 := by omega
      rw [ea, eb] at hN
      omega
  · rcases lt_or_ge a (u + 5) with ha' | ha'
    · have ea : a = u + 4 := by omega
      rw [ea] at hN
      rcases lt_or_ge b (u + 1) with hb | hb
      · have m1 := fib_mono (show b ≤ u by omega)
        omega
      · have m1 := fib_mono hb
        omega
    · have m1 := fib_mono ha'
      omega

theorem notsum (i j a b : ℕ) (hi : 5 ≤ i) (hj : 5 ≤ j) :
    fib i * fib j ≠ fib a + fib b := by
  obtain ⟨p, rfl⟩ : ∃ p, i = p + 4 := ⟨i - 4, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, j = q + 4 := ⟨j - 4, by omega⟩
  have hv := vajda p q
  have pos (i j : ℕ) (hi : 0 < i) (hj : 0 < j) := mul_pos (fib_pos.mpr hi) (fib_pos.mpr hj)
  have hpq := pos p q (by omega) (by omega)
  have hpq1 := pos (p+1) (q+1) (by omega) (by omega)
  have hadd := fib_add p q
  obtain ⟨g2,g3,g4,g5⟩ := shifts (p + q)
  have g6 : fib (p + q + 2 + 4) = fib (p + q + 4) + fib (p + q + 5) :=
    fib_add_two
  have g7 : fib (p + q + 2 + 1) = fib (p + q + 3) := rfl
  wlog h : b ≤ a generalizing a b
  · rw [add_comm (fib a)]; exact this b a (by omega)
  exact Ne.symm (gap (p + q + 2) a b _ h (by omega) (by omega))

theorem three (k : ℕ) : ∃ x y : ℕ, fib x + fib y = 3 * fib k := by
  match k with
  | 0 => exact ⟨0, 0, by simp⟩
  | 1 => exact ⟨4, 0, by decide⟩
  | r + 2 =>
    refine ⟨r + 4, r, ?_⟩
    obtain ⟨e2,e3,e4,_⟩ := shifts r
    omega

theorem classify (m : ℕ) :
    good m ↔ ∃ k, m = fib k ∨ m = 2 * fib k ∨ m = 3 * fib k := by
  have index (P : ℕ → ℕ → ℕ) :
      (∃ a b, isFib a ∧ isFib b ∧ P a b = m) ↔ ∃ i j, P (fib i) (fib j) = m := by
    constructor
    · rintro ⟨_, _, ⟨i, rfl⟩, ⟨j, rfl⟩, h⟩
      exact ⟨i,j,h⟩
    · rintro ⟨i,j,h⟩
      exact ⟨_,_,⟨i,rfl⟩,⟨j,rfl⟩,h⟩
  rw [good, index (· + ·), index (· * ·)]
  clear index
  constructor
  · rintro ⟨⟨a,b,hab⟩, ⟨i,j,rfl⟩⟩
    wlog hij : i ≤ j generalizing i j
    · rw [mul_comm]; apply this <;> first | omega | simpa [mul_comm] using hab
    have hi : i < 5 := by
      by_contra! h
      exact notsum i j a b h (by omega) hab.symm
    interval_cases i
    · exact ⟨0, by simp⟩
    all_goals exact ⟨j, by norm_num [fib]⟩
  · rintro ⟨k,rfl | rfl | rfl⟩
    · exact ⟨⟨k,0, by simp⟩,⟨k,1, by simp⟩⟩
    · exact ⟨⟨k,k, by ring⟩,⟨3,k,rfl⟩⟩
    · exact ⟨three k, ⟨4,k,rfl⟩⟩

-- The explicit enumeration (0-based index).
def f (k : ℕ) : ℕ :=
  if k < 6 then k
  else if k % 3 = 0 then 2 * fib (k / 3 + 2)
  else if k % 3 = 1 then fib (k / 3 + 4)
  else 3 * fib (k / 3 + 2)

theorem f0 (m : ℕ) (hm : 2 ≤ m) : f (3 * m) = 2 * fib (m + 2) := by
  simp (disch := omega) [f, if_neg]

theorem f1 (m : ℕ) (hm : 2 ≤ m) : f (3 * m + 1) = fib (m + 4) := by
  simp (disch := omega) only [f, if_neg, if_pos, show (3 * m + 1) / 3 = m by omega]

theorem f2 (m : ℕ) (hm : 2 ≤ m) : f (3 * m + 2) = 3 * fib (m + 2) := by
  simp (disch := omega) only [f, if_neg, show (3 * m + 2) / 3 = m by omega]

theorem f_mono : StrictMono f := by
  apply strictMono_nat_of_lt_succ
  intro k
  rcases lt_or_ge k 6 with hk | hk
  · interval_cases k <;> decide +kernel
  · obtain ⟨m, hm, h | h | h⟩ : ∃ m, 2 ≤ m ∧ (k = 3 * m ∨ k = 3 * m + 1 ∨ k = 3 * m + 2) :=
      ⟨k / 3, by omega, by omega⟩
    all_goals
      obtain ⟨e2,e3,e4,_⟩ := shifts m
      have l1 : fib m < fib (m + 1) := fib_lt_fib_succ hm
      have l0 : 0 < fib m := Nat.fib_pos.mpr (by omega)
    · rw [h, f0 m hm, f1 m hm]
      omega
    · rw [h, f1 m hm, show 3 * m + 1 + 1 = 3 * m + 2 by ring, f2 m hm]
      omega
    · have h3 : f (3 * (m + 1)) = 2 * fib (m + 3) := f0 (m + 1) (by omega)
      rw [h, f2 m hm, show 3 * m + 2 + 1 = 3 * (m + 1) by ring, h3]
      omega

theorem f_good (k : ℕ) : good (f k) := by
  rw [classify, f]
  split
  · refine ⟨[0,1,3,4,3,5][k]!, ?_⟩
    interval_cases k <;> decide
  split_ifs
  · exact ⟨_, Or.inr (Or.inl rfl)⟩
  · exact ⟨_, Or.inl rfl⟩
  · exact ⟨_, Or.inr (Or.inr rfl)⟩

theorem f_surj (v : ℕ) (hv : good v) : ∃ k, f k = v := by
  obtain ⟨n, hn | hn | hn⟩ := (classify v).mp hv
  · rcases lt_or_ge n 6 with h6 | h6
    · refine ⟨v, ?_⟩
      rw [hn]
      interval_cases n <;> decide +kernel
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      exact ⟨3 * m + 1, by rw [hn, f1 m (by omega)]⟩
  · rcases lt_or_ge n 4 with h4 | h4
    · refine ⟨v, ?_⟩
      rw [hn]
      interval_cases n <;> decide +kernel
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      exact ⟨3 * m, by rw [hn, f0 m (by omega)]⟩
  · rcases lt_or_ge n 4 with h4 | h4
    · refine ⟨v, ?_⟩
      rw [hn]
      interval_cases n <;> decide +kernel
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      exact ⟨3 * m + 2, by rw [hn, f2 m (by omega)]⟩

theorem nth_eq : nth good = f := by
  have hi : (Set.ofPred good).Infinite := Set.infinite_of_injective_forall_mem f_mono.injective f_good
  apply (StrictMono.range_inj (nth_strictMono hi) f_mono).mp
  rw [range_nth_of_infinite hi]
  exact Set.ext fun v => ⟨f_surj v, by rintro ⟨k, rfl⟩; exact f_good k⟩

theorem f_rec (K : ℕ) (hK : 12 ≤ K) :
    f K = f (K - 3) + f (K - 6) := by
  -- Subtracting 3 and 6 preserves the branch and lowers the Fibonacci index.
  simp (disch := omega) only [f, if_neg,
    show (K - 3) % 3 = K % 3 by omega, show (K - 6) % 3 = K % 3 by omega,
    show K / 3 = (K - 6) / 3 + 2 by omega, show (K - 3) / 3 = (K - 6) / 3 + 1 by omega]
  split_ifs <;> rw [fib_add_two] <;> ring

end A226857

open A226857

theorem OMA.solution : type_of% @OMA.S_oeis_a226857.main := by
  intro n hn
  unfold term
  rw [nth_eq, f_rec (n - 1) (by omega),
    show n - 1 - 3 = n - 3 - 1 by omega, show n - 1 - 6 = n - 6 - 1 by omega]
