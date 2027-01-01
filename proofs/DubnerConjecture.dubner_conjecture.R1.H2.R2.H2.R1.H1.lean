import OMAReductions.R_DubnerConjecture_dubner_conjecture_R1_H2_R2_H2_R1

-- Step DubnerConjecture.dubner_conjecture.R1.H2.R2.H2.R1.H1
-- Credit: @Cameron-Lyons
-- Source: Harvey Dubner, Twin Prime Conjectures, Conjecture 4a
-- https://oeis.org/A007534/a007534.pdf

/- Each row gives the lower member p of a twin-prime pair. Set q = 2m - p
and check that p, p+2, q and q+2 are all prime. The three choices of
sum cover every even number from 29998 through 31004. -/

open DubnerConjecture

/-- Every possible proper factor up to the square root divides 180!. -/
private abbrev passes (n : ℕ) : Prop :=
  2 ≤ n ∧ n < 180 * 180 ∧ Nat.gcd n (Nat.factorial 180) = 1

private theorem prime_of_passes {n : ℕ} (h : passes n) : n.Prime := by
  obtain ⟨hn, hb, hg⟩ := h
  refine Nat.prime_def_le_sqrt.mpr ⟨hn, ?_⟩
  intro d hd hroot hdvd
  have hlt := Nat.sqrt_lt.mpr hb
  have common : d ∣ Nat.gcd n (Nat.factorial 180) :=
    Nat.dvd_gcd hdvd (Nat.dvd_factorial (by omega) (by omega))
  rw [hg] at common
  have := Nat.le_of_dvd (by decide : 0 < 1) common
  omega

private def checkPairs : ℕ → List ℕ → Bool
  | _, [] => true
  | m, p :: ps =>
    decide (p ≤ 2 * m ∧ passes p ∧ passes (p + 2) ∧
      passes (2 * m - p) ∧ passes (2 * m - p + 2)) && checkPairs (m + 3) ps

private theorem twins {p : ℕ} (h : p.Prime) (h' : (p + 2).Prime) :
    IsTwinPrime p ∧ IsTwinPrime (p + 2) :=
  ⟨⟨h, Or.inr h'⟩, ⟨h', Or.inl (by simpa using h)⟩⟩

private theorem coverage (m : ℕ) (ps : List ℕ) (valid : checkPairs m ps = true)
    (k : ℕ) (lo : m ≤ k) (hi : k < m + 3 * ps.length) :
    ∃ p q : ℕ, IsTwinPrime p ∧ IsTwinPrime q ∧ p + q = k + k := by
  induction ps generalizing m with
  | nil => simp at hi; omega
  | cons p ps ih =>
    simp only [checkPairs, Bool.and_eq_true, decide_eq_true_eq] at valid
    obtain ⟨⟨hp, h₁, h₂, h₃, h₄⟩, rest⟩ := valid
    by_cases hk : k < m + 3
    · obtain ⟨p₀, p₂⟩ := twins (prime_of_passes h₁) (prime_of_passes h₂)
      obtain ⟨q₀, q₂⟩ := twins (prime_of_passes h₃) (prime_of_passes h₄)
      rcases (show k = m ∨ k = m + 1 ∨ k = m + 2 by omega) with h | h | h
      · exact ⟨_, _, p₀, q₀, by omega⟩
      · exact ⟨_, _, p₂, q₀, by omega⟩
      · exact ⟨_, _, p₂, q₂, by omega⟩
    · simp only [List.length_cons] at hi
      exact ih (m + 3) rest (by omega) (by omega)

private def starts : List ℕ :=
  [13931, 14867, 12821, 13877, 10271, 14447, 14387, 13901, 13217, 13691, 14321, 13997,
   14009, 14009, 13721, 14447, 14447, 11969, 13877, 12821, 14387, 14387, 14549, 14867,
   14081, 14081, 14867, 13931, 13337, 14591, 14447, 14447, 14549, 14867, 14561, 14627,
   13007, 14081, 14867, 14591, 14591, 13217, 11939, 11969, 13901, 14627, 15137, 14549,
   14549, 13931, 14561, 12917, 14081, 13337, 13691, 14591, 14447, 13709, 10457, 13721,
   14627, 14627, 14009, 13397, 14321, 14321, 13007, 13709, 15137, 13721, 14447, 13217,
   11351, 14549, 14081, 14867, 14387, 14321, 15137, 12161, 14591, 11057, 11969, 15137,
   12821, 14867, 14867, 13691, 14387, 13901, 15269, 13337, 14321, 15269, 13931, 13877,
   15287, 13931, 14447, 13901, 15269, 13217, 14549, 15287, 14561, 15269, 14447, 14009,
   15287, 14591, 15329, 13007, 13691, 14447, 14321, 15329, 14627, 14561, 13877, 14081,
   15359, 13337, 14591, 13757, 12821, 14561, 14867, 13931, 14627, 14081, 15137, 15137,
   14561, 13217, 13901, 14447, 14627, 14591, 13997, 13931, 14009, 13007, 15269, 14627,
   12821, 15287, 15137, 13901, 13679, 11351, 13997, 13877, 15329, 15269, 14561, 15287,
   14867, 15359, 13757, 14591, 13931, 13757, 15329, 15329, 14081, 14627, 13337, 15359]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem checked : checkPairs 14999 starts = true ∧ starts.length = 168 := by
  decide +kernel

theorem OMA.solution : OMA.R_DubnerConjecture_dubner_conjecture_R1_H2_R2_H2_R1.H1 := by
  rintro n hlo hhi ⟨k, rfl⟩ _
  obtain ⟨valid, count⟩ := checked
  exact coverage 14999 starts valid k (by omega) (by omega)
