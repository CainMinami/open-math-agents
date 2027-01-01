import OMAStatements.S_oeis_a365440_c2

-- Credit: @kent234535 (first proof in PR #426951)
-- Credit: @csp233 (shorter proof)
-- Source: https://oeis.org/A365440

/-!
The first difference of the two-length indicator gives the row, including
the cancellation at k = 1. Conversely, the unit jump at length 1 fixes the
constant of integration. The opposite-parity factorization of 2n then
forces the complementary factor to be prime. Unbounded primes give the
last clause, and enumerating the inclusion in the triangle gives the second.
-/

open OMA.S_oeis_a365440_c2

namespace ColumnProof

/-- The jump sequence before taking its consecutive differences. -/
private def mark (k d : ℕ) : ℤ := if d = 1 ∨ d = 2^k then 1 else 0

private lemma delta {k : ℕ} (hk : 0 < k) (i : ℕ) :
    (patternRow k)[i]?.getD 0 = mark k (i+1) - mark k (i+2) := by
  by_cases h : k = 1
  · subst k
    match i with
    | 0 | 1 => norm_num [patternRow, mark]
    | i+2 => simp [patternRow, mark, show i+2+1 ≠ 2 by omega]
  have : 2^2 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
  rw [patternRow, if_neg h, List.singleton_append, List.cons_append]
  cases i with
  | zero => simp [mark, show 2 ≠ 2^k by omega]
  | succ i =>
    simp only [List.getElem?_cons_succ, List.getElem?_append, List.length_replicate,
      List.getElem?_replicate, mark]
    rcases e : i - (2^k - 3) with _ | (_ | j)
    all_goals simp; split_ifs <;> first | omega | simp_all

/-- A proper odd divisor at most the square root would give a third length. -/
private lemma arith {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    n ∈ column k ↔ ∀ d : ℕ, 0 < d → (consecutive n d ↔ d = 1 ∨ d = 2^k) := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [column, Set.mem_setOf_eq, Nat.succ_sub_one, pow_succ']
    have w : 0 < 2^k := by positivity
    constructor
    · rintro ⟨p, hp, rfl, u, -⟩ d hd
      have v : 2*2^k < p := by nlinarith
      have a (i : ℕ) (o : i % 2 = 1) (e : i ∣ 2*(2^k*p)) : i = 1 ∨ i = p := by
        rw [← mul_assoc, ← pow_succ'] at e
        exact (Nat.dvd_prime hp).mp (((Nat.coprime_two_right.mpr
          (Nat.odd_iff.mpr o)).pow_right _).dvd_of_dvd_mul_left e)
      constructor
      · rintro ⟨q, l, b, e⟩
        by_cases y : d % 2 = 1
        · rcases a d y ⟨q, e⟩ with h | rfl
          · exact .inl h
          · nlinarith
        · rcases a q (by omega) ⟨d, e.trans (mul_comm _ _)⟩ with h | rfl
          · omega
          · right; nlinarith
      · rintro (rfl | rfl)
        · exact ⟨2*(2^k*p), by omega, by omega, by simp⟩
        · have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
          exact ⟨p, v, by omega, (mul_assoc _ _ _).symm⟩
    · intro h
      obtain ⟨p, u, o, e⟩ := (h _ (show 0 < 2*2^k by omega)).mpr (.inr rfl)
      refine ⟨p, ?_, by linarith, by nlinarith, by nlinarith⟩
      refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
      rintro d hd l ⟨b, rfl⟩
      have t := Nat.le_sqrt.mp l
      have y : d % 2 = 1 := Nat.odd_iff.mp (Nat.odd_mul.mp
        (Nat.odd_iff.mpr (show d*b % 2 = 1 by omega))).1
      have r : d ≤ b := by nlinarith
      have := (h d (by omega)).mp ⟨2*(2^k*b), by nlinarith, by omega, by rw [e]; ring⟩
      omega

end ColumnProof

open ColumnProof in
theorem OMA.solution : type_of% @OMA.S_oeis_a365440_c2.main := by
  classical
  have inf (k : ℕ) (hk : 0 < k) : (column k).Infinite := by
    intro h
    obtain ⟨m, hm⟩ := h.bddAbove
    obtain ⟨p, l, pr⟩ := Nat.exists_infinite_primes (m+2^k+1)
    obtain _ | k := k
    · omega
    rw [pow_succ'] at l
    have : 0 < 2^k := by positivity
    have u := hm (show 2^k*p ∈ column (k+1) from
      ⟨p, pr, rfl, by rw [pow_succ']; nlinarith, by nlinarith⟩)
    nlinarith [Nat.le_mul_of_pos_left p this]
  refine ⟨?_, ?_, inf⟩
  · -- Jump 1 is always present, so the differences determine every jump.
    intro k n hk hn
    rw [arith hk hn]
    have j (d : ℕ) : jump n d = mark k d ↔ (consecutive n d ↔ d = 1 ∨ d = 2^k) := by
      unfold jump mark
      split_ifs <;> simp_all
    simp_rw [← j, delta hk, entry]
    constructor
    · intro h i
      rw [h _ (by omega), h _ (by omega)]
    intro h d hd
    induction d, hd using Nat.le_induction with
    | base => exact (j _).mpr (iff_of_true ⟨2*n, by omega, by omega, by simp⟩ (.inl rfl))
    | succ i hi ih =>
      have e := h (i-1)
      rw [Nat.sub_add_cancel hi, ih, show i-1+2 = i+1 by omega] at e
      exact sub_right_inj.mp e
  -- A column embeds into the ordered enumeration of the prime triangle.
  intro k hk
  have sub : column k ⊆ triangle := by
    rintro n ⟨p, hp, rfl, lo, hi⟩
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk] at lo
    exact ⟨k-1, p, hp, by rw [Nat.sub_add_cancel hk]; exact Nat.le_of_mul_le_mul_left lo (by positivity), rfl⟩
  have h := inf k hk
  have mem (i : ℕ) := Nat.subset_range_nth (p := triangle) (sub (Nat.nth_mem_of_infinite (p := column k) h i))
  choose f hf using mem
  refine ⟨f, ?_, fun i => (hf i).symm⟩
  intro i j hij
  apply (Nat.nth_lt_nth (p := triangle) (h.mono sub)).mp
  rw [hf i, hf j]
  exact Nat.nth_strictMono (p := column k) h hij
