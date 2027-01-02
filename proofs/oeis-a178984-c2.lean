import OMAStatements.S_oeis_a178984_c2

-- Problem: oeis-a178984-c2
-- Upstream: open-math-agents statements/oeis-a178984-c2.lean (declaration OMA.S_oeis_a178984_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
1. Assuming `binaryGoldbach`, for `n ≥ 3`, `primeAt n + 1` is an even integer `> 2`, so some prime
   `p₀ < primeAt n` has `(primeAt n + 1 - p₀).Prime`; strict monotonicity of `Nat.nth Nat.Prime`
   places `p₀` at an index `< n - 1`, so `search n (n - 1)` returns the least element of `candidates n`.
2. Using the composite interval `[B! + 2, B! + B]` and taking the least prime `P ≥ B! + 2` gives
   arbitrarily large indices `n` with `search n k = none`.
-/

namespace OMA.P1

open OMA.S_oeis_a178984_c2

private lemma nth_prime_strictMono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma prime_nth_prime (k : ℕ) : (Nat.nth Nat.Prime k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k

private lemma search_eq_none_iff (n k : ℕ) :
    search n k = none ↔ ∀ j < k, ¬ (primeAt n + 1 - Nat.nth Nat.Prime j).Prime := by
  induction k with
  | zero => simp [search]
  | succ k ih =>
    simp only [search]
    cases hs : search n k with
    | some p =>
      simp only [reduceCtorEq, false_iff, not_forall, Classical.not_not]
      have hnot : ¬ ∀ j < k, ¬ (primeAt n + 1 - Nat.nth Nat.Prime j).Prime := by
        rw [← ih, hs]; simp
      push Not at hnot
      rcases hnot with ⟨j, hjk, hj⟩
      exact ⟨j, by omega, hj⟩
    | none =>
      have hall := ih.mp hs
      by_cases hqk : (primeAt n + 1 - Nat.nth Nat.Prime k).Prime
      · simp only [hqk, ↓reduceIte, reduceCtorEq, false_iff, not_forall, Classical.not_not]
        exact ⟨k, by omega, hqk⟩
      · simp only [hqk, ↓reduceIte, true_iff]
        intro j hjk
        by_cases hjeq : j = k
        · subst hjeq; exact hqk
        · exact hall j (by omega)

private lemma search_some_spec {n k p : ℕ} (hs : search n k = some p) :
    ∃ j < k, p = Nat.nth Nat.Prime j ∧
      (primeAt n + 1 - p).Prime ∧
      ∀ i < j, ¬ (primeAt n + 1 - Nat.nth Nat.Prime i).Prime := by
  induction k with
  | zero => simp [search] at hs
  | succ k ih =>
    simp only [search] at hs
    cases hsk : search n k with
    | some p' =>
      rw [hsk] at hs
      injection hs with hpp
      subst hpp
      rcases ih hsk with ⟨j, hjk, rfl, hpr, hprev⟩
      exact ⟨j, by omega, rfl, hpr, hprev⟩
    | none =>
      rw [hsk] at hs
      dsimp only at hs
      by_cases hqk : (primeAt n + 1 - Nat.nth Nat.Prime k).Prime
      · rw [if_pos hqk] at hs
        injection hs with hqp
        subst hqp
        exact ⟨k, by omega, rfl, hqk, (search_eq_none_iff n k).mp hsk⟩
      · rw [if_neg hqk] at hs
        simp at hs

private lemma part1 (hBG : binaryGoldbach) (n : ℕ) (hn : 3 ≤ n) :
    ∃ p, search n (n - 1) = some p ∧ IsLeast (candidates n) p := by
  -- primeAt n ≥ 5 is an odd prime
  have h0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
  have h_gt2 : 2 < primeAt n := by
    unfold primeAt
    rw [← h0]
    exact nth_prime_strictMono (by omega)
  have h_pr : (primeAt n).Prime := prime_nth_prime (n - 1)
  have h_odd : Odd (primeAt n) := h_pr.odd_of_ne_two (by omega)
  have h_even : Even (primeAt n + 1) := by
    rcases h_odd with ⟨m, hm⟩
    exact ⟨m + 1, by omega⟩
  obtain ⟨p₀, q₀, hp₀, hq₀, hpq⟩ := hBG (primeAt n + 1) (by omega) h_even
  have hp₀_lt : p₀ < primeAt n := by
    have := hq₀.two_le
    omega
  -- p₀ is a prime, so p₀ = Nat.nth Nat.Prime j₀ for j₀ = Nat.count Nat.Prime p₀
  let j₀ := Nat.count Nat.Prime p₀
  have hj₀_eq : Nat.nth Nat.Prime j₀ = p₀ := Nat.nth_count hp₀
  have hj₀_lt : j₀ < n - 1 := by
    by_contra hge
    push Not at hge
    have hle : primeAt n ≤ p₀ := by
      unfold primeAt
      rw [← hj₀_eq]
      exact nth_prime_strictMono.monotone hge
    omega
  have hsub_pr : (primeAt n + 1 - Nat.nth Nat.Prime j₀).Prime := by
    rw [hj₀_eq]
    have : primeAt n + 1 - p₀ = q₀ := by omega
    rw [this]; exact hq₀
  have hnot_none : search n (n - 1) ≠ none := by
    intro hnone
    exact ((search_eq_none_iff n (n - 1)).mp hnone j₀ hj₀_lt) hsub_pr
  cases hs : search n (n - 1) with
  | none => exact (hnot_none hs).elim
  | some p =>
    obtain ⟨j, _, rfl, hpr_diff, hprev⟩ := search_some_spec hs
    refine ⟨Nat.nth Nat.Prime j, rfl, ?_⟩
    refine ⟨⟨prime_nth_prime j, hpr_diff⟩, ?_⟩
    rintro q ⟨hq_pr, hq_diff⟩
    by_contra hlt
    push Not at hlt
    let i := Nat.count Nat.Prime q
    have hi_eq : Nat.nth Nat.Prime i = q := Nat.nth_count hq_pr
    have hi_lt : i < j := by
      by_contra hge; push Not at hge
      have := nth_prime_strictMono.monotone hge
      rw [hi_eq] at this; omega
    rw [← hi_eq] at hq_diff
    exact hprev i hi_lt hq_diff

private lemma part2 (k N : ℕ) :
    ∃ n : ℕ, 3 ≤ n ∧ N ≤ n ∧ search n k = none := by
  let B := max (Nat.nth Nat.Prime (max N 3)) (Nat.nth Nat.Prime k + 2)
  let M := B.factorial
  have hB_ge2 : 2 ≤ B := by
    have := (prime_nth_prime k).two_le
    dsimp only [B]; omega
  have hM_pos : 0 < M := Nat.factorial_pos B
  -- Every integer in [M + 2, M + B] is composite!
  have hcomp_block : ∀ m : ℕ, M + 2 ≤ m → m ≤ M + B → ¬ m.Prime := by
    intro m hm1 hm2 hpr
    let d := m - M
    have hd2 : 2 ≤ d := by omega
    have hdB : d ≤ B := by omega
    have hd_dvd_M : d ∣ M := Nat.dvd_factorial (by omega) hdB
    have hm_eq : m = M + d := by omega
    have hd_dvd_m : d ∣ m := by rw [hm_eq]; exact dvd_add hd_dvd_M dvd_rfl
    have hd_lt_m : d < m := by omega
    rcases (Nat.dvd_prime hpr).mp hd_dvd_m with hd1 | hdm
    · omega
    · omega
  -- Pick the least prime P > M + 1
  obtain ⟨P₀, hP₀_ge, hP₀_pr⟩ := Nat.exists_infinite_primes (M + 2)
  classical
  have hexP : ∃ P, M + 2 ≤ P ∧ P.Prime := ⟨P₀, hP₀_ge, hP₀_pr⟩
  let P := Nat.find hexP
  obtain ⟨hP_ge, hP_pr⟩ := Nat.find_spec hexP
  have hP_min : ∀ m, M + 2 ≤ m → m < P → ¬ m.Prime := by
    intro m hm1 hm2 hmp
    exact Nat.find_min hexP hm2 ⟨hm1, hmp⟩
  have hP_gt_MB : M + B < P := by
    by_contra hle
    push Not at hle
    exact hcomp_block P hP_ge hle hP_pr
  -- Write P = primeAt n for n = Nat.count Nat.Prime P + 1
  let idx := Nat.count Nat.Prime P
  have hidx_eq : Nat.nth Nat.Prime idx = P := Nat.nth_count hP_pr
  let n := idx + 1
  have hprimeAt_n : primeAt n = P := by
    unfold primeAt
    dsimp only [n]
    rw [Nat.add_sub_cancel, hidx_eq]
  have hidx_ge : max N 3 ≤ idx := by
    by_contra hlt
    push Not at hlt
    have h1 : P < Nat.nth Nat.Prime (max N 3) := by
      rw [← hidx_eq]
      exact nth_prime_strictMono hlt
    have h2 : Nat.nth Nat.Prime (max N 3) ≤ B := le_max_left _ _
    have hB_le_M : B ≤ M := Nat.self_le_factorial B
    omega
  refine ⟨n, by omega, by omega, ?_⟩
  rw [search_eq_none_iff]
  intro j hjk
  rw [hprimeAt_n]
  have hqj_ge2 : 2 ≤ Nat.nth Nat.Prime j := (prime_nth_prime j).two_le
  have hqj_lt_B : Nat.nth Nat.Prime j + 2 ≤ B := by
    have h1 : Nat.nth Nat.Prime j < Nat.nth Nat.Prime k := nth_prime_strictMono hjk
    have h2 : Nat.nth Nat.Prime k + 2 ≤ B := le_max_right _ _
    omega
  apply hP_min (P + 1 - Nat.nth Nat.Prime j) (by omega) (by omega)

theorem sol_aux :
    (binaryGoldbach → ∀ n : ℕ, 3 ≤ n →
      ∃ p, search n (n - 1) = some p ∧ IsLeast (candidates n) p) ∧
    (∀ k N : ℕ, ∃ n : ℕ, 3 ≤ n ∧ N ≤ n ∧ search n k = none) :=
  ⟨part1, part2⟩

end OMA.P1

theorem OMA.solution : type_of% @OMA.S_oeis_a178984_c2.main := OMA.P1.sol_aux
