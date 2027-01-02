import OMAStatements.S_oeis_a129807_c2
-- Problem: oeis-a129807-c2
-- Upstream: open-math-agents statements/oeis-a129807-c2.lean (declaration OMA.S_oeis_a129807_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Proof sketch. `tripleSum (2k) = 9k + 7` and `tripleSum (2k+1) = 9k + 11`, and `tripleSum` is strictly
increasing, so its values are exactly the `p ≡ 7 (mod 9)` and the `p ≡ 2 (mod 9)` with `p ≥ 11`, each hit once.
For an odd prime, `p % 18 ∈ {7, 11}` is the same condition, and `2` is excluded on both sides. The two
infinitude claims are Dirichlet's theorem (`Nat.forall_exists_prime_gt_and_modEq`) for `7` and `2` mod `9`.
-/

namespace OMA.P129
open OMA.S_oeis_a129807_c2

lemma odd_of (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) : p % 2 = 1 :=
  Nat.odd_iff.1 (hp.odd_of_ne_two h2)

lemma ts_even (k : ℕ) : tripleSum (2 * k) = 9 * k + 7 := by
  simp only [tripleSum, A001651]; omega

lemma ts_odd (k : ℕ) : tripleSum (2 * k + 1) = 9 * k + 11 := by
  simp only [tripleSum, A001651]; omega

lemma ts_mono (n : ℕ) : tripleSum n < tripleSum (n + 1) := by
  simp only [tripleSum, A001651]; omega

lemma ts_inj : Function.Injective tripleSum := (strictMono_nat_of_lt_succ ts_mono).injective

lemma range_iff (p : ℕ) : (∃ n, tripleSum n = p) ↔ (p % 9 = 7 ∨ (p % 9 = 2 ∧ 11 ≤ p)) := by
  constructor
  · rintro ⟨n, rfl⟩
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [ts_even]; omega
    · rw [ts_odd]; omega
  · rintro (h | ⟨h, h'⟩)
    · exact ⟨2 * (p / 9), by rw [ts_even]; omega⟩
    · exact ⟨2 * ((p - 11) / 9) + 1, by rw [ts_odd]; omega⟩

lemma mem_iff (p : ℕ) (hp : p.Prime) :
    (p % 18 = 7 ∨ p % 18 = 11) ↔ (p % 9 = 7 ∨ (p % 9 = 2 ∧ 11 ≤ p)) := by
  by_cases h2 : p = 2
  · subst h2; decide
  · have := odd_of p hp h2; omega

theorem sol_aux : A129807 = (A061241 ∪ A061238) \ {2} ∧
    (∀ p : ℕ, p ∈ A129807 ↔ p.Prime ∧ ∃! n : ℕ, tripleSum n = p) ∧
    (∀ r : ℕ, r < 2 → {k : ℕ | (tripleSum (2 * k + r)).Prime}.Infinite) := by
  refine ⟨?_, ?_, ?_⟩
  · ext p
    simp only [A129807, A061241, A061238, Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hp, h⟩
      have h2 : p ≠ 2 := by rintro rfl; omega
      have := odd_of p hp h2
      refine ⟨?_, h2⟩
      rcases h with h | h
      · exact Or.inl ⟨hp, by omega⟩
      · exact Or.inr ⟨hp, by omega⟩
    · rintro ⟨(⟨hp, h⟩ | ⟨hp, h⟩), h2⟩
      · have := odd_of p hp h2; exact ⟨hp, by omega⟩
      · have := odd_of p hp h2; exact ⟨hp, by omega⟩
  · intro p
    simp only [A129807, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hp, h⟩
      refine ⟨hp, ?_⟩
      obtain ⟨n, hn⟩ := (range_iff p).2 ((mem_iff p hp).1 h)
      exact ⟨n, hn, fun m hm => ts_inj (hm.trans hn.symm)⟩
    · rintro ⟨hp, n, hn, -⟩
      exact ⟨hp, (mem_iff p hp).2 ((range_iff p).1 ⟨n, hn⟩)⟩
  · intro r hr
    apply Set.infinite_of_forall_exists_gt
    intro N
    interval_cases r
    · obtain ⟨p, hpN, hp, hmod⟩ :=
        Nat.forall_exists_prime_gt_and_modEq (9 * N + 7) (q := 9) (a := 7) (by norm_num) (by norm_num)
      unfold Nat.ModEq at hmod
      norm_num at hmod
      refine ⟨p / 9, ?_, by omega⟩
      show (tripleSum (2 * (p / 9) + 0)).Prime
      rw [add_zero, ts_even]
      convert hp using 1
      omega
    · obtain ⟨p, hpN, hp, hmod⟩ :=
        Nat.forall_exists_prime_gt_and_modEq (9 * N + 11) (q := 9) (a := 2) (by norm_num) (by norm_num)
      unfold Nat.ModEq at hmod
      norm_num at hmod
      refine ⟨(p - 11) / 9, ?_, by omega⟩
      show (tripleSum (2 * ((p - 11) / 9) + 1)).Prime
      rw [ts_odd]
      convert hp using 1
      omega

end OMA.P129

theorem OMA.solution : type_of% @OMA.S_oeis_a129807_c2.main := OMA.P129.sol_aux
