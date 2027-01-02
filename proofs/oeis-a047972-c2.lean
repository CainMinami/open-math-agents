import OMAStatements.S_oeis_a047972_c2
-- Problem: oeis-a047972-c2
-- Upstream: open-math-agents statements/oeis-a047972-c2.lean (declaration OMA.S_oeis_a047972_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
With `s = Nat.sqrt p` (`s² ≤ p < (s+1)²`), every `|p - k²|` is at least `p - s²` when `k ≤ s` and at least `(s+1)² - p` when `k > s`, and both are attained, so the infimum is `min (p - s²) ((s+1)² - p)` (`IsLeast.csInf_eq`). The two distances add to `2s+1`, so the minimum is at most `s`; a prime is not a square, so `s < √p`. The minimum equals `s` iff `p = s² + s` or `p = s² + s + 1`, and `p = s(s+1)` prime forces `s = 1`, `p = 2`. Values: the first seven primes via `Nat.nth_count`, square roots via `Nat.eq_sqrt`.
-/

namespace OMA.P479
open OMA.S_oeis_a047972_c2

def aval (p : ℕ) : ℕ := min (p - p.sqrt ^ 2) ((p.sqrt + 1) ^ 2 - p)

lemma natAbs_sub (p m : ℕ) : ((p : ℤ) - (m : ℤ)).natAbs = if m ≤ p then p - m else m - p := by
  split_ifs with h
  · rw [show (p : ℤ) - m = ((p - m : ℕ) : ℤ) by push_cast [Nat.cast_sub h]; ring, Int.natAbs_natCast]
  · push Not at h
    rw [show (p : ℤ) - m = -((m - p : ℕ) : ℤ) by push_cast [Nat.cast_sub h.le]; ring,
      Int.natAbs_neg, Int.natAbs_natCast]

lemma sInf_eq (p : ℕ) :
    sInf (Set.range fun k : ℕ => ((p : ℤ) - (k : ℤ) ^ 2).natAbs) = aval p := by
  unfold aval
  set s := p.sqrt
  have h1 : s ^ 2 ≤ p := Nat.sqrt_le' p
  have h2 : p < (s + 1) ^ 2 := Nat.lt_succ_sqrt' p
  have hc : ∀ k : ℕ, ((p : ℤ) - (k : ℤ) ^ 2).natAbs = if k ^ 2 ≤ p then p - k ^ 2 else k ^ 2 - p :=
    fun k => by rw [← natAbs_sub]; push_cast; rfl
  apply IsLeast.csInf_eq
  constructor
  · by_cases h : p - s ^ 2 ≤ (s + 1) ^ 2 - p
    · refine ⟨s, ?_⟩
      simp only [hc, if_pos h1, min_eq_left h]
    · refine ⟨s + 1, ?_⟩
      push Not at h
      simp only [hc, if_neg (not_le.2 h2), min_eq_right h.le]
  · rintro _ ⟨k, rfl⟩
    simp only [hc]
    rcases le_or_gt k s with hk | hk
    · have : k ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hk 2
      rw [if_pos (this.trans h1)]; apply min_le_of_left_le; omega
    · have : (s + 1) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hk 2
      rw [if_neg (by omega)]; apply min_le_of_right_le; omega

lemma a_eq (n : ℕ) : a n = aval (prime n) := sInf_eq _

lemma not_sq {p : ℕ} (hp : p.Prime) (s : ℕ) : s ^ 2 ≠ p := by
  intro h
  rw [sq] at h
  subst h
  rcases Nat.prime_mul_iff.1 hp with ⟨_, h⟩ | ⟨_, h⟩ <;> subst h <;> norm_num at hp

theorem sol_aux :
    (∀ n : ℕ, 1 ≤ n →
      (a n : ℤ) = min ((prime n : ℤ) - ((prime n).sqrt : ℤ) ^ 2) ((((prime n).sqrt : ℤ) + 1) ^ 2 - prime n) ∧
      (a n : ℝ) < Real.sqrt (prime n) ∧
      a n ≤ (prime n).sqrt ∧
      (a n = (prime n).sqrt ↔ prime n = 2 ∨ prime n = (prime n).sqrt ^ 2 + (prime n).sqrt + 1)) ∧
    (a 1 = 1 ∧ a 2 = 1 ∧ a 3 = 1 ∧ a 4 = 2 ∧ a 5 = 2 ∧ a 6 = 3 ∧ a 7 = 1) := by
  refine ⟨fun n _ => ?_, ?_⟩
  · set p := prime n with hpdef
    have hp : p.Prime := Nat.prime_nth_prime _
    set s := p.sqrt with hs
    have h1 : s ^ 2 ≤ p := Nat.sqrt_le' p
    have h2 : p < (s + 1) ^ 2 := Nat.lt_succ_sqrt' p
    have hne := not_sq hp s
    have e : (s + 1) ^ 2 = s ^ 2 + 2 * s + 1 := by ring
    rw [a_eq, ← hpdef, aval, ← hs]
    have hle : min (p - s ^ 2) ((s + 1) ^ 2 - p) ≤ s := by omega
    refine ⟨?_, ?_, hle, ?_⟩
    · rw [Nat.cast_min, Nat.cast_sub h1, Nat.cast_sub h2.le]; push_cast; rfl
    · have hlt : (s : ℝ) < Real.sqrt p := by
        rw [Real.lt_sqrt (by positivity)]
        exact_mod_cast lt_of_le_of_ne h1 hne
      exact lt_of_le_of_lt (by exact_mod_cast hle) hlt
    · have key : min (p - s ^ 2) ((s + 1) ^ 2 - p) = s ↔ p = s ^ 2 + s ∨ p = s ^ 2 + s + 1 := by
        omega
      rw [key]
      constructor
      · rintro (h | h)
        · left
          have : p = s * (s + 1) := by rw [h]; ring
          rw [this] at hp
          rcases Nat.prime_mul_iff.1 hp with ⟨_, h'⟩ | ⟨_, h'⟩
          · omega
          · rw [this, h']
        · exact Or.inr h
      · rintro (h | h)
        · left
          have : s = 1 := by rw [hs, h]; exact (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm
          rw [this, h]; norm_num
        · exact Or.inr h
  · have hp : ∀ m q : ℕ, q.Prime → Nat.count Nat.Prime q = m - 1 → 1 ≤ m → prime m = q := by
      intro m q hq hc hm
      simp only [prime, ← hc]
      exact Nat.nth_count hq
    have v : ∀ m q r : ℕ, q.Prime → Nat.count Nat.Prime q = m - 1 → 1 ≤ m →
        r * r ≤ q → q < (r + 1) * (r + 1) → min (q - r ^ 2) ((r + 1) ^ 2 - q) = a m := by
      intro m q r hq hc hm hr1 hr2
      rw [a_eq, hp m q hq hc hm, aval, ← Nat.eq_sqrt.2 ⟨hr1, hr2⟩]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← v 1 2 1 (by norm_num) (by decide) le_rfl (by norm_num) (by norm_num)]; norm_num
    · rw [← v 2 3 1 (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num)]; norm_num
    · rw [← v 3 5 2 (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num)]; norm_num
    · rw [← v 4 7 2 (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num)]; norm_num
    · rw [← v 5 11 3 (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num)]; norm_num
    · rw [← v 6 13 3 (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num)]; norm_num
    · rw [← v 7 17 4 (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num)]; norm_num

end OMA.P479

theorem OMA.solution : type_of% @OMA.S_oeis_a047972_c2.main := OMA.P479.sol_aux
