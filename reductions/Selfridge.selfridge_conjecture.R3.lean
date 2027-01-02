import FormalConjectures.Wikipedia.Selfridge

/-
Reduction Selfridge.selfridge_conjecture.R3 of Selfridge's PSW Conjecture.

This reduction proves unconditionally in `main`:
1. Trivial small-value exclusion: `n ≥ 2` (since `0` is even and `1 ≡ 1 (mod 5)`).
2. Non-square exclusion (`¬ IsSquare n`): every square is `0, 1, or 4 (mod 5)`, never `2` or `3`.
3. Even prime-power exclusion: every `n = p ^ k` with even `k` is a square, hence impossible.

It then splits the remaining composite Selfridge candidates into three zero-over-strengthening
subgoals using only public Core/Mathlib/`Selfridge` symbols:
- `H1` (proved in `R3.H1`): Prime-power Wieferich and Wall-Sun-Sun obstruction — no prime power
  `p ^ k` (`p.Prime`, `k ≥ 2`) can satisfy `IsSelfridge (p ^ k)` unless `p` is simultaneously a
  Wieferich prime (`p ^ 2 ∣ 2 ^ (p - 1) - 1`) and a Wall-Sun-Sun prime (`p ^ 2 ∣ (p + 1).fib`).
- `H2` (proved in `R3.H2`): Semiprime joint Fermat-Fibonacci obstruction — no semiprime `p * q`
  (`p < q` primes) can satisfy `IsSelfridge (p * q)` unless `q ∣ 2 ^ (p - 1) - 1`,
  `p ∣ 2 ^ (q - 1) - 1`, and the crossed Fibonacci apparition divisibilities hold
  (`q % 5 ∈ {1, 4} → q ∣ F_{p + 1} ∧ p ∣ F_{q - 1}` and
   `q % 5 ∈ {2, 3} → q ∣ F_{p - 1} ∧ p ∣ F_{q + 1}`).
- `H3` (open core): composite non-square Selfridge numbers surviving both the prime-power
  Wieferich/Wall-Sun-Sun obstruction and the semiprime joint Fermat-Fibonacci obstruction.
-/

namespace OMA.R_Selfridge_selfridge_conjecture_R3

open Selfridge

private lemma not_isSquare_of_isSelfridge {n : ℕ} (hn : IsSelfridge n) : ¬ IsSquare n := by
  rintro ⟨r, rfl⟩
  have hmod : (r * r) % 5 = 2 ∨ (r * r) % 5 = 3 := by
    rcases hn.mod_5 with h2 | h3
    · left; simpa [Nat.ModEq] using h2
    · right; simpa [Nat.ModEq] using h3
  have hm : (r * r) % 5 = ((r % 5) * (r % 5)) % 5 := Nat.mul_mod r r 5
  have hlt : r % 5 < 5 := Nat.mod_lt r (by decide)
  interval_cases h : r % 5 <;> omega

private lemma two_le_of_isSelfridge {n : ℕ} (hn : IsSelfridge n) : 2 ≤ n := by
  by_contra hlt
  push Not at hlt
  interval_cases n
  · obtain ⟨k, hk⟩ := hn.is_odd
    omega
  · rcases hn.mod_5 with h | h <;> simp [Nat.ModEq] at h

/-- H1: Prime-power Wieferich and Wall-Sun-Sun obstruction for Selfridge's PSW conjecture. -/
def H1 : Prop :=
  ∀ p k : ℕ, p.Prime → 2 ≤ k →
    ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1 ∧ p ^ 2 ∣ (p + 1).fib) →
    IsSelfridge (p ^ k) → (p ^ k).Prime

/-- H2: Semiprime joint Fermat-Fibonacci obstruction for Selfridge's PSW conjecture. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q →
    ¬ (q ∣ 2 ^ (p - 1) - 1 ∧ p ∣ 2 ^ (q - 1) - 1 ∧
      ((q % 5 = 1 ∨ q % 5 = 4) → q ∣ (p + 1).fib ∧ p ∣ (q - 1).fib) ∧
      ((q % 5 = 2 ∨ q % 5 = 3) → q ∣ (p - 1).fib ∧ p ∣ (q + 1).fib)) →
    IsSelfridge (p * q) → (p * q).Prime

/-- H3: Open core of Selfridge's PSW conjecture:
composite non-square Selfridge numbers surviving both prime-power Wieferich/Wall-Sun-Sun
obstructions and semiprime joint Fermat-Fibonacci obstructions. -/
def H3 : Prop :=
  ∀ n : ℕ, IsSelfridge n → 2 ≤ n → ¬ IsSquare n →
    (∀ p k : ℕ, p.Prime → 2 ≤ k → n = p ^ k →
      p ^ 2 ∣ 2 ^ (p - 1) - 1 ∧ p ^ 2 ∣ (p + 1).fib) →
    (∀ p q : ℕ, p.Prime → q.Prime → p < q → n = p * q →
      q ∣ 2 ^ (p - 1) - 1 ∧ p ∣ 2 ^ (q - 1) - 1 ∧
      ((q % 5 = 1 ∨ q % 5 = 4) → q ∣ (p + 1).fib ∧ p ∣ (q - 1).fib) ∧
      ((q % 5 = 2 ∨ q % 5 = 3) → q ∣ (p - 1).fib ∧ p ∣ (q + 1).fib)) →
    n.Prime

theorem main : H1 → H2 → H3 → type_of% @Selfridge.selfridge_conjecture := by
  intro h1 h2 h3 n hn
  have hn2 : 2 ≤ n := two_le_of_isSelfridge hn
  have hnsq : ¬ IsSquare n := not_isSquare_of_isSelfridge hn
  by_cases hpp : ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ n = p ^ k ∧
      ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1 ∧ p ^ 2 ∣ (p + 1).fib)
  · obtain ⟨p, k, hp, hk, rfl, hnot⟩ := hpp
    exact h1 p k hp hk hnot hn
  · by_cases hsp : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ n = p * q ∧
        ¬ (q ∣ 2 ^ (p - 1) - 1 ∧ p ∣ 2 ^ (q - 1) - 1 ∧
          ((q % 5 = 1 ∨ q % 5 = 4) → q ∣ (p + 1).fib ∧ p ∣ (q - 1).fib) ∧
          ((q % 5 = 2 ∨ q % 5 = 3) → q ∣ (p - 1).fib ∧ p ∣ (q + 1).fib))
    · obtain ⟨p, q, hp, hq, hpq, rfl, hnot⟩ := hsp
      exact h2 p q hp hq hpq hnot hn
    · apply h3 n hn hn2 hnsq
      · intro p k hp hk hEq
        by_contra hnot
        exact hpp ⟨p, k, hp, hk, hEq, hnot⟩
      · intro p q hp hq hpq hEq
        by_contra hnot
        exact hsp ⟨p, q, hp, hq, hpq, hEq, hnot⟩

end OMA.R_Selfridge_selfridge_conjecture_R3
