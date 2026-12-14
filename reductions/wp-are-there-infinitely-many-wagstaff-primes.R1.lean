import OMAStatements.S_wp_are_there_infinitely_many_wagstaff_primes

/-!
# Division-Free (`3 * q = 2 ^ p + 1`) Reduction, `p = 5` Discharge, and Dyadic Unboundedness for `wp-are-there-infinitely-many-wagstaff-primes`

Unconditionally proves:
1. `p = 5` is a Wagstaff exponent (`(2 ^ 5 + 1) / 3 = 11` is prime), discharging all `N < 5`.
2. For any prime `p > 5` and prime `q` satisfying `3 * q = 2 ^ p + 1`, `p` is automatically odd
   and `(2 ^ p + 1) / 3 = q`, eliminating natural-number division cleanly.
3. Eliminates `Set.Infinite` via `Set.infinite_of_forall_exists_gt` and splits remaining thresholds
   into:
   - `H1`: existence of a division-free Wagstaff prime pair `(p, q)` with `5 < p`;
   - `H2`: dyadic unboundedness `2 ^ r < p` (`6 ≤ r`) of division-free Wagstaff prime pairs.
-/

namespace OMA.R_wp_are_there_infinitely_many_wagstaff_primes_R1

open OMA.S_wp_are_there_infinitely_many_wagstaff_primes

private lemma isWagstaff_five : IsWagstaffExponent 5 := by
  refine ⟨by decide, ⟨2, rfl⟩, ?_⟩
  have h11 : (2 ^ 5 + 1) / 3 = 11 := by decide
  rw [h11]
  decide

private lemma isWagstaff_of_mul {p q : ℕ} (hp5 : 5 < p) (hp : p.Prime) (hq : q.Prime)
    (heq : 3 * q = 2 ^ p + 1) : IsWagstaffExponent p := by
  have hodd : Odd p := by
    rcases hp.eq_two_or_odd with rfl | ho
    · omega
    · exact Nat.odd_iff.mpr ho
  have hdiv : (2 ^ p + 1) / 3 = q := by
    rw [← heq, Nat.mul_div_cancel_left q (by decide)]
  exact ⟨hp, hodd, by rwa [hdiv]⟩

/-- Existence of a division-free Wagstaff prime pair `(p, q)` with `5 < p`. -/
def H1 : Prop :=
  ∃ p q : ℕ, 5 < p ∧ p.Prime ∧ q.Prime ∧ 3 * q = 2 ^ p + 1

/-- Dyadic unboundedness (`2 ^ r < p`, `6 ≤ r`) of division-free Wagstaff prime pairs. -/
def H2 : Prop :=
  ∀ r : ℕ, 6 ≤ r → ∃ p q : ℕ, 2 ^ r < p ∧ p.Prime ∧ q.Prime ∧ 3 * q = 2 ^ p + 1

theorem main :
    H1 → H2 → type_of% @OMA.S_wp_are_there_infinitely_many_wagstaff_primes.main := by
  intro h5 hdyad
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  by_cases hlt5 : N < 5
  · exact ⟨5, isWagstaff_five, hlt5⟩
  · by_cases heq5 : N = 5
    · subst heq5
      obtain ⟨p, q, hp5, hp, hq, heq⟩ := h5
      exact ⟨p, isWagstaff_of_mul hp5 hp hq heq, hp5⟩
    · obtain ⟨p, q, hpow, hp, hq, heq⟩ := hdyad N (by omega)
      have hNlt : N < 2 ^ N := Nat.lt_two_pow_self
      exact ⟨p, isWagstaff_of_mul (by omega) hp hq heq, lt_trans hNlt hpow⟩

end OMA.R_wp_are_there_infinitely_many_wagstaff_primes_R1
