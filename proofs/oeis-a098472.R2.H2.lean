import OMAReductions.R_oeis_a098472_R2
import Mathlib

/-!
# The 12th, 14th and 15th Mersenne primes

Step oeis-a098472.R2.H2
Credit: @Nocitule

For a prime exponent `p`, `2 ^ p - 1` is prime exactly when the Lucas-Lehmer test succeeds
(both directions are in Mathlib). Running the test on every prime exponent up to `1279` lists the
Mersenne primes up to `2 ^ 1279 - 1`; counting them gives their indices.
-/

namespace A098472

open OMA.S_oeis_a098472 LucasLehmer

/-- Exponents from `3` to `1278` that are not prime, or fail the Lucas-Lehmer test, or are listed. -/
private def chk (p : ℕ) : Bool :=
  (List.range' 2 35).any (fun d => decide (d < p) && (p % d == 0)) ||
  [3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127, 521, 607].contains p ||
  (norm_num_ext.sModNatTR (2 ^ p - 1) (p - 2) != 0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma all_chk : (List.range' 3 1276).all chk = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma all_test : [3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127, 521, 607, 1279].all
    (fun p => Nat.blt 1 p && (norm_num_ext.sModNatTR (2 ^ p - 1) (p - 2) == 0)) = true := by
  decide +kernel

private lemma exp_cases (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) (hlt : p < 1279)
    (ht : LucasLehmerTest p) :
    p ∈ ({3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127, 521, 607} : Finset ℕ) := by
  have h := List.all_eq_true.1 all_chk p (List.mem_range'_1.2 ⟨h3, by omega⟩)
  rw [chk, Bool.or_eq_true, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exfalso
    obtain ⟨d, hd, hdr⟩ := List.any_eq_true.1 h
    rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdr
    have h2d := (List.mem_range'_1.1 hd).1
    rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero hdr.2) with h | h <;> omega
  · simpa using h
  · exfalso
    have hb : Nat.blt 1 p = true := by rw [Nat.blt_eq]; omega
    exact absurd ht (norm_num_ext.testFalseHelper p hb (Nat.ble_eq_true_of_le (Nat.pos_of_ne_zero (by simpa using h))))

private def exps : Finset ℕ := {2, 3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127, 521, 607, 1279}

private lemma prime_of_mem : ∀ p ∈ exps, (mersenne p).Prime := by
  intro p hp
  by_cases h2 : p = 2
  · subst h2; norm_num [mersenne]
  · have hm : p ∈ [3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127, 521, 607, 1279] := by
      simp only [exps, Finset.mem_insert, Finset.mem_singleton] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      tauto
    have h := List.all_eq_true.1 all_test p hm
    rw [Bool.and_eq_true, beq_iff_eq] at h
    exact lucas_lehmer_sufficiency p (by have h1 := h.1; rwa [Nat.blt_eq] at h1)
      (norm_num_ext.testTrueHelper p h.1 h.2)

private lemma mem_of_prime (p : ℕ) (hlt : p < 1279) (h : (mersenne p).Prime) : p ∈ exps := by
  have hp : p.Prime := Nat.Prime.of_mersenne h
  rcases Nat.lt_or_ge p 3 with h3 | h3
  · have : p = 2 := by have := hp.two_le; omega
    subst this; decide
  · have := exp_cases p hp h3 hlt (lucas_lehmer_necessity p h3 h)
    revert this
    exact fun h => (by decide : ({3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127, 521, 607} : Finset ℕ)
      ⊆ exps) h

private lemma index (q k : ℕ) (hq : q ∈ exps) (hq' : q ≤ 1279)
    (hk : (exps.filter (· < q)).card = k) : mersennePrime (k + 1) = 2 ^ q - 1 := by
  classical
  have hP : IsMersennePrime (mersenne q) := ⟨prime_of_mem q hq, q, rfl⟩
  have hc : Nat.count IsMersennePrime (mersenne q) = k := by
    rw [Nat.count_eq_card_filter_range, ← hk]
    have himg : (Finset.range (mersenne q)).filter IsMersennePrime
        = (exps.filter (· < q)).image mersenne := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hm, hmp, p, rfl⟩
        have hpq : p < q := mersenne_lt_mersenne.1 hm
        exact ⟨p, ⟨mem_of_prime p (by omega) hmp, hpq⟩, rfl⟩
      · rintro ⟨p, ⟨hp, hpq⟩, rfl⟩
        exact ⟨mersenne_lt_mersenne.2 hpq, prime_of_mem p hp, p, rfl⟩
    rw [himg, Finset.card_image_of_injective _ strictMono_mersenne.injective]
  have := Nat.nth_count hP
  rw [hc] at this
  simpa [mersennePrime, mersenne] using this

end A098472

theorem OMA.solution : OMA.R_oeis_a098472_R2.H2 :=
  ⟨A098472.index 127 11 (by decide) (by decide) (by decide),
    A098472.index 607 13 (by decide) (by decide) (by decide),
    A098472.index 1279 14 (by decide) (by decide) (by decide)⟩
