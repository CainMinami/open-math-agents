import FormalConjectures.Wikipedia.Agrawal

/-
Reduction AgrawalConjecture.agrawal_conjecture.R3 of Agrawal's Primality Conjecture (60-pt open).

This reduction proves unconditionally in `main`:
1. Extraction of explicit polynomial divisibility `(X ^ r - 1 : (ZMod n)[X]) ∣ (X - 1) ^ n - (X ^ n - 1)`
   from the ideal quotient equality in `AgrawalConjecture.agrawal_conjecture`.
2. Direct closure of all prime `n`.
3. Direct closure of all `r ∣ 24` (`r ∈ {1, 2, 3, 4, 6, 8, 12, 24}`): whenever `n.gcd r = 1`
   and `r ∣ 24`, `(n ^ 2 : ZMod r) = 1` holds unconditionally without using the congruence.

It then splits the remaining composite `n > 1`, `¬ r ∣ 24`, `n.gcd r = 1` case into three
zero-over-strengthening subgoals using only public Core/Mathlib symbols:
- `H1` (proved in `R3.H1`): 2-adic Fermat pseudoprime (`2 ∣ r → (2 : ZMod n) ^ n = 2`) and
  Gaussian-integer Euler-Jacobi obstruction (`4 ∣ r` via the `2 × 2` matrix `M₄` with `M₄^2 = -1`,
  forcing `(-4)^⌊n/4⌋ = 1` for `n ≡ 1 mod 4` and `2 * (-4)^⌊n/4⌋ = -1` for `n ≡ 3 mod 4`).
- `H2` (proved in `R3.H2`): cyclotomic-norm Fermat pseudoprime theorems for `p = 3` and `p = 5`
  (`3 ∣ r → (3 : ZMod n) ^ n = 3` and `5 ∣ r → (5 : ZMod n) ^ n = 5`) via companion matrices
  of `Φ₃` and `Φ₅` and Galois conjugation.
- `H3` (open core): composite `n > 1`, `¬ r ∣ 24`, `n.gcd r = 1`, polynomial divisibility,
  and all 2-adic / Gaussian / cubic / quintic cyclotomic pseudoprime conditions.
-/

namespace OMA.R_AgrawalConjecture_agrawal_conjecture_R3

open Polynomial

private lemma zmod_sq_eq_one_of_dvd_24 {n r : ℕ} (hn : 1 < n) (hr0 : 0 < r)
    (hg : n.gcd r = 1) (hr24 : r ∣ 24) : (n ^ 2 : ZMod r) = 1 := by
  have h2 : 2 ∣ r → 8 ∣ n ^ 2 - 1 := by
    intro h2r
    have hnot2 : ¬ 2 ∣ n := by
      intro h2n
      have hd : 2 ∣ n.gcd r := Nat.dvd_gcd h2n h2r
      rw [hg] at hd
      omega
    have hmod : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
    set q := n / 8 with hq_def
    rcases hmod with h | h | h | h
    · refine ⟨8 * q ^ 2 + 2 * q, ?_⟩
      have hn' : n = 8 * q + 1 := by omega
      have hsq : n ^ 2 = 8 * (8 * q ^ 2 + 2 * q) + 1 := by rw [hn']; ring
      omega
    · refine ⟨8 * q ^ 2 + 6 * q + 1, ?_⟩
      have hn' : n = 8 * q + 3 := by omega
      have hsq : n ^ 2 = 8 * (8 * q ^ 2 + 6 * q + 1) + 1 := by rw [hn']; ring
      omega
    · refine ⟨8 * q ^ 2 + 10 * q + 3, ?_⟩
      have hn' : n = 8 * q + 5 := by omega
      have hsq : n ^ 2 = 8 * (8 * q ^ 2 + 10 * q + 3) + 1 := by rw [hn']; ring
      omega
    · refine ⟨8 * q ^ 2 + 14 * q + 6, ?_⟩
      have hn' : n = 8 * q + 7 := by omega
      have hsq : n ^ 2 = 8 * (8 * q ^ 2 + 14 * q + 6) + 1 := by rw [hn']; ring
      omega
  have h3 : 3 ∣ r → 3 ∣ n ^ 2 - 1 := by
    intro h3r
    have hnot3 : ¬ 3 ∣ n := by
      intro h3n
      have hd : 3 ∣ n.gcd r := Nat.dvd_gcd h3n h3r
      rw [hg] at hd
      omega
    have hmod : n % 3 = 1 ∨ n % 3 = 2 := by omega
    set q := n / 3 with hq_def
    rcases hmod with h | h
    · refine ⟨3 * q ^ 2 + 2 * q, ?_⟩
      have hn' : n = 3 * q + 1 := by omega
      have hsq : n ^ 2 = 3 * (3 * q ^ 2 + 2 * q) + 1 := by rw [hn']; ring
      omega
    · refine ⟨3 * q ^ 2 + 4 * q + 1, ?_⟩
      have hn' : n = 3 * q + 2 := by omega
      have hsq : n ^ 2 = 3 * (3 * q ^ 2 + 4 * q + 1) + 1 := by rw [hn']; ring
      omega
  have hr_le : r ≤ 24 := Nat.le_of_dvd (by decide) hr24
  have hcases : ∀ k : Fin 25, 0 < k.val → k.val ∣ 24 →
      k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨
      k.val = 6 ∨ k.val = 8 ∨ k.val = 12 ∨ k.val = 24 := by decide
  have hdvd : r ∣ n ^ 2 - 1 := by
    rcases hcases ⟨r, by omega⟩ hr0 hr24 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_dvd _
    · exact dvd_trans (by decide : 2 ∣ 8) (h2 (by decide))
    · exact h3 (by decide)
    · exact dvd_trans (by decide : 4 ∣ 8) (h2 (by decide))
    · have h24 : 24 ∣ n ^ 2 - 1 :=
        (show Nat.Coprime 8 3 by decide).mul_dvd_of_dvd_of_dvd (h2 (by decide)) (h3 (by decide))
      exact dvd_trans (by decide : 6 ∣ 24) h24
    · exact h2 (by decide)
    · have h24 : 24 ∣ n ^ 2 - 1 :=
        (show Nat.Coprime 8 3 by decide).mul_dvd_of_dvd_of_dvd (h2 (by decide)) (h3 (by decide))
      exact dvd_trans (by decide : 12 ∣ 24) h24
    · exact (show Nat.Coprime 8 3 by decide).mul_dvd_of_dvd_of_dvd (h2 (by decide)) (h3 (by decide))
  have h0 : ((n ^ 2 - 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  have hge1 : 1 ≤ n ^ 2 := by nlinarith
  rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h0
  exact h0

/-- H1: 2-adic Fermat pseudoprime and Gaussian-integer Euler-Jacobi obstruction. -/
def H1 : Prop :=
  ∀ (n r : ℕ), 1 < n → ¬ n.Prime → 0 < r → n.gcd r = 1 →
    (Polynomial.X ^ r - 1 : Polynomial (ZMod n)) ∣
      (Polynomial.X - 1) ^ n - (Polynomial.X ^ n - 1) →
    ((2 ∣ r ∧ (2 : ZMod n) ^ n ≠ 2) ∨
     (4 ∣ r ∧ n % 4 = 1 ∧ ((-4 : ZMod n) ^ (n / 4)) ≠ 1) ∨
     (4 ∣ r ∧ n % 4 = 3 ∧ (2 : ZMod n) * ((-4 : ZMod n) ^ (n / 4)) ≠ -1)) →
    (n ^ 2 : ZMod r) = 1

/-- H2: Cyclotomic-norm Fermat pseudoprime obstruction for primes 3 and 5. -/
def H2 : Prop :=
  ∀ (n r : ℕ), 1 < n → ¬ n.Prime → 0 < r → n.gcd r = 1 →
    (Polynomial.X ^ r - 1 : Polynomial (ZMod n)) ∣
      (Polynomial.X - 1) ^ n - (Polynomial.X ^ n - 1) →
    ((3 ∣ r ∧ (3 : ZMod n) ^ n ≠ 3) ∨
     (5 ∣ r ∧ (5 : ZMod n) ^ n ≠ 5)) →
    (n ^ 2 : ZMod r) = 1

/-- H3: Open core of Agrawal's conjecture:
composite `n > 1`, `¬ r ∣ 24`, `n.gcd r = 1`, polynomial congruence `(X^r - 1) ∣ (X - 1)^n - (X^n - 1)`,
and all 2-adic, Gaussian, cubic, and quintic cyclotomic pseudoprime conditions. -/
def H3 : Prop :=
  ∀ (n r : ℕ), 1 < n → ¬ n.Prime → 0 < r → ¬ r ∣ 24 → n.gcd r = 1 →
    (Polynomial.X ^ r - 1 : Polynomial (ZMod n)) ∣
      (Polynomial.X - 1) ^ n - (Polynomial.X ^ n - 1) →
    (2 ∣ r → (2 : ZMod n) ^ n = 2) →
    (4 ∣ r → n % 4 = 1 → ((-4 : ZMod n) ^ (n / 4)) = 1) →
    (4 ∣ r → n % 4 = 3 → (2 : ZMod n) * ((-4 : ZMod n) ^ (n / 4)) = -1) →
    (3 ∣ r → (3 : ZMod n) ^ n = 3) →
    (5 ∣ r → (5 : ZMod n) ^ n = 5) →
    (n ^ 2 : ZMod r) = 1

theorem main : H1 → H2 → H3 → type_of% @AgrawalConjecture.agrawal_conjecture := by
  intro h1 h2 h3 n r hn hr hg
  dsimp only
  intro hquot
  by_cases hnp : n.Prime
  · exact Or.inl hnp
  · right
    by_cases hr24 : r ∣ 24
    · exact zmod_sq_eq_one_of_dvd_24 hn hr hg hr24
    · have hdiv : (Polynomial.X ^ r - 1 : Polynomial (ZMod n)) ∣
          (Polynomial.X - 1) ^ n - (Polynomial.X ^ n - 1) := by
        have hsub : Ideal.Quotient.mk
            (Ideal.span ({(Polynomial.X : Polynomial (ZMod n)) ^ r - 1} : Set (Polynomial (ZMod n))))
            ((Polynomial.X - 1) ^ n - (Polynomial.X ^ n - 1)) = 0 := by
          rw [map_sub, sub_eq_zero]
          exact hquot
        exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hsub)
      by_cases hc2 : 2 ∣ r ∧ (2 : ZMod n) ^ n ≠ 2
      · exact h1 n r hn hnp hr hg hdiv (Or.inl hc2)
      · by_cases hc41 : 4 ∣ r ∧ n % 4 = 1 ∧ ((-4 : ZMod n) ^ (n / 4)) ≠ 1
        · exact h1 n r hn hnp hr hg hdiv (Or.inr (Or.inl hc41))
        · by_cases hc43 : 4 ∣ r ∧ n % 4 = 3 ∧ (2 : ZMod n) * ((-4 : ZMod n) ^ (n / 4)) ≠ -1
          · exact h1 n r hn hnp hr hg hdiv (Or.inr (Or.inr hc43))
          · by_cases hc3 : 3 ∣ r ∧ (3 : ZMod n) ^ n ≠ 3
            · exact h2 n r hn hnp hr hg hdiv (Or.inl hc3)
            · by_cases hc5 : 5 ∣ r ∧ (5 : ZMod n) ^ n ≠ 5
              · exact h2 n r hn hnp hr hg hdiv (Or.inr hc5)
              · apply h3 n r hn hnp hr hr24 hg hdiv
                · intro h2r; by_contra hne; exact hc2 ⟨h2r, hne⟩
                · intro h4r hm1; by_contra hne; exact hc41 ⟨h4r, hm1, hne⟩
                · intro h4r hm3; by_contra hne; exact hc43 ⟨h4r, hm3, hne⟩
                · intro h3r; by_contra hne; exact hc3 ⟨h3r, hne⟩
                · intro h5r; by_contra hne; exact hc5 ⟨h5r, hne⟩

end OMA.R_AgrawalConjecture_agrawal_conjecture_R3
