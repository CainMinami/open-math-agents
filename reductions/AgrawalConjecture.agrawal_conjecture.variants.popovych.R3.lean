import FormalConjectures.Wikipedia.Agrawal

/-
Reduction AgrawalConjecture.agrawal_conjecture.variants.popovych.R3 of Roman B. Popovych's
two-congruence variant of Agrawal's Primality Conjecture (2018).

This reduction proves unconditionally in `main`:
1. Extraction of both explicit polynomial divisibilities
   `(X ^ r - 1 : (ZMod n)[X]) ∣ (X - 1) ^ n - (X ^ n - 1)` and
   `(X ^ r - 1 : (ZMod n)[X]) ∣ (X + 2) ^ n - (X ^ n + 2)`.
2. Direct closure of all prime `n` and all `r ∣ 24` (`r ∈ {1, 2, 3, 4, 6, 8, 12, 24}`).
3. Unconditional base-3 Fermat pseudoprime condition `(3 : ZMod n) ^ n = 3` for EVERY `r > 0`
   (by evaluating `(X + 2) ^ n - (X ^ n + 2)` at `X = 1`, since `X - 1 ∣ X ^ r - 1`).

It then splits the remaining composite `n > 1`, `¬ r ∣ 24`, `n.gcd r = 1`, `(3 : ZMod n) ^ n = 3`
case into three zero-over-strengthening subgoals using only public Core/Mathlib symbols:
- `H1` (proved in `R3.H1`): 2-adic Fermat pseudoprime (`2 ∣ r → 2 ^ n = 2`), Gaussian norm-5
  Fermat pseudoprime (`4 ∣ r → 5 ^ n = 5` via `M₄ + 2` on Popovych's second congruence), and
  Gaussian Euler-Jacobi obstruction (`4 ∣ r` via `M₄ - 1`).
- `H2` (proved in `R3.H2`): quintic cyclotomic-norm Fermat pseudoprime theorems for BOTH
  `p = 5` and `p = 11` when `5 ∣ r` (`(5 : ZMod n) ^ n = 5` from `M₅ - 1` and
  `(11 : ZMod n) ^ n = 11` from `M₅ + 2` on Popovych's second congruence).
- `H3` (open core): composite `n > 1`, `¬ r ∣ 24`, `n.gcd r = 1`, both polynomial congruences,
  unconditional `3 ^ n = 3`, and all 2-adic, Gaussian, and quintic `(2, 5, 11)` obstructions.
-/

namespace OMA.R_AgrawalConjecture_agrawal_conjecture_variants_popovych_R3

open Polynomial

private lemma zmod_sq_eq_one_of_dvd_24_pop {n r : ℕ} (hn : 1 < n) (hr0 : 0 < r)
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

private lemma base_three_fermat_of_popovych {n r : ℕ}
    (hdiv2 : (X ^ r - 1 : (ZMod n)[X]) ∣ (X + 2) ^ n - (X ^ n + 2)) :
    (3 : ZMod n) ^ n = 3 := by
  have hXm1 : (X - 1 : (ZMod n)[X]) ∣ X ^ r - 1 := by
    simpa only [one_pow] using sub_dvd_pow_sub_pow (X : (ZMod n)[X]) 1 r
  obtain ⟨q, hq⟩ := dvd_trans hXm1 hdiv2
  have hev := congrArg (Polynomial.eval (1 : ZMod n)) hq
  simp only [eval_sub, eval_pow, eval_add, eval_X, eval_one, eval_ofNat, eval_mul,
    sub_self, zero_mul, one_pow] at hev
  have h12 : (1 + 2 : ZMod n) = 3 := by norm_num
  rw [h12, sub_eq_zero] at hev
  exact hev

/-- H1: 2-adic Fermat pseudoprime, Gaussian norm-5 pseudoprime, and Gaussian Euler-Jacobi
obstruction. -/
def H1 : Prop :=
  ∀ (n r : ℕ), 1 < n → ¬ n.Prime → 0 < r → n.gcd r = 1 →
    (Polynomial.X ^ r - 1 : Polynomial (ZMod n)) ∣
      (Polynomial.X - 1) ^ n - (Polynomial.X ^ n - 1) →
    (Polynomial.X ^ r - 1 : Polynomial (ZMod n)) ∣
      (Polynomial.X + 2) ^ n - (Polynomial.X ^ n + 2) →
    ((2 ∣ r ∧ (2 : ZMod n) ^ n ≠ 2) ∨
     (4 ∣ r ∧ (5 : ZMod n) ^ n ≠ 5) ∨
     (4 ∣ r ∧ n % 4 = 1 ∧ ((-4 : ZMod n) ^ (n / 4)) ≠ 1) ∨
     (4 ∣ r ∧ n % 4 = 3 ∧ (2 : ZMod n) * ((-4 : ZMod n) ^ (n / 4)) ≠ -1)) →
    (n ^ 2 : ZMod r) = 1

/-- H2: Quintic cyclotomic-norm Fermat pseudoprime obstructions for both p = 5 and p = 11. -/
def H2 : Prop :=
  ∀ (n r : ℕ), 1 < n → ¬ n.Prime → 0 < r → n.gcd r = 1 →
    (Polynomial.X ^ r - 1 : Polynomial (ZMod n)) ∣
      (Polynomial.X - 1) ^ n - (Polynomial.X ^ n - 1) →
    (Polynomial.X ^ r - 1 : Polynomial (ZMod n)) ∣
      (Polynomial.X + 2) ^ n - (Polynomial.X ^ n + 2) →
    ((5 ∣ r ∧ (5 : ZMod n) ^ n ≠ 5) ∨
     (5 ∣ r ∧ (11 : ZMod n) ^ n ≠ 11)) →
    (n ^ 2 : ZMod r) = 1

/-- H3: Open core of Popovych's conjecture:
composite `n > 1`, `¬ r ∣ 24`, `n.gcd r = 1`, both polynomial congruences, unconditional
`(3 : ZMod n) ^ n = 3`, and all 2-adic, Gaussian, and quintic `(2, 5, 11)` obstructions. -/
def H3 : Prop :=
  ∀ (n r : ℕ), 1 < n → ¬ n.Prime → 0 < r → ¬ r ∣ 24 → n.gcd r = 1 →
    (Polynomial.X ^ r - 1 : Polynomial (ZMod n)) ∣
      (Polynomial.X - 1) ^ n - (Polynomial.X ^ n - 1) →
    (Polynomial.X ^ r - 1 : Polynomial (ZMod n)) ∣
      (Polynomial.X + 2) ^ n - (Polynomial.X ^ n + 2) →
    (3 : ZMod n) ^ n = 3 →
    (2 ∣ r → (2 : ZMod n) ^ n = 2) →
    (4 ∣ r → (5 : ZMod n) ^ n = 5) →
    (4 ∣ r → n % 4 = 1 → ((-4 : ZMod n) ^ (n / 4)) = 1) →
    (4 ∣ r → n % 4 = 3 → (2 : ZMod n) * ((-4 : ZMod n) ^ (n / 4)) = -1) →
    (5 ∣ r → (5 : ZMod n) ^ n = 5) →
    (5 ∣ r → (11 : ZMod n) ^ n = 11) →
    (n ^ 2 : ZMod r) = 1

theorem main : H1 → H2 → H3 →
    type_of% @AgrawalConjecture.agrawal_conjecture.variants.popovych := by
  intro h1 h2 h3 n r hn hr hg
  dsimp only
  intro hq1 hq2
  by_cases hnp : n.Prime
  · exact Or.inl hnp
  · right
    by_cases hr24 : r ∣ 24
    · exact zmod_sq_eq_one_of_dvd_24_pop hn hr hg hr24
    · have hdiv1 : (Polynomial.X ^ r - 1 : Polynomial (ZMod n)) ∣
          (Polynomial.X - 1) ^ n - (Polynomial.X ^ n - 1) := by
        have hsub : Ideal.Quotient.mk
            (Ideal.span ({(Polynomial.X : Polynomial (ZMod n)) ^ r - 1} : Set (Polynomial (ZMod n))))
            ((Polynomial.X - 1) ^ n - (Polynomial.X ^ n - 1)) = 0 := by
          rw [map_sub, sub_eq_zero]
          exact hq1
        exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hsub)
      have hdiv2 : (Polynomial.X ^ r - 1 : Polynomial (ZMod n)) ∣
          (Polynomial.X + 2) ^ n - (Polynomial.X ^ n + 2) := by
        have hsub : Ideal.Quotient.mk
            (Ideal.span ({(Polynomial.X : Polynomial (ZMod n)) ^ r - 1} : Set (Polynomial (ZMod n))))
            ((Polynomial.X + 2) ^ n - (Polynomial.X ^ n + 2)) = 0 := by
          rw [map_sub, sub_eq_zero]
          exact hq2
        exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hsub)
      have h3f : (3 : ZMod n) ^ n = 3 := base_three_fermat_of_popovych hdiv2
      by_cases hc2 : 2 ∣ r ∧ (2 : ZMod n) ^ n ≠ 2
      · exact h1 n r hn hnp hr hg hdiv1 hdiv2 (Or.inl hc2)
      · by_cases hc45 : 4 ∣ r ∧ (5 : ZMod n) ^ n ≠ 5
        · exact h1 n r hn hnp hr hg hdiv1 hdiv2 (Or.inr (Or.inl hc45))
        · by_cases hc41 : 4 ∣ r ∧ n % 4 = 1 ∧ ((-4 : ZMod n) ^ (n / 4)) ≠ 1
          · exact h1 n r hn hnp hr hg hdiv1 hdiv2 (Or.inr (Or.inr (Or.inl hc41)))
          · by_cases hc43 : 4 ∣ r ∧ n % 4 = 3 ∧ (2 : ZMod n) * ((-4 : ZMod n) ^ (n / 4)) ≠ -1
            · exact h1 n r hn hnp hr hg hdiv1 hdiv2 (Or.inr (Or.inr (Or.inr hc43)))
            · by_cases hc5 : 5 ∣ r ∧ (5 : ZMod n) ^ n ≠ 5
              · exact h2 n r hn hnp hr hg hdiv1 hdiv2 (Or.inl hc5)
              · by_cases hc11 : 5 ∣ r ∧ (11 : ZMod n) ^ n ≠ 11
                · exact h2 n r hn hnp hr hg hdiv1 hdiv2 (Or.inr hc11)
                · apply h3 n r hn hnp hr hr24 hg hdiv1 hdiv2 h3f
                  · intro h2r; by_contra hne; exact hc2 ⟨h2r, hne⟩
                  · intro h4r; by_contra hne; exact hc45 ⟨h4r, hne⟩
                  · intro h4r hm1; by_contra hne; exact hc41 ⟨h4r, hm1, hne⟩
                  · intro h4r hm3; by_contra hne; exact hc43 ⟨h4r, hm3, hne⟩
                  · intro h5r; by_contra hne; exact hc5 ⟨h5r, hne⟩
                  · intro h5r; by_contra hne; exact hc11 ⟨h5r, hne⟩

end OMA.R_AgrawalConjecture_agrawal_conjecture_variants_popovych_R3
