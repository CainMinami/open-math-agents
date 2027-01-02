-- Credit: @CainMinami
import OMAReductions.R_Erdos288_erdos_288_variants_k_intervals_R2_H2_R1

/-
# Proof of `Erdos288.erdos_288.variants.k_intervals.R2.H2.R1.H2`

For each fixed `K : ℕ`, we prove finiteness of all pairs of positive integer intervals
`[a, b]` and `[c, d]` whose harmonic sums add to a positive integer, satisfying the
two local prime tests `test`, and obeying the polynomial height bound
`max b d ≤ (min b d + 1) ^ K`.

By symmetry we assume `b ≤ d`, so `d ≤ (b + 1) ^ K`, and reduce finiteness to a uniform
upper bound `b ≤ B(K)`:
1. The overlapping (`c ≤ b`), short-lower (`b - a ≤ d - c`), long-upper (`b ≤ 2*(d - c + 1) + 1`),
   and short-lower-block (`b < 2*a`) cases are bounded by absolute constants using auxiliary
   Sylvester-Schur, ultrametric, and harmonic-sum lemmas reused from
   `reductions/Erdos288.erdos_288.R4.lean` (commit `1418b37bc5379afb9a57a1dd4076a3ab903c18a6`,
   @MBimrose / @ppleskov / @senamakel).
2. In the remaining open polynomial-height stratum (`2*a ≤ b < c ≤ d ≤ (b + 1)^K`,
   `d - c < b / 2`), every prime `p ∈ (b/2, b]` admits a partner `y ∈ [c, d]` and `t > 0`
   with `t * p^2 = c + p + (y - c)`. Covering `c ∈ [b^(3/2), b^(K'+1)]` by overlapping
   exponent bands `[r+1-1/(r-1), r+2-1/r]` for `2 ≤ r ≤ max K 2`, extracting `r + 1`
   well-spaced primes in `(b/2, b]` from a pure-integer central-binomial dyadic prime lower
   bound and pigeonhole, and evaluating an `(r+1) × (r+1)` integer rational-interpolation
   Vandermonde determinant forces a contradiction for all sufficiently large `b`.
-/

namespace E288Aux

open scoped BigOperators

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1418b37bc5379afb9a57a1dd4076a3ab903c18a6/reductions/Erdos288.erdos_288.R4.lean#L185-L208
/-- Upper bound: `H c d ≤ (d - c + 1) / c`. -/
lemma H_le (c d : ℕ) (hc : 1 ≤ c) (hcd : c ≤ d) :
    (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹) ≤ ((d - c + 1 : ℕ) : ℚ) / c := by
  have hcpos : (0 : ℚ) < c := by exact_mod_cast hc
  calc ∑ x ∈ Finset.Icc c d, ((x : ℚ))⁻¹ ≤ ∑ _x ∈ Finset.Icc c d, ((c : ℚ))⁻¹ := by
        apply Finset.sum_le_sum
        intro x hx
        rw [Finset.mem_Icc] at hx
        apply inv_anti₀ hcpos
        exact_mod_cast hx.1
    _ = ((d - c + 1 : ℕ) : ℚ) / c := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, div_eq_mul_inv]
        congr 2
        omega

lemma H_pos' (c d : ℕ) (hc : 1 ≤ c) (hcd : c ≤ d) :
    0 < (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹) := by
  apply Finset.sum_pos
  · intro x hx
    rw [Finset.mem_Icc] at hx
    have : (0 : ℚ) < x := by exact_mod_cast (show 0 < x by omega)
    exact inv_pos.mpr this
  · exact ⟨c, Finset.mem_Icc.mpr ⟨le_rfl, hcd⟩⟩


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1418b37bc5379afb9a57a1dd4076a3ab903c18a6/reductions/Erdos288.erdos_288.R4.lean#L281-L288
/-- The `ℕ+`-indexed interval sum equals the team's `H` on the underlying naturals. -/
lemma pnat_Icc_sum_eq_H (u v : ℕ+) :
    (∑ x ∈ Set.Icc u v, ((x : ℚ))⁻¹) = (∑ x ∈ Finset.Icc (u : ℕ) (v : ℕ), ((x : ℕ) : ℚ)⁻¹) := by
  rw [Set.toFinset_Icc]
  rw [← PNat.map_subtype_embedding_Icc]
  exact (Finset.sum_map (Finset.Icc u v) (Function.Embedding.subtype _)
    (fun x : ℕ => ((x : ℚ))⁻¹)).symm


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1418b37bc5379afb9a57a1dd4076a3ab903c18a6/reductions/Erdos288.erdos_288.R4.lean#L345-L1113
/-PART B: Sylvester–Schur, analytic part

VERBATIM EXCERPT (with the prime-counting function `pc k` unfolded in place) of the merged
asset `Erdos683.erdos_683.variant.sylvester_schur` (credit sw-7tq, senamakel; P. Erdős,
A theorem of Sylvester and Schur, J. London Math. Soc. 9 (1934), 282–288), as inlined in the
team's files.
-/

section inlinedPart

open Nat Finset

namespace SylvesterSchurOMA

/-- A prime `p` with `p ≤ k`, `N < 3p`, `N < p²` and `2k ≤ N` does not divide `N.choose k`. -/
lemma factorization_choose_eq_zero_of_third {p N k : ℕ} (hp : p.Prime) (hpk : p ≤ k)
    (h3 : N < 3 * p) (hsq : N < p ^ 2) (h2k : 2 * k ≤ N) :
    (N.choose k).factorization p = 0 := by
  have hkN : k ≤ N := by omega
  have hlog : Nat.log p N < 2 := Nat.log_lt_of_lt_pow (by omega) hsq
  rw [Nat.factorization_choose hp hkN hlog]
  have hk1 : k % p = k - p := by
    rw [Nat.mod_eq_sub_mod hpk, Nat.mod_eq_of_lt (by omega)]
  have hk2 : (N - k) % p = N - k - p := by
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi
  rw [Finset.mem_Ico] at hi
  have : i = 1 := by omega
  subst this
  simp only [pow_one, hk1, hk2]
  omega

/-- Under the hypothesis that every prime factor of `N.choose k` is at most `k`,
`N.choose k ≤ N ^ π(k)`. -/
lemma choose_le_pow_primeCounting {N k : ℕ} (hN : 0 < N) (hkN : k ≤ N)
    (H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k) :
    N.choose k ≤ N ^ ((Finset.range (k + 1)).filter Nat.Prime).card := by
  have hC : N.choose k ≠ 0 := (Nat.choose_pos hkN).ne'
  calc N.choose k = ∏ p ∈ (N.choose k).primeFactors, p ^ (N.choose k).factorization p :=
        (Nat.prod_factorization_pow_eq_self hC).symm
    _ ≤ ∏ _p ∈ (N.choose k).primeFactors, N :=
        Finset.prod_le_prod' fun p _ => Nat.pow_factorization_choose_le hN
    _ = N ^ (N.choose k).primeFactors.card := Finset.prod_const _
    _ ≤ N ^ ((Finset.range (k + 1)).filter Nat.Prime).card := by
        apply Nat.pow_le_pow_right hN
        apply Finset.card_le_card
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpk := H p hpp (Nat.dvd_of_mem_primeFactors hp)
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hpp⟩

/-- Counting bound: `N ^ k ≤ 2 ^ k * k! * N ^ π(k)` when no prime above `k` divides `N.choose k`. -/
lemma counting_bound {N k : ℕ} (h2k : 2 * k ≤ N) (hN : 0 < N)
    (H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k) :
    N ^ k ≤ 2 ^ k * k ! * N ^ ((Finset.range (k + 1)).filter Nat.Prime).card := by
  have h1 : (N + 1 - k) ^ k ≤ N.descFactorial k := Nat.pow_sub_le_descFactorial N k
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
  have h2 : N ≤ 2 * (N + 1 - k) := by omega
  calc N ^ k ≤ (2 * (N + 1 - k)) ^ k := Nat.pow_le_pow_left h2 k
    _ = 2 ^ k * (N + 1 - k) ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * (k ! * N.choose k) := Nat.mul_le_mul_left _ h1
    _ ≤ 2 ^ k * (k ! * N ^ ((Finset.range (k + 1)).filter Nat.Prime).card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (choose_le_pow_primeCounting hN (by omega) H))
    _ = 2 ^ k * k ! * N ^ ((Finset.range (k + 1)).filter Nat.Prime).card := by ring

/-- Upper bound when no prime above `k` divides `N.choose k`. -/
lemma choose_le_upper {N k : ℕ} (h2k : 2 * k ≤ N)
    (H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k) :
    N.choose k ≤ N ^ ((Finset.range (Nat.sqrt N + 1)).filter Nat.Prime).card
      * 4 ^ (min k (N / 3)) := by
  have hN : 0 < N ∨ N = 0 := by omega
  rcases hN with hN | hN
  swap
  · subst hN
    have : k = 0 := by omega
    subst this
    show 1 ≤ 0 ^ ((Finset.range (Nat.sqrt 0 + 1)).filter Nat.Prime).card * 4 ^ (min 0 (0 / 3))
    decide
  set f := (N.choose k).factorization with hf
  set m := min k (N / 3) with hm
  rw [← Nat.prod_pow_factorization_choose N k (by omega),
    ← Finset.prod_filter_mul_prod_filter_not (Finset.range (N + 1)) (· ≤ Nat.sqrt N)]
  apply Nat.mul_le_mul
  · -- small primes
    calc ∏ p ∈ (Finset.range (N + 1)).filter (· ≤ Nat.sqrt N), p ^ f p
        ≤ ∏ p ∈ (Finset.range (N + 1)).filter (· ≤ Nat.sqrt N), (if p.Prime then N else 1) := by
          apply Finset.prod_le_prod'
          intro p _
          split_ifs with hp
          · exact Nat.pow_factorization_choose_le hN
          · simp [hf, Nat.factorization_eq_zero_of_not_prime _ hp]
      _ = ∏ p ∈ ((Finset.range (N + 1)).filter (· ≤ Nat.sqrt N)).filter Nat.Prime, N :=
          (Finset.prod_filter _ _).symm
      _ = N ^ (((Finset.range (N + 1)).filter (· ≤ Nat.sqrt N)).filter Nat.Prime).card :=
          Finset.prod_const _
      _ ≤ N ^ ((Finset.range (Nat.sqrt N + 1)).filter Nat.Prime).card := by
          apply Nat.pow_le_pow_right hN
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
          exact ⟨by omega, hp.2⟩
  · -- large primes
    calc ∏ p ∈ (Finset.range (N + 1)).filter (fun p => ¬ p ≤ Nat.sqrt N), p ^ f p
        ≤ ∏ p ∈ (Finset.range (N + 1)).filter (fun p => ¬ p ≤ Nat.sqrt N),
            (if p.Prime ∧ p ≤ m then p else 1) := by
          apply Finset.prod_le_prod'
          intro p hpS
          simp only [Finset.mem_filter, Finset.mem_range] at hpS
          have hp1 : 1 ≤ p := by have := hpS.2; omega
          have hsq : N < p ^ 2 := by
            have := Nat.sqrt_lt'.1 (show Nat.sqrt N < p by omega)
            exact this
          have hle1 : f p ≤ 1 := Nat.factorization_choose_le_one hsq
          rcases Nat.eq_zero_or_pos (f p) with h0 | hpos
          · rw [h0, pow_zero]; split_ifs
            · exact hp1
            · exact le_refl 1
          · have hne : (N.choose k).factorization p ≠ 0 := by rw [← hf]; omega
            have hp : p.Prime := by
              by_contra hnp
              exact hne (Nat.factorization_eq_zero_of_not_prime _ hnp)
            have hdvd : p ∣ N.choose k := Nat.dvd_of_factorization_pos hne
            have hpk := H p hp hdvd
            have h3 : 3 * p ≤ N := by
              by_contra hlt
              have := factorization_choose_eq_zero_of_third hp hpk (by omega) hsq h2k
              rw [← hf] at this
              omega
            have hpm : p ≤ m := by
              rw [hm]; apply le_min hpk; omega
            have : f p = 1 := by omega
            rw [this, pow_one, if_pos ⟨hp, hpm⟩]
      _ = ∏ p ∈ ((Finset.range (N + 1)).filter (fun p => ¬ p ≤ Nat.sqrt N)).filter
            (fun p => p.Prime ∧ p ≤ m), p := (Finset.prod_filter _ _).symm
      _ ≤ ∏ p ∈ (Finset.range (m + 1)).filter Nat.Prime, p := by
          apply Finset.prod_le_prod_of_subset_of_one_le'
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
            exact ⟨by omega, hp.2.1⟩
          · intro p hp _
            simp only [Finset.mem_filter] at hp
            exact hp.2.one_lt.le
      _ = primorial m := rfl
      _ ≤ 4 ^ m := primorial_le_four_pow m

/-- Lower bound: `4^k N^k ≤ 2k (2k)^k * N.choose k` for `2k ≤ N`. -/
lemma lower_bound {N k : ℕ} (hk : 0 < k) (h2k : 2 * k ≤ N) :
    4 ^ k * N ^ k ≤ 2 * k * (2 * k) ^ k * N.choose k := by
  have key : (2 * k).descFactorial k * N ^ k ≤ N.descFactorial k * (2 * k) ^ k := by
    have e1 : N ^ k = ∏ _i ∈ Finset.range k, N := by simp
    have e2 : (2 * k) ^ k = ∏ _i ∈ Finset.range k, (2 * k) := by simp
    rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range, e1, e2,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro i hi
    rw [Finset.mem_range] at hi
    obtain ⟨a, ha⟩ : ∃ a, 2 * k = a + i := ⟨2 * k - i, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, N = b + i := ⟨N - i, by omega⟩
    have hab : a ≤ b := by omega
    rw [ha, hb, Nat.add_sub_cancel, Nat.add_sub_cancel]
    nlinarith
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    mul_assoc, mul_assoc] at key
  have key' := Nat.le_of_mul_le_mul_left key (Nat.factorial_pos k)
  have h4 := Nat.four_pow_le_two_mul_self_mul_centralBinom k hk
  rw [Nat.centralBinom_eq_two_mul_choose] at h4
  calc 4 ^ k * N ^ k ≤ 2 * k * (2 * k).choose k * N ^ k := Nat.mul_le_mul_right _ h4
    _ = 2 * k * ((2 * k).choose k * N ^ k) := by ring
    _ ≤ 2 * k * (N.choose k * (2 * k) ^ k) := Nat.mul_le_mul_left _ key'
    _ = 2 * k * (2 * k) ^ k * N.choose k := by ring

lemma pc_eq_count (x : ℕ) :
    ((Finset.range (x + 1)).filter Nat.Prime).card = Nat.count Nat.Prime (x + 1) := by
  rw [Nat.count_eq_card_filter_range]

lemma pc_wheel {x : ℕ} (hx : 30 ≤ x) :
    ((Finset.range (x + 1)).filter Nat.Prime).card ≤ 10 + 8 * ((x - 30) / 30 + 1) := by
  rw [pc_eq_count]
  have h := Nat.primeCounting'_add_le (a := 30) (k := 31) (by norm_num) (by norm_num) (x - 30)
  have h31 : Nat.primeCounting' 31 = 10 := by decide
  have ht : Nat.totient 30 = 8 := by decide
  rw [h31, ht] at h
  have : 31 + (x - 30) = x + 1 := by omega
  rw [this] at h
  exact h

set_option maxRecDepth 100000 in
lemma three_pc_lt {k : ℕ} (hk : 34 ≤ k) : 3 * ((Finset.range (k + 1)).filter Nat.Prime).card < k := by
  rcases lt_or_ge k 160 with h | h
  · have key : ∀ k < 160, 34 ≤ k → 3 * ((Finset.range (k + 1)).filter Nat.Prime).card < k := by
      decide
    exact key k h hk
  · have := pc_wheel (x := k) (by omega)
    omega

lemma not_large_region {N k : ℕ} (hk : 34 ≤ k) (h2k : 2 * k ≤ N)
    (H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k) : N ^ 2 < (2 * k) ^ 3 := by
  by_contra hge'
  have hge := not_lt.1 hge'
  have hN : 0 < N := by omega
  have hc := counting_bound h2k hN H
  have h3 := three_pc_lt hk
  set pk := ((Finset.range (k + 1)).filter Nat.Prime).card with hpkdef
  have hpk : pk ≤ k := by omega
  have hfac : k ! ≤ k ^ k := Nat.factorial_le_pow k
  have h1 : N ^ (k - pk) * N ^ pk ≤ (2 * k) ^ k * N ^ pk := by
    rw [← pow_add, Nat.sub_add_cancel hpk, mul_pow]
    calc N ^ k ≤ 2 ^ k * k ! * N ^ pk := hc
      _ ≤ 2 ^ k * k ^ k * N ^ pk := by gcongr
  have h2 : N ^ (k - pk) ≤ (2 * k) ^ k :=
    Nat.le_of_mul_le_mul_right h1 (by positivity)
  have h4 : ((2 * k) ^ 3) ^ (k - pk) ≤ (N ^ 2) ^ (k - pk) := Nat.pow_le_pow_left hge _
  have h5 : (N ^ 2) ^ (k - pk) ≤ ((2 * k) ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact Nat.pow_le_pow_left h2 2
  rw [← pow_mul, ← pow_mul] at h4
  rw [← pow_mul, ← pow_mul] at h5
  have h6 : (2 * k) ^ (3 * (k - pk)) ≤ (2 * k) ^ (k * 2) := le_trans h4 h5
  have h7 := (Nat.pow_le_pow_iff_right (show 1 < 2 * k by omega)).1 h6
  omega

lemma poly1 : ∀ j ≥ 14, 48 * (j + 3) ^ 2 ≤ 2 ^ j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have e : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
    have h : (j + 1 + 3) ^ 2 ≤ 2 * (j + 3) ^ 2 := by nlinarith
    rw [e]; linarith

lemma poly2 : ∀ j ≥ 14, 32 * (j + 4) ^ 2 ≤ 2 ^ j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have e : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
    have h : (j + 1 + 4) ^ 2 ≤ 2 * (j + 4) ^ 2 := by nlinarith
    rw [e]; linarith

lemma poly3 : ∀ j ≥ 14, 128 * (j + 8) ^ 2 ≤ 4 * 2 ^ j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have e : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
    have h : (j + 1 + 8) ^ 2 ≤ 2 * (j + 8) ^ 2 := by nlinarith
    rw [e]; linarith

lemma poly4 : ∀ j ≥ 14, 8 * (3 * j + 6) ^ 4 ≤ 50625 * 2 ^ j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have e : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
    have h16 : 16 * (3 * (j + 1) + 6) ≤ 17 * (3 * j + 6) := by omega
    have h4 := Nat.pow_le_pow_left h16 4
    rw [mul_pow, mul_pow] at h4
    norm_num at h4
    rw [e]
    generalize (3 * (j + 1) + 6) ^ 4 = y at h4 ⊢
    generalize (3 * j + 6) ^ 4 = x at h4 ih
    generalize 2 ^ j = P at ih ⊢
    omega

/-- `2^(k/4) * 4^k ≤ 5^k`. -/
lemma five_pow (k : ℕ) : 2 ^ (k / 4) * 4 ^ k ≤ 5 ^ k := by
  obtain ⟨q, t, ht, rfl⟩ : ∃ q t, t < 4 ∧ k = 4 * q + t := ⟨k / 4, k % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod k 4).symm⟩
  have hq : (4 * q + t) / 4 = q := by omega
  rw [hq, pow_add, pow_add, pow_mul, pow_mul]
  have h1 : 2 ^ q * (4 ^ 4) ^ q ≤ (5 ^ 4) ^ q := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) q
  have h2 : 4 ^ t ≤ 5 ^ t := Nat.pow_le_pow_left (by norm_num) t
  calc 2 ^ q * ((4 ^ 4) ^ q * 4 ^ t) = (2 ^ q * (4 ^ 4) ^ q) * 4 ^ t := by ring
    _ ≤ (5 ^ 4) ^ q * 5 ^ t := Nat.mul_le_mul h1 h2

/-- `2^(k/2) * 2^k ≤ 3^k`. -/
lemma three_pow (k : ℕ) : 2 ^ (k / 2) * 2 ^ k ≤ 3 ^ k := by
  obtain ⟨q, t, ht, rfl⟩ : ∃ q t, t < 2 ∧ k = 2 * q + t := ⟨k / 2, k % 2, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod k 2).symm⟩
  have hq : (2 * q + t) / 2 = q := by omega
  rw [hq, pow_add, pow_add, pow_mul, pow_mul]
  have h1 : 2 ^ q * (2 ^ 2) ^ q ≤ (3 ^ 2) ^ q := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) q
  have h2 : 2 ^ t ≤ 3 ^ t := Nat.pow_le_pow_left (by norm_num) t
  calc 2 ^ q * ((2 ^ 2) ^ q * 2 ^ t) = (2 ^ q * (2 ^ 2) ^ q) * 2 ^ t := by ring
    _ ≤ (3 ^ 2) ^ q * 3 ^ t := Nat.mul_le_mul h1 h2

lemma aux_lin (j : ℕ) : 114 * j + 228 ≤ 48 * (j + 3) ^ 2 := by nlinarith

lemma four_pow_eq (k : ℕ) : 4 ^ k = 2 ^ k * 2 ^ k := by
  rw [← mul_pow]; norm_num

lemma middle_region {N k : ℕ} (hk : 2 ^ 14 ≤ k) (h2k : 2 * k ≤ N) (hsm : N ^ 2 < (2 * k) ^ 3)
    (H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k) : False := by
  have hk' : 16384 ≤ k := by norm_num at hk; exact hk
  have hk0 : 0 < k := by omega
  have hN0 : 0 < N := by omega
  set j := Nat.log 2 k with hjdef
  have hj14 : 14 ≤ j := Nat.le_log_of_pow_le (by norm_num) hk
  have hjk : 2 ^ j ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hkj : k < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  set r := Nat.sqrt N with hrdef
  have hr2 : r ^ 2 ≤ N := Nat.sqrt_le' N
  have hr30 : 30 ≤ r := Nat.le_sqrt'.2 (by omega)
  set s := ((Finset.range (r + 1)).filter Nat.Prime).card with hsdef
  have hs : s ≤ 18 + r / 3 := by have := pc_wheel hr30; omega
  set L := Nat.log 2 N + 1 with hLdef
  have hNL : N < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) N
  have hLb : ∀ e, N < 2 ^ e → L ≤ e := fun e he => by
    have := Nat.log_lt_of_lt_pow (by omega : N ≠ 0) he
    omega
  have hup : 2 * k * N ^ s < 2 ^ (L * (s + 1)) := by
    have h1 : 2 * k < 2 ^ L := by omega
    have h2 : N ^ s ≤ (2 ^ L) ^ s := Nat.pow_le_pow_left hNL.le s
    calc 2 * k * N ^ s < 2 ^ L * (2 ^ L) ^ s :=
          Nat.mul_lt_mul_of_lt_of_le h1 h2 (by positivity)
      _ = 2 ^ (L * (s + 1)) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hLs : L * (s + 1) ≤ 19 * L + L * r / 3 := by
    calc L * (s + 1) ≤ L * (19 + r / 3) := Nat.mul_le_mul_left _ (by omega)
      _ = 19 * L + L * (r / 3) := by ring
      _ ≤ 19 * L + L * r / 3 := by
          have := Nat.mul_div_le_mul_div_assoc L r 3
          omega
  have fin : ∀ E, 2 ^ E ≤ 2 * k * N ^ s → L * (s + 1) ≤ E → False := fun E h1 h2 => by
    have h3 := lt_of_le_of_lt h1 hup
    have h4 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h3
    omega
  have hstar : 4 ^ k * N ^ k ≤ 2 * k * (2 * k) ^ k * (N ^ s * 4 ^ (min k (N / 3))) :=
    le_trans (lower_bound hk0 h2k) (Nat.mul_le_mul_left _ (choose_le_upper h2k H))
  have hb : N ^ k ≤ 2 * k * (2 * k) ^ k * N ^ s := by
    have hm4 : 4 ^ (min k (N / 3)) ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) (min_le_left _ _)
    have h1 : N ^ k * 4 ^ k ≤ (2 * k * (2 * k) ^ k * N ^ s) * 4 ^ k := by
      calc N ^ k * 4 ^ k = 4 ^ k * N ^ k := by ring
        _ ≤ 2 * k * (2 * k) ^ k * (N ^ s * 4 ^ (min k (N / 3))) := hstar
        _ ≤ 2 * k * (2 * k) ^ k * (N ^ s * 4 ^ k) := by gcongr
        _ = (2 * k * (2 * k) ^ k * N ^ s) * 4 ^ k := by ring
    exact Nat.le_of_mul_le_mul_right h1 (by positivity)
  have hkk : 0 < k ^ k := by positivity
  rcases lt_or_ge N (3 * k) with hN3 | hN3
  · -- `N < 3k`
    have hL3 : L ≤ j + 3 := hLb _ (by
      have : 2 ^ (j + 3) = 8 * 2 ^ j := by ring
      have : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
      omega)
    have hLr : 4 * (L * r) ≤ k := by
      have : (4 * (L * r)) ^ 2 ≤ k ^ 2 := by
        calc (4 * (L * r)) ^ 2 = 16 * L ^ 2 * r ^ 2 := by ring
          _ ≤ 16 * (j + 3) ^ 2 * (3 * k) := by gcongr; omega
          _ = 48 * (j + 3) ^ 2 * k := by ring
          _ ≤ 2 ^ j * k := Nat.mul_le_mul_right _ (poly1 j hj14)
          _ ≤ k * k := Nat.mul_le_mul_right _ hjk
          _ = k ^ 2 := by ring
      exact (Nat.pow_le_pow_iff_left (by norm_num)).1 this
    have hL456 : 456 * L ≤ k := by have := poly1 j hj14; nlinarith
    rcases le_or_gt (2 * N) (5 * k) with h5 | h5
    · -- `2N ≤ 5k`
      have hm : min k (N / 3) = N / 3 := min_eq_right (by omega)
      rw [hm] at hstar
      have h1 : 4 ^ k * N ^ k ≤ (2 * k * N ^ s * 4 ^ (N / 3)) * N ^ k := by
        calc 4 ^ k * N ^ k ≤ 2 * k * (2 * k) ^ k * (N ^ s * 4 ^ (N / 3)) := hstar
          _ ≤ 2 * k * N ^ k * (N ^ s * 4 ^ (N / 3)) := by gcongr
          _ = (2 * k * N ^ s * 4 ^ (N / 3)) * N ^ k := by ring
      have h2 : 4 ^ k ≤ 2 * k * N ^ s * 4 ^ (N / 3) :=
        Nat.le_of_mul_le_mul_right h1 (by positivity)
      have h3 : 4 ^ (k - N / 3) * 4 ^ (N / 3) ≤ (2 * k * N ^ s) * 4 ^ (N / 3) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]; exact h2
      have h4 := Nat.le_of_mul_le_mul_right h3 (by positivity)
      have h5' : 2 ^ (2 * (k - N / 3)) ≤ 2 * k * N ^ s := by
        rw [pow_mul]; norm_num; exact h4
      apply fin _ h5'
      generalize L * (s + 1) = A at hLs ⊢
      generalize L * r = B at hLs hLr
      omega
    · -- `5k < 2N < 6k`
      have h1 : 5 ^ k * k ^ k ≤ (2 * k * 4 ^ k * N ^ s) * k ^ k := by
        calc 5 ^ k * k ^ k = (5 * k) ^ k := (mul_pow _ _ _).symm
          _ ≤ (2 * N) ^ k := Nat.pow_le_pow_left (by omega) k
          _ = 2 ^ k * N ^ k := mul_pow _ _ _
          _ ≤ 2 ^ k * (2 * k * (2 * k) ^ k * N ^ s) := Nat.mul_le_mul_left _ hb
          _ = (2 * k * 4 ^ k * N ^ s) * k ^ k := by rw [mul_pow, four_pow_eq]; ring
      have h2 := Nat.le_of_mul_le_mul_right h1 hkk
      have h3 : 2 ^ (k / 4) * 4 ^ k ≤ (2 * k * N ^ s) * 4 ^ k := by
        calc 2 ^ (k / 4) * 4 ^ k ≤ 5 ^ k := five_pow k
          _ ≤ 2 * k * 4 ^ k * N ^ s := h2
          _ = (2 * k * N ^ s) * 4 ^ k := by ring
      apply fin _ (Nat.le_of_mul_le_mul_right h3 (by positivity))
      generalize L * (s + 1) = A at hLs ⊢
      generalize L * r = B at hLs hLr
      omega
  · -- `N ≥ 3k`
    rcases lt_or_ge N (8 * k) with h8 | h8
    · have hL4 : L ≤ j + 4 := hLb _ (by
        have : 2 ^ (j + 4) = 16 * 2 ^ j := by ring
        have : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
        omega)
      have hLr : 2 * (L * r) ≤ k := by
        have : (2 * (L * r)) ^ 2 ≤ k ^ 2 := by
          calc (2 * (L * r)) ^ 2 = 4 * L ^ 2 * r ^ 2 := by ring
            _ ≤ 4 * (j + 4) ^ 2 * (8 * k) := by gcongr; omega
            _ = 32 * (j + 4) ^ 2 * k := by ring
            _ ≤ 2 ^ j * k := Nat.mul_le_mul_right _ (poly2 j hj14)
            _ ≤ k * k := Nat.mul_le_mul_right _ hjk
            _ = k ^ 2 := by ring
        exact (Nat.pow_le_pow_iff_left (by norm_num)).1 this
      have hL114 : 114 * L ≤ k := by have := poly2 j hj14; nlinarith
      have h1 : 2 ^ (k / 2) * 2 ^ k * 2 ^ k * k ^ k ≤ ((2 * k * N ^ s) * 2 ^ k * 2 ^ k) * k ^ k := by
        calc 2 ^ (k / 2) * 2 ^ k * 2 ^ k * k ^ k ≤ 3 ^ k * 2 ^ k * k ^ k := by
              gcongr; exact three_pow k
          _ = (6 * k) ^ k := by rw [mul_pow, show (6 : ℕ) = 3 * 2 by norm_num, mul_pow]
          _ ≤ (2 * N) ^ k := Nat.pow_le_pow_left (by omega) k
          _ = 2 ^ k * N ^ k := mul_pow _ _ _
          _ ≤ 2 ^ k * (2 * k * (2 * k) ^ k * N ^ s) := Nat.mul_le_mul_left _ hb
          _ = ((2 * k * N ^ s) * 2 ^ k * 2 ^ k) * k ^ k := by rw [mul_pow]; ring
      have h2 := Nat.le_of_mul_le_mul_right h1 hkk
      have h3 := Nat.le_of_mul_le_mul_right h2 (by positivity)
      have h4 := Nat.le_of_mul_le_mul_right h3 (by positivity)
      apply fin _ h4
      generalize L * (s + 1) = A at hLs ⊢
      generalize L * r = B at hLs hLr
      omega
    rcases lt_or_ge N (128 * k) with h128 | h128
    · have hL8 : L ≤ j + 8 := hLb _ (by
        have : 2 ^ (j + 8) = 256 * 2 ^ j := by ring
        have : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
        omega)
      have hLr : L * r ≤ 2 * k := by
        have : (L * r) ^ 2 ≤ (2 * k) ^ 2 := by
          calc (L * r) ^ 2 = L ^ 2 * r ^ 2 := by ring
            _ ≤ (j + 8) ^ 2 * (128 * k) := by gcongr; omega
            _ = 128 * (j + 8) ^ 2 * k := by ring
            _ ≤ 4 * 2 ^ j * k := Nat.mul_le_mul_right _ (poly3 j hj14)
            _ ≤ 4 * k * k := by gcongr
            _ = (2 * k) ^ 2 := by ring
        exact (Nat.pow_le_pow_iff_left (by norm_num)).1 this
      have hL19 : 19 * L ≤ k := by have := poly3 j hj14; nlinarith
      have h1 : 4 ^ k * 2 ^ k * k ^ k ≤ ((2 * k * N ^ s) * 2 ^ k) * k ^ k := by
        calc 4 ^ k * 2 ^ k * k ^ k = (8 * k) ^ k := by
              rw [mul_pow, show (8 : ℕ) = 4 * 2 by norm_num, mul_pow]
          _ ≤ N ^ k := Nat.pow_le_pow_left (by omega) k
          _ ≤ 2 * k * (2 * k) ^ k * N ^ s := hb
          _ = ((2 * k * N ^ s) * 2 ^ k) * k ^ k := by rw [mul_pow]; ring
      have h2 := Nat.le_of_mul_le_mul_right h1 hkk
      have h3 := Nat.le_of_mul_le_mul_right h2 (by positivity)
      have h4 : 2 ^ (2 * k) ≤ 2 * k * N ^ s := by rw [pow_mul]; norm_num; exact h3
      apply fin _ h4
      generalize L * (s + 1) = A at hLs ⊢
      generalize L * r = B at hLs hLr
      omega
    · have hL6 : L ≤ 3 * j + 6 := hLb _ (by
        have e1 : (2 * k) ^ 3 < (2 ^ (j + 2)) ^ 3 := by
          apply Nat.pow_lt_pow_left _ (by norm_num)
          have : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
          omega
        have e2 : (2 ^ (j + 2)) ^ 3 = 2 ^ (3 * j + 6) := by rw [← pow_mul]; ring_nf
        have e3 : N ≤ N ^ 2 := by nlinarith
        omega)
      have hLr : L * r ≤ 15 * k := by
        have : (L * r) ^ 4 ≤ (15 * k) ^ 4 := by
          calc (L * r) ^ 4 = L ^ 4 * (r ^ 2) ^ 2 := by ring
            _ ≤ (3 * j + 6) ^ 4 * N ^ 2 := by gcongr
            _ ≤ (3 * j + 6) ^ 4 * (2 * k) ^ 3 := by gcongr
            _ = 8 * (3 * j + 6) ^ 4 * k ^ 3 := by ring
            _ ≤ 50625 * 2 ^ j * k ^ 3 := Nat.mul_le_mul_right _ (poly4 j hj14)
            _ ≤ 50625 * k * k ^ 3 := by gcongr
            _ = (15 * k) ^ 4 := by ring
        exact (Nat.pow_le_pow_iff_left (by norm_num)).1 this
      have hL38 : 38 * L ≤ k := by
        have h1 := poly1 j hj14
        have h2 : 114 * j + 228 ≤ 48 * (j + 3) ^ 2 := aux_lin j
        omega
      have h1 : 64 ^ k * 2 ^ k * k ^ k ≤ ((2 * k * N ^ s) * 2 ^ k) * k ^ k := by
        calc 64 ^ k * 2 ^ k * k ^ k = (128 * k) ^ k := by
              rw [mul_pow, show (128 : ℕ) = 64 * 2 by norm_num, mul_pow]
          _ ≤ N ^ k := Nat.pow_le_pow_left h128 k
          _ ≤ 2 * k * (2 * k) ^ k * N ^ s := hb
          _ = ((2 * k * N ^ s) * 2 ^ k) * k ^ k := by rw [mul_pow]; ring
      have h2 := Nat.le_of_mul_le_mul_right h1 hkk
      have h3 := Nat.le_of_mul_le_mul_right h2 (by positivity)
      have h4 : 2 ^ (6 * k) ≤ 2 * k * N ^ s := by
        have e : (64 : ℕ) = 2 ^ 6 := by norm_num
        rw [e, ← pow_mul] at h3; exact h3
      apply fin _ h4
      generalize L * (s + 1) = A at hLs ⊢
      generalize L * r = B at hLs hLr
      omega

/-- **Sylvester–Schur for `k ≥ 2^14`** (wrapper around the asset's two analytic regions). -/
theorem sylvester_large (k N : ℕ) (hk : 2 ^ 14 ≤ k) (h2k : 2 * k ≤ N) :
    ∃ p, p.Prime ∧ k < p ∧ p ∣ N.choose k := by
  by_contra hcon
  have H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k := fun p hp hd => by
    by_contra h
    exact hcon ⟨p, hp, by omega, hd⟩
  have hk34 : 34 ≤ k := le_trans (by norm_num) hk
  have hsm := not_large_region hk34 h2k H
  exact middle_region hk h2k hsm H

end SylvesterSchurOMA

end inlinedPart

/-PART C: Sylvester–Schur in the range `2k ≤ N < 3k`, overlap bound, `target_of_bounded` -/

namespace Erdos288NL2

/-- For `2 ≤ N < 65789` there is a prime `p ≤ N` with `2N < 3p` (the team's 27-prime chain
`2, 3, 5, 7, 11, 17, …, 43867, 65789`, each entry at most `3/2` (plus `1/2`) times the previous,
unrolled into an explicit case split). -/
lemma small_prime (N : ℕ) (h2 : 2 ≤ N) (hN : N < 65789) :
    ∃ p, p.Prime ∧ p ≤ N ∧ 2 * N < 3 * p := by
  have key : ∀ p q : ℕ, p.Prime → 2 * q ≤ 3 * p + 1 → p ≤ N → N < q →
      ∃ p, p.Prime ∧ p ≤ N ∧ 2 * N < 3 * p :=
    fun p q hp hpq h1 h2 => ⟨p, hp, h1, by omega⟩
  rcases lt_or_ge N 3 with h | g1
  · exact key 2 3 (by norm_num) (by norm_num) h2 h
  rcases lt_or_ge N 5 with h | g2
  · exact key 3 5 (by norm_num) (by norm_num) g1 h
  rcases lt_or_ge N 7 with h | g3
  · exact key 5 7 (by norm_num) (by norm_num) g2 h
  rcases lt_or_ge N 11 with h | g4
  · exact key 7 11 (by norm_num) (by norm_num) g3 h
  rcases lt_or_ge N 17 with h | g5
  · exact key 11 17 (by norm_num) (by norm_num) g4 h
  rcases lt_or_ge N 23 with h | g6
  · exact key 17 23 (by norm_num) (by norm_num) g5 h
  rcases lt_or_ge N 31 with h | g7
  · exact key 23 31 (by norm_num) (by norm_num) g6 h
  rcases lt_or_ge N 47 with h | g8
  · exact key 31 47 (by norm_num) (by norm_num) g7 h
  rcases lt_or_ge N 71 with h | g9
  · exact key 47 71 (by norm_num) (by norm_num) g8 h
  rcases lt_or_ge N 107 with h | g10
  · exact key 71 107 (by norm_num) (by norm_num) g9 h
  rcases lt_or_ge N 157 with h | g11
  · exact key 107 157 (by norm_num) (by norm_num) g10 h
  rcases lt_or_ge N 233 with h | g12
  · exact key 157 233 (by norm_num) (by norm_num) g11 h
  rcases lt_or_ge N 349 with h | g13
  · exact key 233 349 (by norm_num) (by norm_num) g12 h
  rcases lt_or_ge N 523 with h | g14
  · exact key 349 523 (by norm_num) (by norm_num) g13 h
  rcases lt_or_ge N 773 with h | g15
  · exact key 523 773 (by norm_num) (by norm_num) g14 h
  rcases lt_or_ge N 1153 with h | g16
  · exact key 773 1153 (by norm_num) (by norm_num) g15 h
  rcases lt_or_ge N 1723 with h | g17
  · exact key 1153 1723 (by norm_num) (by norm_num) g16 h
  rcases lt_or_ge N 2579 with h | g18
  · exact key 1723 2579 (by norm_num) (by norm_num) g17 h
  rcases lt_or_ge N 3863 with h | g19
  · exact key 2579 3863 (by norm_num) (by norm_num) g18 h
  rcases lt_or_ge N 5791 with h | g20
  · exact key 3863 5791 (by norm_num) (by norm_num) g19 h
  rcases lt_or_ge N 8681 with h | g21
  · exact key 5791 8681 (by norm_num) (by norm_num) g20 h
  rcases lt_or_ge N 13009 with h | g22
  · exact key 8681 13009 (by norm_num) (by norm_num) g21 h
  rcases lt_or_ge N 19507 with h | g23
  · exact key 13009 19507 (by norm_num) (by norm_num) g22 h
  rcases lt_or_ge N 29251 with h | g24
  · exact key 19507 29251 (by norm_num) (by norm_num) g23 h
  rcases lt_or_ge N 43867 with h | g25
  · exact key 29251 43867 (by norm_num) (by norm_num) g24 h
  · exact key 43867 65789 (by norm_num) (by norm_num) g25 hN

/-- **Sylvester–Schur for `2k ≤ N < 3k`**: some element of `[N-k+1, N]` has a prime factor
exceeding `k`. -/
theorem syl_light (k N : ℕ) (hk : 1 ≤ k) (h2k : 2 * k ≤ N) (h3k : N < 3 * k) :
    ∃ p, p.Prime ∧ k < p ∧ ∃ x ∈ Finset.Icc (N - k + 1) N, p ∣ x := by
  rcases lt_or_ge k 16384 with hks | hkl
  · obtain ⟨p, hp, hpN, hlt⟩ := small_prime N (by omega) (by omega)
    exact ⟨p, hp, by omega, p, Finset.mem_Icc.mpr ⟨by omega, hpN⟩, dvd_refl p⟩
  · by_contra hcon
    have H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k := by
      intro p hp hd
      by_contra hpk
      apply hcon
      refine ⟨p, hp, by omega, ?_⟩
      have hdvd : p ∣ N.descFactorial k := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        exact dvd_mul_of_dvd_right hd _
      rw [Nat.descFactorial_eq_prod_range] at hdvd
      obtain ⟨i, hi, hpi⟩ := ((hp.prime).dvd_finsetProd_iff (fun i => N - i)).mp hdvd
      rw [Finset.mem_range] at hi
      exact ⟨N - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hpi⟩
    have hsm : N ^ 2 < (2 * k) ^ 3 := by
      have h1 : N ^ 2 < (3 * k) ^ 2 := Nat.pow_lt_pow_left h3k (by norm_num)
      have h2 : (3 * k) ^ 2 ≤ (2 * k) ^ 3 := by nlinarith
      omega
    exact SylvesterSchurOMA.middle_region (by norm_num; omega) h2k hsm H

/-Ultrametric engine -/

section engine

variable {p : ℕ} [hp : Fact p.Prime]

/-- A finite sum of positive rationals whose `p`-adic valuations all exceed `c` has
`p`-adic valuation exceeding `c`. -/
theorem lt_padicValRat_sum {F : ℕ → ℚ} {c : ℤ} :
    ∀ s : Finset ℕ, (∀ i ∈ s, 0 < F i) → (∀ i ∈ s, c < padicValRat p (F i)) →
      s.Nonempty → c < padicValRat p (∑ i ∈ s, F i) := by
  intro s
  induction s using Finset.cons_induction with
  | empty => intro _ _ hne; exact (hne.ne_empty rfl).elim
  | cons a S ha ih =>
    intro hpos h hne
    rw [Finset.cons_eq_insert] at hpos h ⊢
    rw [Finset.sum_insert ha]
    have hposS : ∀ i ∈ S, 0 < F i := fun i hi => hpos i (Finset.mem_insert_of_mem hi)
    have ha_pos : 0 < F a := hpos a (Finset.mem_insert_self a S)
    have ha_val : c < padicValRat p (F a) := h a (Finset.mem_insert_self a S)
    rcases S.eq_empty_or_nonempty with he | hS
    · rw [he, Finset.sum_empty, add_zero]; exact ha_val
    · have hSval : c < padicValRat p (∑ i ∈ S, F i) :=
        ih hposS (fun i hi => h i (Finset.mem_insert_of_mem hi)) hS
      have hSpos : 0 < ∑ i ∈ S, F i := Finset.sum_pos hposS hS
      have hne0 : F a + ∑ i ∈ S, F i ≠ 0 := (add_pos ha_pos hSpos).ne'
      exact lt_of_lt_of_le (lt_min ha_val hSval) (padicValRat.min_le_padicValRat_add hne0)

/-- The ultrametric lemma with a unique minimum: if one term has strictly smaller
`p`-adic valuation than all the others, the sum has the valuation of that term. -/
theorem padicValRat_sum_of_unique_min {F : ℕ → ℚ} {s : Finset ℕ} {j : ℕ}
    (hj : j ∈ s) (hpos : ∀ i ∈ s, 0 < F i)
    (hmin : ∀ i ∈ s, i ≠ j → padicValRat p (F j) < padicValRat p (F i)) :
    padicValRat p (∑ i ∈ s, F i) = padicValRat p (F j) := by
  have hFj : F j ≠ 0 := (hpos j hj).ne'
  rw [← Finset.insert_erase hj, Finset.sum_insert (Finset.notMem_erase j s)]
  rcases (s.erase j).eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty, add_zero]
  · have hpos' : ∀ i ∈ s.erase j, 0 < F i := fun i hi => hpos i (Finset.mem_of_mem_erase hi)
    have hlt : padicValRat p (F j) < padicValRat p (∑ i ∈ s.erase j, F i) :=
      lt_padicValRat_sum (s.erase j) hpos'
        (fun i hi => hmin i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)) hne
    have hsum_pos : 0 < ∑ i ∈ s.erase j, F i := Finset.sum_pos hpos' hne
    exact padicValRat.add_eq_of_lt (add_pos_of_pos_of_nonneg (hpos j hj) hsum_pos.le).ne'
      hFj hsum_pos.ne' hlt

end engine

/-- In a block `[lo,hi]` of length `< D`, `D > 0`, at most one element is divisible by `D`. -/
theorem eq_of_dvd_of_mem_Icc {lo hi D u v : ℕ} (hu : u ∈ Finset.Icc lo hi)
    (hv : v ∈ Finset.Icc lo hi) (_hD : 0 < D) (hshort : hi - lo < D)
    (hdu : D ∣ u) (hdv : D ∣ v) : u = v := by
  rw [Finset.mem_Icc] at hu hv
  rcases le_total u v with h | h
  · have hsub : D ∣ v - u := Nat.dvd_sub hdv hdu
    have h0 : v - u = 0 := Nat.eq_zero_of_dvd_of_lt hsub (by omega)
    omega
  · have hsub : D ∣ u - v := Nat.dvd_sub hdu hdv
    have h0 : u - v = 0 := Nat.eq_zero_of_dvd_of_lt hsub (by omega)
    omega

/-The overlapping case is bounded, unconditionally -/

/-- `H a b` as a sum over a larger window `[u,e] ⊇ [a,b]`. -/
lemma H_eq_window (a b u e : ℕ) (hu : u ≤ a) (he : b ≤ e) :
    (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹)
      = ∑ y ∈ Finset.Icc u e, (if y ∈ Finset.Icc a b then ((y : ℚ))⁻¹ else 0) := by
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.Icc_subset_Icc hu he)]
  try rfl

/-- If an odd prime divides exactly one element of the union `[u,e]` of two intersecting
blocks, their reciprocal sums cannot add up to a natural number. -/
theorem overlap_contra (a b c d N p x : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (ha : 1 ≤ a) (_hab : a ≤ b) (hc : 1 ≤ c) (_hcd : c ≤ d) (hint : max a c ≤ min b d)
    (hsum : (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
      = (N : ℚ))
    (hx : x ∈ Finset.Icc (min a c) (max b d)) (hpx : p ∣ x)
    (huniq : ∀ y ∈ Finset.Icc (min a c) (max b d), y ≠ x → ¬ p ∣ y) : False := by
  set u := min a c with hu
  set e := max b d with he
  let F : ℕ → ℚ := fun y => (if y ∈ Finset.Icc a b then ((y : ℚ))⁻¹ else 0) +
    (if y ∈ Finset.Icc c d then ((y : ℚ))⁻¹ else 0)
  have hsplit : (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
      = ∑ y ∈ Finset.Icc u e, F y := by
    rw [H_eq_window a b u e (by omega) (by omega), H_eq_window c d u e (by omega) (by omega),
      ← Finset.sum_add_distrib]
  -- each term is `μ / y` with `μ ∈ {1, 2}`
  have hF : ∀ y ∈ Finset.Icc u e, 0 < F y ∧ padicValRat p (F y) = -(padicValNat p y : ℤ) := by
    intro y hy
    rw [Finset.mem_Icc] at hy
    have hy0 : (0 : ℚ) < y := by exact_mod_cast (show 0 < y by omega)
    have hinv : 0 < ((y : ℚ))⁻¹ := inv_pos.mpr hy0
    have hv : padicValRat p (((y : ℚ))⁻¹) = -(padicValNat p y : ℤ) := by
      rw [padicValRat.inv, padicValRat.of_nat]
    have h2 : padicValRat p (2 : ℚ) = 0 := by
      have : ((2 : ℕ) : ℚ) = (2 : ℚ) := by norm_num
      rw [← this, padicValRat.of_nat]
      have : ¬ p ∣ 2 := by
        intro h
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h)
      simp [padicValNat.eq_zero_of_not_dvd this]
    by_cases h1 : y ∈ Finset.Icc a b <;> by_cases h2' : y ∈ Finset.Icc c d
    · have : F y = 2 * ((y : ℚ))⁻¹ := by simp only [F, if_pos h1, if_pos h2']; ring
      rw [this, padicValRat.mul (by norm_num) hinv.ne', h2, hv, zero_add]
      exact ⟨by positivity, rfl⟩
    · have : F y = ((y : ℚ))⁻¹ := by simp only [F, if_pos h1, if_neg h2']; ring
      rw [this, hv]; exact ⟨hinv, rfl⟩
    · have : F y = ((y : ℚ))⁻¹ := by simp only [F, if_neg h1, if_pos h2']; ring
      rw [this, hv]; exact ⟨hinv, rfl⟩
    · exfalso
      simp only [Finset.mem_Icc, not_and_or, not_le] at h1 h2'
      omega
  have hx0 : x ≠ 0 := by rw [Finset.mem_Icc] at hx; omega
  have hvx : 1 ≤ padicValNat p x := one_le_padicValNat_of_dvd hx0 hpx
  have hval : padicValRat p (∑ y ∈ Finset.Icc u e, F y) = padicValRat p (F x) := by
    apply padicValRat_sum_of_unique_min hx (fun y hy => (hF y hy).1)
    intro y hy hyx
    rw [(hF x hx).2, (hF y hy).2, padicValNat.eq_zero_of_not_dvd (huniq y hy hyx)]
    simp only [Nat.cast_zero, neg_zero]
    omega
  rw [← hsplit, hsum, (hF x hx).2, padicValRat.of_nat] at hval
  omega

/-- **Overlapping blocks are tiny.**  If two intersecting blocks `[a,b]`, `[c,d]` of positive
integers have reciprocal sums adding up to a positive integer, then `max b d ≤ 3`. -/
theorem overlap_le3 (a b c d N : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hc : 1 ≤ c) (hcd : c ≤ d)
    (hint : max a c ≤ min b d) (hN : 1 ≤ N)
    (hsum : (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
      = (N : ℚ)) :
    max b d ≤ 3 := by
  by_contra hcon
  push Not at hcon
  set u := min a c with hu
  set e := max b d with he
  rcases le_or_gt u (e / 2 + 1) with hA | hB
  · -- Bertrand: a prime `q ∈ (e/2, e]` lies in `[u, e]` and is its only multiple there
    obtain ⟨q, hq, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (e / 2) (by omega)
    have := Fact.mk hq
    refine overlap_contra a b c d N q q (by omega) ha hab hc hcd hint hsum
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (dvd_refl q) ?_
    intro y hy hyq hqy
    rw [Finset.mem_Icc] at hy
    obtain ⟨k, rfl⟩ := hqy
    rcases Nat.lt_or_ge k 2 with hk | hk
    · interval_cases k
      · omega
      · exact hyq (by ring)
    · have : q * 2 ≤ q * k := Nat.mul_le_mul_left _ hk
      omega
  · -- short case: the size bound gives `u ≤ 2L`, then Sylvester–Schur on `[u, e]`
    set L := e - u + 1 with hL
    have h1 := H_le a b ha hab
    have h2 := H_le c d hc hcd
    rw [le_div_iff₀ (by exact_mod_cast ha)] at h1
    rw [le_div_iff₀ (by exact_mod_cast hc)] at h2
    have hp1 := (H_pos' a b ha hab).le
    have hp2 := (H_pos' c d hc hcd).le
    have hua : (u : ℚ) ≤ a := by exact_mod_cast (show u ≤ a by omega)
    have huc : (u : ℚ) ≤ c := by exact_mod_cast (show u ≤ c by omega)
    have hx1 : ((b - a + 1 : ℕ) : ℚ) ≤ L := by exact_mod_cast (show b - a + 1 ≤ L by omega)
    have hx2 : ((d - c + 1 : ℕ) : ℚ) ≤ L := by exact_mod_cast (show d - c + 1 ≤ L by omega)
    have hm1 := mul_le_mul_of_nonneg_left hua hp1
    have hm2 := mul_le_mul_of_nonneg_left huc hp2
    have hNq : (1 : ℚ) ≤ N := by exact_mod_cast hN
    have hu0 : (0 : ℚ) ≤ u := by positivity
    have hsz : (u : ℚ) ≤ 2 * L := by nlinarith
    have hsz' : u ≤ 2 * L := by exact_mod_cast hsz
    obtain ⟨p, hp, hLp, x, hx, hpx⟩ := syl_light L e (by omega) (by omega) (by omega)
    have := Fact.mk hp
    have hxI : x ∈ Finset.Icc u e := by
      rw [Finset.mem_Icc] at hx ⊢; omega
    refine overlap_contra a b c d N p x (by omega) ha hab hc hcd hint hsum hxI hpx ?_
    intro y hy hyx hpy
    exact hyx (eq_of_dvd_of_mem_Icc hy hxI hp.pos (by omega) hpy hpx)

end Erdos288NL2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1418b37bc5379afb9a57a1dd4076a3ab903c18a6/reductions/Erdos288.erdos_288.R4.lean#L1166-L1598
/-PART D: short-lower case, matching lemma, and the cases `b ≤ 2L+1` -/

namespace Erdos288

lemma H_pos_nl2 (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    0 < (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) := by
  have hne : (Finset.Icc a b).Nonempty := Finset.nonempty_Icc.mpr hab
  exact Finset.sum_pos (fun x hx => by
    have hx1 : 1 ≤ x := le_trans ha (Finset.mem_Icc.mp hx).1
    have : (0:ℚ) < (x : ℚ) := by exact_mod_cast hx1
    positivity) hne

/-- `H a b ≤ (b + 1 - a) / a` for `a ≥ 1`: each term is at most `1/a`. -/
lemma H_le_card_div (a b : ℕ) (ha : 1 ≤ a) :
    (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) ≤ ((b + 1 - a : ℕ) : ℚ) / (a : ℚ) := by
  have ha0 : (0:ℚ) < (a : ℚ) := by exact_mod_cast ha
  have hterm : ∀ x ∈ Finset.Icc a b, ((x : ℚ))⁻¹ ≤ ((a : ℚ))⁻¹ := by
    intro x hx
    have hx1 : a ≤ x := (Finset.mem_Icc.mp hx).1
    exact inv_anti₀ (by positivity) (by exact_mod_cast hx1)
  calc (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) ≤ ∑ _x ∈ Finset.Icc a b, ((a : ℚ))⁻¹ :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Icc a b).card : ℚ) * ((a : ℚ))⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((b + 1 - a : ℕ) : ℚ) / (a : ℚ) := by
          rw [Nat.card_Icc, div_eq_mul_inv]

/-- `short_lower_len_third`: `S a b c d N → b - a ≤ d - c → b ≤ 3 * (d - c + 1)`. -/
theorem short_lower_len_third :
    ∀ a b c d N : ℕ, (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
        = ((N : ℕ) : ℚ)) → b - a ≤ d - c → b ≤ 3 * (d - c + 1) := by
  intro a b c d N hS hlen
  obtain ⟨ha, hab, hbc, hcd, hsum⟩ := hS
  by_contra hcon
  have hbN : 3 * (d - c + 1) < b := Nat.lt_of_not_le hcon
  have hc1 : 1 ≤ c := by omega
  have hLpos : 0 < d - c + 1 := by omega
  -- the lower block has length at most `L`
  have hell : b - a + 1 ≤ d - c + 1 := by omega
  -- numeric consequences of the assumed `3*L < b`
  have hb : 3 * (d - c + 1) + 1 ≤ b := by omega
  clear hbN
  have ha2 : 2 * (d - c + 1) + 2 ≤ a := by
    have hs : b - (b - a) = a := Nat.sub_sub_self hab
    have h1 : 3 * (d - c + 1) + 1 - (b - a) ≤ b - (b - a) :=
      Nat.sub_le_sub_right hb (b - a)
    omega
  have hc2 : 3 * (d - c + 1) + 2 ≤ c := by omega
  -- rational bounds
  have ha0 : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
  have hc0 : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc1
  have hstart : (b - a + 1 : ℕ) = b + 1 - a := by omega
  have hend : (d - c + 1 : ℕ) = d + 1 - c := by omega
  have hUpper : (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) ≤ (1 : ℚ) / 2 := by
    have hle := H_le_card_div a b ha
    have hstep : ((b + 1 - a : ℕ) : ℚ) ≤ ((d - c + 1 : ℕ) : ℚ) := by
      have : b + 1 - a = b - a + 1 := by omega
      rw [this]
      exact_mod_cast hell
    have hdiv : ((b + 1 - a : ℕ) : ℚ) / (a : ℚ) ≤ ((d - c + 1 : ℕ) : ℚ) / (a : ℚ) :=
      div_le_div_of_nonneg_right hstep (le_of_lt ha0)
    have h2 : ((d - c + 1 : ℕ) : ℚ) / (a : ℚ) ≤ (1 : ℚ) / 2 := by
      rw [div_le_iff₀ ha0]
      have ha2' : 2 * ((d - c + 1 : ℕ) : ℚ) + 2 ≤ (a : ℚ) := by exact_mod_cast ha2
      linarith
    linarith
  have hUpper2 : (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹) ≤ (1 : ℚ) / 3 := by
    have hle := H_le_card_div c d hc1
    have hstep : ((d + 1 - c : ℕ) : ℚ) = ((d - c + 1 : ℕ) : ℚ) := by
      have : d + 1 - c = d - c + 1 := by omega
      rw [this]
    rw [hstep] at hle
    have h2 : ((d - c + 1 : ℕ) : ℚ) / (c : ℚ) ≤ (1 : ℚ) / 3 := by
      rw [div_le_iff₀ hc0]
      have hc2' : 3 * ((d - c + 1 : ℕ) : ℚ) + 2 ≤ (c : ℚ) := by exact_mod_cast hc2
      linarith
    linarith
  -- `N` is a positive integer
  have hNpos : (0 : ℚ) < (N : ℚ) := by
    rw [← hsum]
    have hp1 := H_pos_nl2 a b ha hab
    have hp2 := H_pos_nl2 c d hc1 hcd
    linarith
  have hN1 : (1 : ℚ) ≤ (N : ℚ) := by
    have hne : N ≠ 0 := by
      intro h0
      rw [h0] at hNpos
      norm_num at hNpos
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
  have hNsmall : (N : ℚ) ≤ 5 / 6 := by
    rw [← hsum]
    linarith
  linarith

namespace NL5

open Finset

/-`p`-integrality via the reduced denominator (`¬ p ∣ q.den`) -/

lemma PI_add {p : ℕ} (hp : p.Prime) {q r : ℚ} (hq : ¬ p ∣ q.den) (hr : ¬ p ∣ r.den) :
    ¬ p ∣ (q + r).den := by
  intro h
  rcases (Nat.Prime.dvd_mul hp).mp (dvd_trans h (Rat.add_den_dvd q r)) with h1 | h1
  exacts [hq h1, hr h1]

lemma PI_neg {p : ℕ} {q : ℚ} (hq : ¬ p ∣ q.den) : ¬ p ∣ (-q).den := by
  rwa [Rat.neg_den]

lemma PI_sub {p : ℕ} (hp : p.Prime) {q r : ℚ} (hq : ¬ p ∣ q.den) (hr : ¬ p ∣ r.den) :
    ¬ p ∣ (q - r).den := by
  rw [sub_eq_add_neg]; exact PI_add hp hq (PI_neg hr)

lemma PI_nat {p : ℕ} (hp : p.Prime) (n : ℕ) : ¬ p ∣ ((n : ℚ)).den := by
  rw [Rat.den_natCast]; exact hp.not_dvd_one

lemma PI_inv {p : ℕ} (hp : p.Prime) {z : ℕ} (hz : ¬ p ∣ z) : ¬ p ∣ (((z : ℚ)⁻¹)).den := by
  rw [Rat.inv_natCast_den]
  split_ifs
  · exact hp.not_dvd_one
  · exact hz

lemma PI_sum {p : ℕ} (hp : p.Prime) (s : Finset ℕ) (hs : ∀ z ∈ s, ¬ p ∣ z) :
    ¬ p ∣ (∑ z ∈ s, (z : ℚ)⁻¹).den := by
  induction s using Finset.induction_on with
  | empty => simpa using PI_nat hp 0
  | insert z s hz ih =>
    rw [Finset.sum_insert hz]
    exact PI_add hp (PI_inv hp (hs z (mem_insert_self z s)))
      (ih fun w hw => hs w (mem_insert_of_mem hw))

lemma H_split {lo hi y : ℕ} (hy : y ∈ Icc lo hi) :
    (∑ x ∈ Finset.Icc lo hi, ((x : ℕ) : ℚ)⁻¹)
      = (y : ℚ)⁻¹ + ∑ z ∈ (Icc lo hi).erase y, (z : ℚ)⁻¹ := by
  exact (Finset.add_sum_erase _ _ hy).symm

/-- **Matching lemma.** If `y` is the only multiple of the prime `p` in the upper block and
`p` has at most one multiple in the lower block, then the lower block contains a multiple
`x` of `p` and `p² ∣ x + y`. -/
theorem matching {a b c d N p y : ℕ}
    (hS : 1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
        = ((N : ℕ) : ℚ)) (hp : p.Prime)
    (hy : y ∈ Icc c d) (hpy : p ∣ y) (huy : ∀ z ∈ Icc c d, p ∣ z → z = y)
    (hux : ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, p ∣ x₁ → p ∣ x₂ → x₁ = x₂) :
    ∃ x ∈ Icc a b, p ∣ x ∧ p ^ 2 ∣ x + y := by
  obtain ⟨ha, hab, hbc, hcd, hsum⟩ := hS
  have hy0 : 0 < y := by rw [mem_Icc] at hy; omega
  have hR : ¬ p ∣ (∑ z ∈ (Icc c d).erase y, (z : ℚ)⁻¹).den := by
    apply PI_sum hp
    intro z hz hpz
    exact (Finset.ne_of_mem_erase hz) (huy z (Finset.mem_of_mem_erase hz) hpz)
  rw [H_split hy] at hsum
  by_cases hx : ∃ x ∈ Icc a b, p ∣ x
  · obtain ⟨x, hx, hpx⟩ := hx
    refine ⟨x, hx, hpx, ?_⟩
    have hx0 : 0 < x := by rw [mem_Icc] at hx; omega
    have hA : ¬ p ∣ (∑ z ∈ (Icc a b).erase x, (z : ℚ)⁻¹).den := by
      apply PI_sum hp
      intro z hz hpz
      exact (Finset.ne_of_mem_erase hz) (hux z (Finset.mem_of_mem_erase hz) x hx hpz hpx)
    rw [H_split hx] at hsum
    set q : ℚ := (x : ℚ)⁻¹ + (y : ℚ)⁻¹ with hq
    have hqPI : ¬ p ∣ q.den := by
      have : q = (N : ℚ) - ∑ z ∈ (Icc a b).erase x, (z : ℚ)⁻¹
          - ∑ z ∈ (Icc c d).erase y, (z : ℚ)⁻¹ := by rw [hq]; linarith
      rw [this]; exact PI_sub hp (PI_sub hp (PI_nat hp N) hA) hR
    have hxq : (x : ℚ) ≠ 0 := by exact_mod_cast hx0.ne'
    have hyq : (y : ℚ) ≠ 0 := by exact_mod_cast hy0.ne'
    have hqxy : q * ((x : ℚ) * y) = (x : ℚ) + y := by
      rw [hq]; field_simp; ring
    have hint : (q.num : ℤ) * ((x * y : ℕ) : ℤ) = ((x + y : ℕ) : ℤ) * (q.den : ℤ) := by
      have h1 : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
      have h2 : ((q.num : ℤ) : ℚ) * ((x * y : ℕ) : ℚ) = ((x + y : ℕ) : ℚ) * (q.den : ℚ) := by
        rw [h1]; push_cast; rw [mul_right_comm, hqxy]
      exact_mod_cast h2
    have hpxy : p ^ 2 ∣ x * y := by rw [pow_two]; exact Nat.mul_dvd_mul hpx hpy
    have hZ : ((p ^ 2 : ℕ) : ℤ) ∣ (((x + y) * q.den : ℕ) : ℤ) := by
      rw [Nat.cast_mul, ← hint]
      exact Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr hpxy) _
    have hN : p ^ 2 ∣ (x + y) * q.den := Int.natCast_dvd_natCast.mp hZ
    have hcop : Nat.Coprime (p ^ 2) q.den :=
      Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr hqPI)
    exact hcop.dvd_of_dvd_mul_right hN
  · push Not at hx
    have hA : ¬ p ∣ (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹).den := PI_sum hp _ hx
    have hinv : ¬ p ∣ (((y : ℚ)⁻¹)).den := by
      have : (y : ℚ)⁻¹ = (N : ℚ) - (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹)
          - ∑ z ∈ (Icc c d).erase y, (z : ℚ)⁻¹ := by linarith
      rw [this]; exact PI_sub hp (PI_sub hp (PI_nat hp N) hA) hR
    exfalso
    apply hinv
    rw [Rat.inv_natCast_den, if_neg hy0.ne']
    exact hpy

/-- Two multiples of `p` in a block of length `< p` coincide. -/
lemma uniq_of_short {lo hi p u v : ℕ} (hu : u ∈ Icc lo hi) (hv : v ∈ Icc lo hi)
    (hshort : hi - lo < p) (hdu : p ∣ u) (hdv : p ∣ v) : u = v := by
  rw [mem_Icc] at hu hv
  rcases le_total u v with h | h
  · have h0 : v - u = 0 := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub hdv hdu) (by omega)
    omega
  · have h0 : u - v = 0 := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub hdu hdv) (by omega)
    omega

/-- **Bertrand step.** In any solution the upper block is shorter than its start: `d-c+1 < c`. -/
lemma upper_start {a b c d N : ℕ}
    (hS : 1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
        = ((N : ℕ) : ℚ)) : d - c + 1 < c := by
  have hS' := hS
  obtain ⟨ha, hab, hbc, hcd, _⟩ := hS
  by_contra hcon
  push Not at hcon
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (d / 2) (by omega)
  have hpy : p ∈ Icc c d := mem_Icc.mpr ⟨by omega, by omega⟩
  have huy : ∀ z ∈ Icc c d, p ∣ z → z = p := by
    intro z hz hpz
    rw [mem_Icc] at hz
    obtain ⟨m, rfl⟩ := hpz
    rcases m with _ | _ | m
    · omega
    · simp
    · have h2 : 2 * p ≤ p * (m + 1 + 1) := by nlinarith
      omega
  have hux : ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, p ∣ x₁ → p ∣ x₂ → x₁ = x₂ := by
    intro x₁ hx₁ x₂ _ hp1 _
    rw [mem_Icc] at hx₁
    have := Nat.le_of_dvd (by omega) hp1
    omega
  obtain ⟨x, hx, hpx, -⟩ := matching hS' hp hpy dvd_rfl huy hux
  rw [mem_Icc] at hx
  have := Nat.le_of_dvd (by omega) hpx
  omega

lemma prime_dvd_block {d L q : ℕ} (hq : q.Prime) (hLd : L ≤ d) (h : q ∣ d.descFactorial L) :
    ∃ y ∈ Icc (d + 1 - L) d, q ∣ y := by
  rw [Nat.descFactorial_eq_prod_range] at h
  obtain ⟨i, hi, hqi⟩ := (hq.prime.dvd_finsetProd_iff _).mp h
  rw [mem_range] at hi
  exact ⟨d - i, mem_Icc.mpr ⟨by omega, by omega⟩, hqi⟩

/-- If `y` is the only multiple of `q` among `d+1-L, …, d` and `q² ∣ d(d-1)…(d-L+1)`,
then `q² ∣ y`. -/
lemma sq_dvd_term {d L q y : ℕ} (hq : q.Prime) (hLd : L ≤ d) (hy : y ∈ Icc (d + 1 - L) d)
    (huy : ∀ z ∈ Icc (d + 1 - L) d, q ∣ z → z = y) (h : q ^ 2 ∣ d.descFactorial L) :
    q ^ 2 ∣ y := by
  rw [Nat.descFactorial_eq_prod_range] at h
  have hy' := mem_Icc.mp hy
  have hi0 : d - y ∈ range L := by rw [mem_range]; omega
  rw [← Finset.mul_prod_erase _ _ hi0] at h
  have hdy : d - (d - y) = y := by omega
  rw [hdy] at h
  refine (Nat.Coprime.pow_left 2 ?_).dvd_of_dvd_mul_right h
  apply Nat.Coprime.prod_right
  intro i hi
  rw [Nat.Prime.coprime_iff_not_dvd hq]
  intro hqi
  have hi' := Finset.mem_range.mp (Finset.mem_of_mem_erase hi)
  have hne := Finset.ne_of_mem_erase hi
  have := huy (d - i) (mem_Icc.mpr ⟨by omega, by omega⟩) hqi
  omega

/-- **Size bound.** If every prime `q > L` dividing `C = d.choose L` satisfies `q ≤ B` and
`q² ∤ C`, then `C ≤ d^π(L) · 4^B`. -/
lemma choose_le {d L B : ℕ} (hd : 0 < d) (hLd : L ≤ d)
    (hrough : ∀ q, q.Prime → L < q → q ∣ d.choose L → q ≤ B ∧ ¬ q ^ 2 ∣ d.choose L) :
    d.choose L ≤ d ^ ((range (L + 1)).filter Nat.Prime).card * 4 ^ B := by
  set C := d.choose L with hCdef
  have hC : C ≠ 0 := (Nat.choose_pos hLd).ne'
  have hfac : C = ∏ q ∈ C.primeFactors, q ^ C.factorization q :=
    (Nat.prod_factorization_pow_eq_self hC).symm
  rw [hfac, ← Finset.prod_filter_mul_prod_filter_not C.primeFactors (· ≤ L)]
  apply Nat.mul_le_mul
  · calc ∏ q ∈ C.primeFactors with q ≤ L, q ^ C.factorization q
        ≤ ∏ _q ∈ C.primeFactors.filter (· ≤ L), d :=
          Finset.prod_le_prod' fun q _ => Nat.pow_factorization_choose_le hd
      _ = d ^ (C.primeFactors.filter (· ≤ L)).card := Finset.prod_const _
      _ ≤ d ^ ((range (L + 1)).filter Nat.Prime).card := by
          apply Nat.pow_le_pow_right hd
          apply Finset.card_le_card
          intro q hq
          rw [Finset.mem_filter] at hq ⊢
          exact ⟨Finset.mem_range.mpr (by omega), Nat.prime_of_mem_primeFactors hq.1⟩
  · calc ∏ q ∈ C.primeFactors with ¬ q ≤ L, q ^ C.factorization q
        ≤ ∏ q ∈ C.primeFactors with ¬ q ≤ L, q := by
          apply Finset.prod_le_prod'
          intro q hq
          rw [Finset.mem_filter] at hq
          have hqp := Nat.prime_of_mem_primeFactors hq.1
          have hqd := Nat.dvd_of_mem_primeFactors hq.1
          have hle1 : C.factorization q ≤ 1 := by
            by_contra hcon
            have h2 : 2 ≤ C.factorization q := by omega
            exact (hrough q hqp (by omega) hqd).2
              ((hqp.pow_dvd_iff_le_factorization hC).mpr h2)
          calc q ^ C.factorization q ≤ q ^ 1 := Nat.pow_le_pow_right hqp.pos hle1
            _ = q := pow_one q
      _ ≤ ∏ q ∈ (range (B + 1)).filter Nat.Prime, q := by
          apply Finset.prod_le_prod_of_subset_of_one_le'
          · intro q hq
            rw [Finset.mem_filter] at hq ⊢
            have hqp := Nat.prime_of_mem_primeFactors hq.1
            have hqd := Nat.dvd_of_mem_primeFactors hq.1
            exact ⟨Finset.mem_range.mpr (by
              have := (hrough q hqp (by omega) hqd).1; omega), hqp⟩
          · intro q hq _
            exact (Finset.mem_filter.mp hq).2.one_lt.le
      _ = primorial B := rfl
      _ ≤ 4 ^ B := primorial_le_four_pow B

/-- **Main estimate (generalised).** Assume `b ≤ 3L` and that every `q > L` has at most one
multiple in the lower block.  Then the upper block has length `L < 2^21`. -/
theorem upper_len_small_gen
    (hSS : ∀ k N : ℕ, 2 ^ 14 ≤ k → 2 * k ≤ N → ∃ p, p.Prime ∧ k < p ∧ p ∣ N.choose k)
    (hpc : ∀ k : ℕ, 34 ≤ k → 3 * ((range (k + 1)).filter Nat.Prime).card < k)
    {a b c d N : ℕ}
    (hS : 1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
        = ((N : ℕ) : ℚ)) (hb3 : b ≤ 3 * (d - c + 1))
    (hlowU : ∀ q, d - c + 1 < q →
      ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, q ∣ x₁ → q ∣ x₂ → x₁ = x₂) :
    d - c + 1 < 2 ^ 21 := by
  have hS' := hS
  obtain ⟨ha, hab, hbc, hcd, _⟩ := hS
  have hcL := upper_start hS'
  set L := d - c + 1 with hLdef
  by_contra hL
  push Not at hL
  have hLd : L ≤ d := by omega
  have hc' : d + 1 - L = c := by omega
  have hd0 : 0 < d := by omega
  have huniq_up : ∀ q y, L < q → y ∈ Icc c d → q ∣ y → ∀ z ∈ Icc c d, q ∣ z → z = y :=
    fun q y hq hy hqy z hz hqz => uniq_of_short hz hy (by omega) hqz hqy
  have huniq_low : ∀ q, L < q → ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, q ∣ x₁ → q ∣ x₂ → x₁ = x₂ :=
    hlowU
  have hmatch : ∀ q, q.Prime → L < q → q ∣ d.choose L →
      ∃ y ∈ Icc c d, q ∣ y ∧ ∃ x ∈ Icc a b, q ∣ x ∧ q ^ 2 ∣ x + y := by
    intro q hq hqL hqC
    have hqD : q ∣ d.descFactorial L := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]; exact dvd_mul_of_dvd_right hqC _
    obtain ⟨y, hy, hqy⟩ := prime_dvd_block hq hLd hqD
    rw [hc'] at hy
    obtain ⟨x, hx, hqx, hsq⟩ :=
      matching hS' hq hy hqy (huniq_up q y hqL hy hqy) (huniq_low q hqL)
    exact ⟨y, hy, hqy, x, hx, hqx, hsq⟩
  -- Sylvester–Schur: a prime `p > L` divides `C(d, L)`; matching forces `c ≳ L²/2`
  obtain ⟨p, hp, hpL, hpC⟩ := hSS L d (le_trans (by norm_num) hL) (by omega)
  obtain ⟨y, hy, -, x, hx, -, hsq⟩ := hmatch p hp hpL hpC
  have hxy : p ^ 2 ≤ x + y := Nat.le_of_dvd (by rw [mem_Icc] at hy; omega) hsq
  have hp2 : (L + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hpL _
  rw [mem_Icc] at hx hy
  have hsqL : (L + 1) ^ 2 = L ^ 2 + 2 * L + 1 := by ring
  have hc2 : L ^ 2 ≤ 2 * c := by
    have : x + y + 2 ≤ 2 * c + L := by omega
    linarith
  -- the `L`-rough part of `C(d, L)` is squarefree with primes `≤ 3L`
  have hrough : ∀ q, q.Prime → L < q → q ∣ d.choose L →
      q ≤ 3 * L ∧ ¬ q ^ 2 ∣ d.choose L := by
    intro q hq hqL hqC
    obtain ⟨y', hy', hqy', x', hx', hqx', hsq'⟩ := hmatch q hq hqL hqC
    have hx'' := mem_Icc.mp hx'
    have hqx : q ≤ x' := Nat.le_of_dvd (by omega) hqx'
    refine ⟨by omega, ?_⟩
    intro hq2
    have hq2D : q ^ 2 ∣ d.descFactorial L := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]; exact dvd_mul_of_dvd_right hq2 _
    have hy'' : y' ∈ Icc (d + 1 - L) d := by rw [hc']; exact hy'
    have hq2y : q ^ 2 ∣ y' :=
      sq_dvd_term hq hLd hy'' (by rw [hc']; exact huniq_up q y' hqL hy' hqy') hq2D
    have hq2x : q ^ 2 ∣ x' := (Nat.dvd_add_left hq2y).mp hsq'
    have h1 := Nat.le_of_dvd (by omega) hq2x
    have h2 : (L + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hqL _
    have h3 : L ≤ L ^ 2 := Nat.le_self_pow (by norm_num) L
    have h4 : x' ≤ 3 * L := by omega
    linarith
  have hC := choose_le hd0 hLd hrough
  set s := ((range (L + 1)).filter Nat.Prime).card with hs
  have hs3 : 3 * s < L := hpc L (by omega)
  have hlow : c ^ L ≤ L ^ L * d.choose L := by
    have h1 := Nat.pow_sub_le_descFactorial d L
    rw [hc', Nat.descFactorial_eq_factorial_mul_choose] at h1
    exact h1.trans (Nat.mul_le_mul_right _ (Nat.factorial_le_pow L))
  have hmain : c ^ L ≤ L ^ L * (d ^ s * 4 ^ (3 * L)) :=
    hlow.trans (Nat.mul_le_mul_left _ hC)
  obtain ⟨F, hF⟩ : ∃ F : ℕ, F = 4 := ⟨4, rfl⟩
  rw [← hF] at hmain
  have hcube : (c ^ 3) ^ L ≤ (L ^ 3 * d * F ^ 9) ^ L := by
    calc (c ^ 3) ^ L = (c ^ L) ^ 3 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (L ^ L * (d ^ s * F ^ (3 * L))) ^ 3 := Nat.pow_le_pow_left hmain 3
      _ = (L ^ 3) ^ L * d ^ (3 * s) * (F ^ 9) ^ L := by ring_nf
      _ ≤ (L ^ 3) ^ L * d ^ L * (F ^ 9) ^ L := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left
          exact Nat.pow_le_pow_right hd0 hs3.le
      _ = (L ^ 3 * d * F ^ 9) ^ L := by rw [mul_pow, mul_pow]
  have hc3 : c ^ 3 ≤ L ^ 3 * d * 4 ^ 9 := by
    have := (Nat.pow_le_pow_iff_left (by omega)).mp hcube
    rw [hF] at this; exact this
  have hd2 : d < 2 * c := by omega
  have hL3 : 0 < L ^ 3 := by positivity
  have e1 : c * c ^ 2 < c * (L ^ 3 * 2 ^ 19) := by
    have : L ^ 3 * d * 4 ^ 9 < L ^ 3 * (2 * c) * 4 ^ 9 := by
      have := Nat.mul_lt_mul_of_pos_left hd2 hL3
      omega
    calc c * c ^ 2 = c ^ 3 := by ring
      _ < L ^ 3 * (2 * c) * 4 ^ 9 := lt_of_le_of_lt hc3 this
      _ = c * (L ^ 3 * 2 ^ 19) := by ring
  have e2 : c ^ 2 < L ^ 3 * 2 ^ 19 := Nat.lt_of_mul_lt_mul_left e1
  have e3 : L ^ 3 * L < L ^ 3 * 2 ^ 21 := by
    calc L ^ 3 * L = (L ^ 2) ^ 2 := by ring
      _ ≤ (2 * c) ^ 2 := Nat.pow_le_pow_left hc2 2
      _ = 4 * c ^ 2 := by ring
      _ < 4 * (L ^ 3 * 2 ^ 19) := by omega
      _ = L ^ 3 * 2 ^ 21 := by ring
  have := Nat.lt_of_mul_lt_mul_left e3
  omega

/-- If `1 ≤ a` and `b < 2q`, then `q` has at most one multiple in `[a,b]` (namely `q`). -/
lemma uniq_of_half {a b q : ℕ} (ha : 1 ≤ a) (hq : b < 2 * q) :
    ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, q ∣ x₁ → q ∣ x₂ → x₁ = x₂ := by
  have key : ∀ x ∈ Icc a b, q ∣ x → x = q := by
    intro x hx hqx
    rw [mem_Icc] at hx
    obtain ⟨m, rfl⟩ := hqx
    rcases m with _ | _ | m
    · omega
    · simp
    · have h2 : 2 * q ≤ q * (m + 1 + 1) := by nlinarith
      omega
  intro x₁ h1 x₂ h2 hq1 hq2
  rw [key x₁ h1 hq1, key x₂ h2 hq2]


end NL5

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1418b37bc5379afb9a57a1dd4076a3ab903c18a6/reductions/Erdos288.erdos_288.R4.lean#L1636-L1753
/-- **`short_lower_bounded`**, with `B = 3 * 2^21`. -/
theorem short_lower_bounded :
    ∃ B, ∀ a b c d N : ℕ, (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
        = ((N : ℕ) : ℚ)) → b - a ≤ d - c → b ≤ B := by
  refine ⟨3 * 2 ^ 21, ?_⟩
  intro a b c d N hS hlen
  have h1 := short_lower_len_third a b c d N hS hlen
  have h2 := NL5.upper_len_small_gen
    (fun k M hk h2k => SylvesterSchurOMA.sylvester_large k M hk h2k)
    (fun k hk => SylvesterSchurOMA.three_pc_lt hk) hS h1
    (fun q hq x₁ hx₁ x₂ hx₂ hq1 hq2 => NL5.uniq_of_short hx₁ hx₂ (by omega) hq1 hq2)
  omega

/-- **`upper_long_bounded`**: every solution with `b ≤ 2 L + 1` (`L = d - c + 1`) has
`b < 3 · 2^21`.  No condition on `c < d`, on the lower length or on `2a ≤ b`. -/
theorem upper_long_bounded :
    ∃ B, ∀ a b c d N : ℕ, (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
        = ((N : ℕ) : ℚ)) → b ≤ 2 * (d - c + 1) + 1 → b ≤ B := by
  refine ⟨3 * 2 ^ 21, ?_⟩
  intro a b c d N hS h3
  have ha : 1 ≤ a := hS.1
  have hL := NL5.upper_len_small_gen
    (fun k M hk h2k => SylvesterSchurOMA.sylvester_large k M hk h2k)
    (fun k hk => SylvesterSchurOMA.three_pc_lt hk) hS (by omega)
    (fun q hq => NL5.uniq_of_half ha (by omega))
  omega

/-`singleton_top_bounded` (singleton upper block, `b < 2a`): `b ≤ 9` -/

/-- Convexity-type bound: `1/(a+i) ≤ 1/a - i/(2a²)` for `i ≤ a`, summed. -/
lemma sum_range_inv_le (a : ℕ) (ha : 1 ≤ a) :
    ∀ m : ℕ, m ≤ a + 1 →
      ∑ i ∈ Finset.range m, ((a + i : ℕ) : ℚ)⁻¹
        ≤ (m : ℚ) / a - (m : ℚ) * ((m : ℚ) - 1) / (4 * (a : ℚ) ^ 2) := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [Finset.sum_range_succ]
    have h1 := ih (by omega)
    have haq : (1 : ℚ) ≤ a := by exact_mod_cast ha
    have hkq : (k : ℚ) ≤ a := by exact_mod_cast (by omega : k ≤ a)
    have hk0 : (0 : ℚ) ≤ k := by positivity
    have hterm : ((a + k : ℕ) : ℚ)⁻¹ ≤ 1 / a - (k : ℚ) / (2 * (a : ℚ) ^ 2) := by
      push_cast
      have hpos : (0 : ℚ) < a + k := by linarith
      rw [inv_eq_one_div, div_le_iff₀ hpos]
      have : (1 / (a : ℚ) - k / (2 * a ^ 2)) * (a + k)
          = 1 + (k : ℚ) * (a - k) / (2 * a ^ 2) := by
        field_simp; ring
      rw [this]
      have : (0 : ℚ) ≤ k * (a - k) / (2 * a ^ 2) := by
        apply div_nonneg
        · nlinarith
        · positivity
      linarith
    have heq : ((k + 1 : ℕ) : ℚ) / a - ((k + 1 : ℕ) : ℚ) * (((k + 1 : ℕ) : ℚ) - 1)
        / (4 * (a : ℚ) ^ 2)
        = ((k : ℚ) / a - (k : ℚ) * ((k : ℚ) - 1) / (4 * (a : ℚ) ^ 2))
          + (1 / a - (k : ℚ) / (2 * (a : ℚ) ^ 2)) := by
      push_cast
      field_simp; ring
    rw [heq]
    linarith

lemma H_eq_sum_range (a b : ℕ) :
    (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹)
      = ∑ i ∈ Finset.range (b + 1 - a), ((a + i : ℕ) : ℚ)⁻¹ := by
  have : Finset.Icc a b = Finset.Ico a (b + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [this, Finset.sum_Ico_eq_sum_range]

theorem singleton_top_bounded :
    ∃ B, ∀ a b c N : ℕ, (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ c ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c c, ((x : ℕ) : ℚ)⁻¹)
        = ((N : ℕ) : ℚ)) → b < 2 * a → b ≤ B := by
  refine ⟨9, ?_⟩
  intro a b c N h hb
  obtain ⟨ha, hab, hbc, -, hsum⟩ := h
  by_contra hcon
  have ha6 : 6 ≤ a := by omega
  have hHc : (∑ x ∈ Finset.Icc c c, ((x : ℕ) : ℚ)⁻¹) = (c : ℚ)⁻¹ := by simp
  rw [hHc] at hsum
  set m := b + 1 - a with hm
  have hma : m ≤ a := by omega
  have hbound := sum_range_inv_le a ha m (by omega)
  rw [← H_eq_sum_range a b] at hbound
  have haq : (6 : ℚ) ≤ a := by exact_mod_cast ha6
  have hmq : (m : ℚ) ≤ a := by exact_mod_cast hma
  have hm0 : (0 : ℚ) ≤ m := by positivity
  have hcq : (a : ℚ) < c := by exact_mod_cast (by omega : a < c)
  have hcinv : (c : ℚ)⁻¹ < 1 / a := by
    rw [inv_eq_one_div]; apply one_div_lt_one_div_of_lt <;> linarith
  -- upper bound < 1
  have hlt1 : (m : ℚ) / a - (m : ℚ) * ((m : ℚ) - 1) / (4 * (a : ℚ) ^ 2) + 1 / a < 1 := by
    have hapos : (0 : ℚ) < a := by linarith
    have : (m : ℚ) / a - (m : ℚ) * ((m : ℚ) - 1) / (4 * (a : ℚ) ^ 2) + 1 / a
        = (4 * a * m - m * (m - 1) + 4 * a) / (4 * a ^ 2) := by
      field_simp
    rw [this, div_lt_one (by positivity)]
    nlinarith
  have hHpos : 0 < (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) := by
    apply Finset.sum_pos
    · intro x hx
      have : 1 ≤ x := le_trans ha (Finset.mem_Icc.mp hx).1
      have : (0 : ℚ) < x := by exact_mod_cast this
      positivity
    · exact ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩
  have hcpos : (0 : ℚ) < (c : ℚ)⁻¹ := inv_pos.mpr (by linarith)
  have hNlt : (N : ℚ) < 1 := by linarith
  have hNpos : (0 : ℚ) < N := by linarith
  have h1 : N < 1 := by exact_mod_cast hNlt
  have h2 : 0 < N := by exact_mod_cast hNpos
  omega


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1418b37bc5379afb9a57a1dd4076a3ab903c18a6/reductions/Erdos288.erdos_288.R4.lean#L1767-L1918
/-`wide_top_bounded`: `c < d`, long lower block, `b < 2a` -/

namespace NL4W

open Finset NL5

/-- Each term of `∑_{lo ≤ x < hi} 1/x` is at most `1/lo`. -/
lemma Ico_sum_le (lo hi : ℕ) (hlo : 1 ≤ lo) :
    ∑ x ∈ Ico lo hi, ((x : ℚ))⁻¹ ≤ ((hi - lo : ℕ) : ℚ) / (lo : ℚ) := by
  have hlo0 : (0:ℚ) < (lo : ℚ) := by exact_mod_cast hlo
  have hterm : ∀ x ∈ Ico lo hi, ((x : ℚ))⁻¹ ≤ ((lo : ℚ))⁻¹ := by
    intro x hx
    have hx1 : lo ≤ x := (mem_Ico.mp hx).1
    exact inv_anti₀ hlo0 (by exact_mod_cast hx1)
  calc ∑ x ∈ Ico lo hi, ((x : ℚ))⁻¹ ≤ ∑ _x ∈ Ico lo hi, ((lo : ℚ))⁻¹ := sum_le_sum hterm
    _ = ((hi - lo : ℕ) : ℚ) / (lo : ℚ) := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ico, div_eq_mul_inv]

/-- For `b < 2a` and `a ≥ 8`, the lower block sums to at most `11/12`. -/
lemma lower_le (a b : ℕ) (ha : 8 ≤ a) (hb : b < 2 * a) :
    (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) ≤ 11 / 12 := by
  set m := a / 2 with hm
  have hm4 : 4 ≤ m := by omega
  have hma : 2 * m ≤ a := by omega
  have hma' : a ≤ 2 * m + 1 := by omega
  have ha0 : (0:ℚ) < a := by exact_mod_cast (show 0 < a by omega)
  have hA : (2 * m : ℚ) ≤ a := by exact_mod_cast hma
  have hA' : (a : ℚ) ≤ 2 * m + 1 := by exact_mod_cast hma'
  have hM : (4 : ℚ) ≤ m := by exact_mod_cast hm4
  have e : Icc a b = Ico a (b + 1) := by
    ext x; simp only [mem_Icc, mem_Ico]; omega
  rw [e]
  rcases le_or_gt (b + 1) (a + m) with h | h
  · refine (Ico_sum_le a (b + 1) (by omega)).trans ?_
    rw [div_le_iff₀ ha0]
    have : ((b + 1 - a : ℕ) : ℚ) ≤ m := by exact_mod_cast (show b + 1 - a ≤ m by omega)
    linarith
  · rw [← Finset.sum_Ico_consecutive _ (show a ≤ a + m by omega) h.le]
    have h1 := Ico_sum_le a (a + m) (by omega)
    have h2 := Ico_sum_le (a + m) (b + 1) (by omega)
    have e1 : ((a + m - a : ℕ) : ℚ) = m := by rw [Nat.add_sub_cancel_left]
    have e2 : ((b + 1 - (a + m) : ℕ) : ℚ) ≤ (a : ℚ) - m := by
      have : b + 1 - (a + m) ≤ a - m := by omega
      have h3 : ((b + 1 - (a + m) : ℕ) : ℚ) ≤ ((a - m : ℕ) : ℚ) := by exact_mod_cast this
      have h4 : ((a - m : ℕ) : ℚ) = (a : ℚ) - m := Nat.cast_sub (by omega)
      rw [h4] at h3
      exact h3
    rw [e1] at h1
    have ham0 : (0:ℚ) < (a + m : ℕ) := by exact_mod_cast (show 0 < a + m by omega)
    have h2' : ((b + 1 - (a + m) : ℕ) : ℚ) / ((a + m : ℕ) : ℚ)
        ≤ ((a : ℚ) - m) / ((a + m : ℕ) : ℚ) :=
      div_le_div_of_nonneg_right e2 ham0.le
    have key : (m : ℚ) / a + ((a : ℚ) - m) / ((a + m : ℕ) : ℚ) ≤ 11 / 12 := by
      push_cast
      have hpos : (0:ℚ) < a + m := by linarith
      rw [div_add_div _ _ ha0.ne' hpos.ne', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith

end NL4W

open NL5 NL4W Finset in
/-- **`wide_top_bounded`**, with `B = 3 * 2^14 + 2`. -/
theorem wide_top_bounded :
    ∃ B, ∀ a b c d N : ℕ, (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
        = ((N : ℕ) : ℚ)) → c < d → d - c < b - a → b < 2 * a → b ≤ B := by
  refine ⟨3 * 2 ^ 14 + 2, ?_⟩
  intro a b c d N hS hcd hlen hb2
  have hS' := hS
  obtain ⟨ha, hab, hbc, hcd', hsum⟩ := hS
  set x := b - a with hx
  have hc1 : 1 ≤ c := by omega
  have hc0 : (0:ℚ) < c := by exact_mod_cast hc1
  have hN1 : (1 : ℚ) ≤ (N : ℚ) := by
    have hNpos : (0 : ℚ) < (N : ℚ) := by
      rw [← hsum]
      have := H_pos_nl2 a b ha hab
      have := H_pos_nl2 c d hc1 hcd'
      linarith
    have hne : N ≠ 0 := by
      intro h0; rw [h0] at hNpos; norm_num at hNpos
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
  have hHcd : (∑ i ∈ Finset.Icc c d, ((i : ℕ) : ℚ)⁻¹) ≤ (x : ℚ) / c := by
    refine (H_le_card_div c d hc1).trans (div_le_div_of_nonneg_right ?_ hc0.le)
    exact_mod_cast (show d + 1 - c ≤ x by omega)
  by_contra hB
  push Not at hB
  rcases le_or_gt (3 * x + 3) b with hnear | hdeep
  · -- near: both blocks are too light
    have hHab := H_le_card_div a b ha
    have ha0 : (0:ℚ) < a := by exact_mod_cast ha
    have h1 : (∑ i ∈ Finset.Icc a b, ((i : ℕ) : ℚ)⁻¹) < 1 / 2 := by
      refine lt_of_le_of_lt hHab ?_
      rw [div_lt_iff₀ ha0]
      have e : ((b + 1 - a : ℕ) : ℚ) = (x : ℚ) + 1 := by
        rw [show b + 1 - a = x + 1 by omega]; push_cast; ring
      have : (2 * x + 3 : ℚ) ≤ a := by exact_mod_cast (show 2 * x + 3 ≤ a by omega)
      linarith
    have h2 : (∑ i ∈ Finset.Icc c d, ((i : ℕ) : ℚ)⁻¹) < 1 / 3 := by
      refine lt_of_le_of_lt hHcd ?_
      rw [div_lt_iff₀ hc0]
      have : (3 * x + 4 : ℚ) ≤ c := by exact_mod_cast (show 3 * x + 4 ≤ c by omega)
      linarith
    linarith
  · -- deep: Sylvester–Schur prime `p > x` in the lower block
    have hx14 : 2 ^ 14 ≤ x := by omega
    obtain ⟨p, hp, hpx, hpC⟩ := SylvesterSchurOMA.sylvester_large x b hx14 (by omega)
    have hpD : p ∣ b.descFactorial x := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]; exact dvd_mul_of_dvd_right hpC _
    obtain ⟨y, hy, hpy⟩ := prime_dvd_block hp (by omega) hpD
    have hy' : y ∈ Icc a b := by rw [mem_Icc] at hy ⊢; omega
    have hy0 : 0 < y := by rw [mem_Icc] at hy'; omega
    have hux : ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, p ∣ x₁ → p ∣ x₂ → x₁ = x₂ :=
      fun x₁ h1 x₂ h2 hq1 hq2 => uniq_of_short h1 h2 (by omega) hq1 hq2
    -- the upper block must contain a multiple of `p`
    have hz : ∃ z ∈ Icc c d, p ∣ z := by
      by_contra hno
      push Not at hno
      have hR : ¬ p ∣ (∑ z ∈ (Icc a b).erase y, (z : ℚ)⁻¹).den :=
        PI_sum hp _ (fun z hz hpz =>
          (ne_of_mem_erase hz) (hux z (mem_of_mem_erase hz) y hy' hpz hpy))
      have hU : ¬ p ∣ (∑ i ∈ Finset.Icc c d, ((i : ℕ) : ℚ)⁻¹).den := PI_sum hp _ hno
      rw [H_split hy'] at hsum
      have hinv : ¬ p ∣ ((y : ℚ)⁻¹).den := by
        have : (y : ℚ)⁻¹ = (N : ℚ) - ∑ z ∈ (Icc a b).erase y, (z : ℚ)⁻¹
            - (∑ i ∈ Finset.Icc c d, ((i : ℕ) : ℚ)⁻¹) := by
          linarith
        rw [this]; exact PI_sub hp (PI_sub hp (PI_nat hp N) hR) hU
      apply hinv
      rw [Rat.inv_natCast_den, if_neg hy0.ne']
      exact hpy
    obtain ⟨z, hzm, hpz⟩ := hz
    have huy : ∀ w ∈ Icc c d, p ∣ w → w = z :=
      fun w hw hpw => uniq_of_short hw hzm (by omega) hpw hpz
    obtain ⟨x', hx', -, hsq⟩ := matching hS' hp hzm hpz huy hux
    rw [mem_Icc] at hx' hzm
    have hle : p ^ 2 ≤ x' + z := Nat.le_of_dvd (by omega) hsq
    have hp2 : (x + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hpx _
    have hsum2 : x' + z ≤ c + 4 * x + 1 := by omega
    have hc12 : 12 * x < c := by nlinarith
    have hHab : (∑ i ∈ Finset.Icc a b, ((i : ℕ) : ℚ)⁻¹) ≤ 11 / 12 :=
      lower_le a b (by omega) hb2
    have h2 : (∑ i ∈ Finset.Icc c d, ((i : ℕ) : ℚ)⁻¹) < 1 / 12 := by
      refine lt_of_le_of_lt hHcd ?_
      rw [div_lt_iff₀ hc0]
      have : (12 * x : ℚ) < c := by exact_mod_cast hc12
      linarith
    linarith

end Erdos288


end E288Aux

open Finset
open scoped BigOperators

namespace E288Det

/- Part 1A: Vandermonde identities and integer determinant bound -/

private def vanderProd {n : ℕ} (p : Fin n → ℤ) : ℤ :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (p j - p i)

private lemma det_vandermonde_eq {n : ℕ} (p : Fin n → ℤ) :
    (Matrix.vandermonde p).det = vanderProd p := by
  rw [Matrix.det_vandermonde]
  rfl

private lemma vanderProd_pos {n : ℕ} {p : Fin n → ℤ} (hp : StrictMono p) :
    0 < vanderProd p := by
  unfold vanderProd
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j hj
  have hij : i < j := Finset.mem_Ioi.mp hj
  linarith [hp hij]

private lemma vanderProd_eq_prod_pairs {n : ℕ} (p : Fin n → ℤ) :
    vanderProd p =
      ∏ x ∈ (Finset.univ ×ˢ Finset.univ).filter (fun x : Fin n × Fin n => x.1 < x.2),
        (p x.2 - p x.1) := by
  unfold vanderProd
  rw [Finset.prod_filter, Finset.prod_product]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_filter]
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext j
  simp [Finset.mem_Ioi]

private lemma vanderProd_succ_eq {n : ℕ} (p : Fin (n + 1) → ℤ) (k : Fin (n + 1)) :
    vanderProd p =
      vanderProd (p ∘ k.succAbove) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i < k), (p k - p i)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => k < j), (p j - p k)) := by
  let S := (Finset.univ ×ˢ Finset.univ).filter (fun x : Fin (n + 1) × Fin (n + 1) => x.1 < x.2)
  let S1 := S.filter (fun x => x.1 ≠ k ∧ x.2 ≠ k)
  let S2 := S.filter (fun x => x.2 = k)
  let S3 := S.filter (fun x => x.1 = k)
  have hdisj12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_filter.mp hx1).2.2 (Finset.mem_filter.mp hx2).2
  have hdisj12_3 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]
    intro x hx12 hx3
    have hx3' := Finset.mem_filter.mp hx3
    rcases Finset.mem_union.mp hx12 with hx1 | hx2
    · exact (Finset.mem_filter.mp hx1).2.1 hx3'.2
    · have hlt := (Finset.mem_filter.mp hx3'.1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      rw [hx3'.2, h2] at hlt
      exact lt_irrefl _ hlt
  have hUnion : S = (S1 ∪ S2) ∪ S3 := by
    ext x
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      by_cases h1 : x.1 = k
      · exact Or.inr ⟨hx, h1⟩
      · by_cases h2 : x.2 = k
        · exact Or.inl (Or.inr ⟨hx, h2⟩)
        · exact Or.inl (Or.inl ⟨hx, h1, h2⟩)
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  rw [vanderProd_eq_prod_pairs p, vanderProd_eq_prod_pairs (p ∘ k.succAbove)]
  change ∏ x ∈ S, (p x.2 - p x.1) = _
  rw [hUnion, Finset.prod_union hdisj12_3, Finset.prod_union hdisj12]
  congr 1
  · congr 1
    · symm
      refine Finset.prod_bij (fun x _ => (k.succAbove x.1, k.succAbove x.2)) ?_ ?_ ?_ ?_
      · intro x hx
        have hlt : x.1 < x.2 := (Finset.mem_filter.mp hx).2
        simp only [S1, S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        exact ⟨k.strictMono_succAbove hlt, Fin.succAbove_ne k x.1, Fin.succAbove_ne k x.2⟩
      · intro x _ y _ hxy
        simp only [Prod.mk.injEq] at hxy
        exact Prod.ext (k.succAbove_right_injective hxy.1) (k.succAbove_right_injective hxy.2)
      · intro y hy
        simp only [S1, S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hy
        obtain ⟨hlt, h1, h2⟩ := hy
        obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq h1
        obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq h2
        refine ⟨(a, b), ?_, Prod.ext ha hb⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        rw [← ha, ← hb] at hlt
        exact k.strictMono_succAbove.lt_iff_lt.mp hlt
      · intro _ _; rfl
    · refine Finset.prod_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [S2, S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2 ▸ hx.1⟩
      · intro x hx y hy hxy
        have hx2 := (Finset.mem_filter.mp hx).2
        have hy2 := (Finset.mem_filter.mp hy).2
        exact Prod.ext hxy (hx2.trans hy2.symm)
      · intro i hi
        have hik : i < k := (Finset.mem_filter.mp hi).2
        refine ⟨(i, k), ?_, rfl⟩
        simp only [S2, S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        exact ⟨hik, trivial⟩
      · intro x hx
        rw [(Finset.mem_filter.mp hx).2]
  · refine Finset.prod_bij (fun x _ => x.2) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [S3, S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2 ▸ hx.1⟩
    · intro x hx y hy hxy
      have hx1 := (Finset.mem_filter.mp hx).2
      have hy1 := (Finset.mem_filter.mp hy).2
      exact Prod.ext (hx1.trans hy1.symm) hxy
    · intro j hj
      have hkj : k < j := (Finset.mem_filter.mp hj).2
      refine ⟨(k, j), ?_, rfl⟩
      simp only [S3, S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨hkj, trivial⟩
    · intro x hx
      rw [(Finset.mem_filter.mp hx).2]

private lemma vanderProd_ge_mul_pow {n : ℕ} {p : Fin (n + 1) → ℤ} {S : ℤ}
    (hS : 0 ≤ S) (hgap : ∀ i j : Fin (n + 1), i < j → S ≤ p j - p i)
    (hp : StrictMono p) (k : Fin (n + 1)) :
    S ^ n * vanderProd (p ∘ k.succAbove) ≤ vanderProd p := by
  rw [vanderProd_succ_eq p k]
  have h1 : S ^ (Finset.univ.filter (fun i : Fin (n + 1) => i < k)).card ≤
      ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i < k), (p k - p i) := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => hS) (fun i hi => hgap i k (Finset.mem_filter.mp hi).2)
  have h2 : S ^ (Finset.univ.filter (fun j : Fin (n + 1) => k < j)).card ≤
      ∏ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => k < j), (p j - p k) := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => hS) (fun j hj => hgap k j (Finset.mem_filter.mp hj).2)
  have hcard :
      (Finset.univ.filter (fun i : Fin (n + 1) => i < k)).card +
      (Finset.univ.filter (fun j : Fin (n + 1) => k < j)).card = n := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun i : Fin (n + 1) => i < k))
        (Finset.univ.filter (fun j : Fin (n + 1) => k < j)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact lt_asymm (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
    have hunion :
        (Finset.univ.filter (fun i : Fin (n + 1) => i < k)) ∪
        (Finset.univ.filter (fun j : Fin (n + 1) => k < j)) = Finset.univ.erase k := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        and_true]
      exact ⟨fun h => h.elim ne_of_lt ne_of_gt, fun h => lt_or_gt_of_ne h⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ k),
      Finset.card_fin]
    omega
  have hvpos : 0 ≤ vanderProd (p ∘ k.succAbove) :=
    le_of_lt (vanderProd_pos (hp.comp k.strictMono_succAbove))
  have hpow : S ^ n =
      S ^ (Finset.univ.filter (fun i : Fin (n + 1) => i < k)).card *
      S ^ (Finset.univ.filter (fun j : Fin (n + 1) => k < j)).card := by
    rw [← pow_add, hcard]
  have h12 : S ^ n ≤
      (∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i < k), (p k - p i)) *
      (∏ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => k < j), (p j - p k)) := by
    rw [hpow]
    exact mul_le_mul h1 h2 (pow_nonneg hS _) (le_trans (pow_nonneg hS _) h1)
  calc S ^ n * vanderProd (p ∘ k.succAbove)
      = vanderProd (p ∘ k.succAbove) * S ^ n := mul_comm _ _
    _ ≤ vanderProd (p ∘ k.succAbove) *
          ((∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i < k), (p k - p i)) *
           (∏ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => k < j), (p j - p k))) :=
        mul_le_mul_of_nonneg_left h12 hvpos
    _ = vanderProd (p ∘ k.succAbove) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i < k), (p k - p i)) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => k < j), (p j - p k)) := by ring

private lemma sum_sub_fin (n : ℕ) :
    ∑ i : Fin n, (n - 1 - i.val) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, add_zero]
    have hrewrite : ∑ i : Fin m, (m - i.val) = (∑ i : Fin m, (m - 1 - i.val)) + m := by
      have h1 : ∑ i : Fin m, (m - i.val) = ∑ i : Fin m, ((m - 1 - i.val) + 1) := by
        apply Finset.sum_congr rfl
        intro i _
        omega
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
    rw [hrewrite, ih]
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · subst hk
      have h1 : (k + k) * (k + k - 1) / 2 = k * (2 * k - 1) := by
        have : (k + k) * (k + k - 1) = 2 * (k * (2 * k - 1)) := by
          cases k with
          | zero => simp
          | succ k' =>
            have ha : k' + 1 + (k' + 1) - 1 = 2 * k' + 1 := by omega
            have hb : 2 * (k' + 1) - 1 = 2 * k' + 1 := by omega
            rw [ha, hb]; ring
        rw [this, Nat.mul_div_right _ (by omega)]
      have h2 : (k + k + 1) * (k + k) / 2 = (2 * k + 1) * k := by
        have : (k + k + 1) * (k + k) = 2 * ((2 * k + 1) * k) := by ring
        rw [this, Nat.mul_div_right _ (by omega)]
      rw [h1, h2]
      cases k with
      | zero => simp
      | succ k' =>
        have : 2 * (k' + 1) - 1 = 2 * k' + 1 := by omega
        rw [this]
        ring
    · subst hk
      have h1 : (2 * k + 1) * (2 * k + 1 - 1) / 2 = (2 * k + 1) * k := by
        have : (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) := by
          have : 2 * k + 1 - 1 = 2 * k := by omega
          rw [this]; ring
        rw [this, Nat.mul_div_right _ (by omega)]
      have h2 : (2 * k + 1 + 1) * (2 * k + 1) / 2 = (k + 1) * (2 * k + 1) := by
        have : (2 * k + 1 + 1) * (2 * k + 1) = 2 * ((k + 1) * (2 * k + 1)) := by ring
        rw [this, Nat.mul_div_right _ (by omega)]
      rw [h1, h2]
      ring

private lemma vanderProd_le_pow {n : ℕ} {p : Fin n → ℤ} {T : ℤ}
    (hp : StrictMono p) (hwidth : ∀ i j : Fin n, i < j → p j - p i ≤ T) :
    vanderProd p ≤ T ^ (n * (n - 1) / 2) := by
  have hcard :
      ((Finset.univ ×ˢ Finset.univ).filter (fun x : Fin n × Fin n => x.1 < x.2)).card =
        n * (n - 1) / 2 := by
    have h1 : (Finset.univ ×ˢ Finset.univ).filter (fun x : Fin n × Fin n => x.1 < x.2) =
        Finset.univ.biUnion (fun i : Fin n =>
          (Finset.univ.filter (fun j : Fin n => i < j)).image (fun j => (i, j))) := by
      ext ⟨i, j⟩
      simp
    rw [h1, Finset.card_biUnion]
    · have hsum : ∑ i : Fin n, ((Finset.univ.filter (fun j : Fin n => i < j)).image (fun j => (i, j))).card
          = ∑ i : Fin n, (n - 1 - i.val) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
        have : Finset.univ.filter (fun j : Fin n => i < j) =
            (Finset.Ioo i.val n).attach.image (fun x => ⟨x.1, (Finset.mem_Ioo.mp x.2).2⟩) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ioo]
          constructor
          · intro h; exact ⟨j.val, ⟨h, j.isLt⟩, rfl⟩
          · rintro ⟨m, ⟨hm1, _⟩, rfl⟩; exact hm1
        rw [this, Finset.card_image_of_injective]
        · rw [Finset.card_attach, Nat.card_Ioo]; omega
        · intro x y h; exact Subtype.ext (congrArg Fin.val h)
      rw [hsum, sum_sub_fin]
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hxi hxj
      simp only [Finset.mem_image] at hxi hxj
      rcases hxi with ⟨a, _, rfl⟩
      rcases hxj with ⟨b, _, h⟩
      exact hij (congrArg Prod.fst h).symm
  rw [vanderProd_eq_prod_pairs, ← hcard, ← Finset.prod_const]
  apply Finset.prod_le_prod
  · intro x hx
    linarith [hp (Finset.mem_filter.mp hx).2]
  · intro x hx
    exact hwidth x.1 x.2 (Finset.mem_filter.mp hx).2

private lemma coeff_prod_C_sub_X {α : Type*} [DecidableEq α] (s : Finset α) (p : α → ℤ) :
    (∏ i ∈ s, (Polynomial.C (p i) - Polynomial.X)).coeff 0 = (∏ i ∈ s, p i) ∧
    (∏ i ∈ s, (Polynomial.C (p i) - Polynomial.X)).coeff 1 = - ∑ k ∈ s, ∏ i ∈ s.erase k, p i := by
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h0 : ((Polynomial.C (p a) - Polynomial.X) * ∏ i ∈ s, (Polynomial.C (p i) - Polynomial.X)).coeff 0 =
        p a * (∏ i ∈ s, (Polynomial.C (p i) - Polynomial.X)).coeff 0 := by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero, sub_zero]
    have h1 : ((Polynomial.C (p a) - Polynomial.X) * ∏ i ∈ s, (Polynomial.C (p i) - Polynomial.X)).coeff 1 =
        p a * (∏ i ∈ s, (Polynomial.C (p i) - Polynomial.X)).coeff 1 -
          (∏ i ∈ s, (Polynomial.C (p i) - Polynomial.X)).coeff 0 := by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
    constructor
    · rw [h0, ih.1, Finset.prod_insert ha]
    · rw [h1, ih.1, ih.2, Finset.sum_insert ha, Finset.erase_insert ha]
      have hsum : ∑ k ∈ s, ∏ i ∈ (insert a s).erase k, p i =
          p a * ∑ k ∈ s, ∏ i ∈ s.erase k, p i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        have hne : a ≠ k := fun h => ha (h ▸ hk)
        rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
      rw [hsum]
      ring

private lemma det_missing_one {r : ℕ} (p : Fin (r + 1) → ℤ) :
    (Matrix.of (fun i j : Fin (r + 1) =>
      if j = 0 then (1 : ℤ) else p i ^ (j.val + 1))).det =
      (∑ k : Fin (r + 1), ∏ i ∈ Finset.univ.erase k, p i) * vanderProd p := by
  let v : Fin (r + 2) → Polynomial ℤ :=
    Fin.cases Polynomial.X (fun i => Polynomial.C (p i))
  have hv0 : v 0 = Polynomial.X := rfl
  have hvs : ∀ i : Fin (r + 1), v i.succ = Polynomial.C (p i) := fun _ => rfl
  have hW1 : (Matrix.vandermonde v).det =
      Polynomial.C (vanderProd p) * ∏ j : Fin (r + 1), (Polynomial.C (p j) - Polynomial.X) := by
    rw [Matrix.det_vandermonde, Fin.prod_univ_succ]
    have hfirst : ∏ j ∈ Finset.Ioi (0 : Fin (r + 2)), (v j - v 0) =
        ∏ j : Fin (r + 1), (Polynomial.C (p j) - Polynomial.X) := by
      symm
      refine Finset.prod_bij (fun j _ => j.succ) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_Ioi.mpr (Fin.succ_pos j)
      · intro _ _ _ _ h; exact Fin.succ_injective _ h
      · intro b hb
        have hb0 : b ≠ 0 := ne_of_gt (Finset.mem_Ioi.mp hb)
        exact ⟨b.pred hb0, Finset.mem_univ _, Fin.succ_pred b hb0⟩
      · intro j _; rw [hvs, hv0]
    have hrest : ∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i.succ, (v j - v i.succ) =
        Polynomial.C (vanderProd p) := by
      unfold vanderProd
      rw [map_prod]
      apply Finset.prod_congr rfl
      intro i _
      rw [map_prod]
      symm
      refine Finset.prod_bij (fun j _ => j.succ) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_Ioi.mpr (Fin.succ_lt_succ_iff.mpr (Finset.mem_Ioi.mp hj))
      · intro _ _ _ _ h; exact Fin.succ_injective _ h
      · intro b hb
        have hlt : i.succ < b := Finset.mem_Ioi.mp hb
        have hb0 : b ≠ 0 := ne_of_gt (lt_trans (Fin.succ_pos i) hlt)
        refine ⟨b.pred hb0, Finset.mem_Ioi.mpr ?_, Fin.succ_pred b hb0⟩
        rw [← Fin.succ_lt_succ_iff, Fin.succ_pred b hb0]
        exact hlt
      · intro j _; rw [hvs, hvs, map_sub]
    rw [hfirst, hrest, mul_comm]
  let j1 : Fin (r + 2) := ⟨1, by omega⟩
  have hW2 : ((Matrix.vandermonde v).det).coeff 1 =
      - (Matrix.of (fun i j : Fin (r + 1) =>
        if j = 0 then (1 : ℤ) else p i ^ (j.val + 1))).det := by
    rw [Matrix.det_succ_row_zero, Polynomial.finsetSum_coeff]
    have hterm : ∀ j : Fin (r + 2),
        ((-1 : Polynomial ℤ) ^ j.val * (Matrix.vandermonde v) 0 j *
          ((Matrix.vandermonde v).submatrix Fin.succ j.succAbove).det).coeff 1 =
        if j = j1 then
          - (Matrix.of (fun i k : Fin (r + 1) =>
              if k = 0 then (1 : ℤ) else p i ^ (k.val + 1))).det
        else 0 := by
      intro j
      have hsub : ((Matrix.vandermonde v).submatrix Fin.succ j.succAbove).det =
          Polynomial.C ((Matrix.of (fun i k : Fin (r + 1) => p i ^ (j.succAbove k).val)).det) := by
        rw [RingHom.map_det]
        congr 1
        ext i k
        simp [Matrix.vandermonde, hvs]
      rw [hsub]
      have hentry : (Matrix.vandermonde v) 0 j = Polynomial.X ^ j.val := by
        simp [Matrix.vandermonde, hv0]
      rw [hentry]
      have hpow : (-1 : Polynomial ℤ) ^ j.val = Polynomial.C ((-1 : ℤ) ^ j.val) := by
        simp
      rw [hpow, mul_assoc, mul_comm (Polynomial.X ^ j.val), ← mul_assoc, ← map_mul,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hj : j = j1
      · subst hj
        have hj1v : j1.val = 1 := rfl
        rw [hj1v]
        simp only [↓reduceIte, pow_one, neg_one_mul, mul_one]
        congr 1
        congr 1
        ext i k
        by_cases hk : k = 0
        · subst hk
          have h0 : (j1.succAbove 0).val = 0 := by
            simp [j1, Fin.succAbove]
          simp [h0]
        · have hkpos : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk (Fin.ext h))
          have hval : (j1.succAbove k).val = k.val + 1 := by
            simp only [j1, Fin.succAbove]
            split_ifs with h
            · exfalso
              have : k.val < 1 := h
              omega
            · simp
          simp only [Matrix.of_apply, hk, ↓reduceIte, hval]
      · have hjval : j.val ≠ 1 := fun h => hj (Fin.ext h)
        rw [if_neg (Ne.symm hjval), if_neg hj, mul_zero]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' Finset.univ j1]
    simp
  have hC1 : ((Matrix.vandermonde v).det).coeff 1 =
      - (vanderProd p * ∑ k : Fin (r + 1), ∏ i ∈ Finset.univ.erase k, p i) := by
    rw [hW1, Polynomial.coeff_C_mul, (coeff_prod_C_sub_X Finset.univ p).2]
    ring
  linarith

private lemma det_shift_one {r : ℕ} (p : Fin (r + 1) → ℤ) :
    (Matrix.of (fun i j : Fin (r + 1) => p i ^ (j.val + 1))).det =
      (∏ i : Fin (r + 1), p i) * vanderProd p := by
  have heq : Matrix.of (fun i j : Fin (r + 1) => p i ^ (j.val + 1)) =
      Matrix.of (fun i j : Fin (r + 1) => p i * Matrix.vandermonde p i j) := by
    ext i j
    simp [Matrix.vandermonde, pow_succ']
  rw [heq, Matrix.det_mul_column, det_vandermonde_eq]

theorem determinant_bound {r : ℕ} (hr : 2 ≤ r) {b c S T : ℕ}
    (hbc : b ≤ c) (hS : 1 ≤ S)
    (p : Fin (r + 1) → ℕ) (t eps : Fin (r + 1) → ℕ)
    (hp_mono : StrictMono p)
    (hp_lo : ∀ i, b < 2 * p i)
    (hp_hi : ∀ i, p i ≤ b)
    (hp_gap : ∀ i j : Fin (r + 1), i < j → S ≤ p j - p i)
    (hp_width : ∀ i j : Fin (r + 1), i < j → p j - p i ≤ T)
    (heps : ∀ i, eps i < b)
    (heq : ∀ i, t i * p i ^ 2 = c + p i + eps i)
    (hNV : 2 ^ r * b ^ (r + 1) < c * S ^ r) :
    b ^ (r + 2) < 2 ^ (2 * r + 3) * (r + 2) * c * T ^ ((r + 1) * r / 2) := by
  let pz : Fin (r + 1) → ℤ := fun i => (p i : ℤ)
  let tz : Fin (r + 1) → ℤ := fun i => (t i : ℤ)
  let ez : Fin (r + 1) → ℤ := fun i => (eps i : ℤ)
  have hpz_mono : StrictMono pz := fun i j hij => Int.ofNat_lt.mpr (hp_mono hij)
  have hVpos : 0 < vanderProd pz := vanderProd_pos hpz_mono
  have hb_pos : 0 < b := by
    have h1 := hp_lo 0
    have h2 := hp_hi 0
    omega
  let M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
    Matrix.of (fun i j => if j = 0 then tz i else pz i ^ (j.val - 1))
  let A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
    Matrix.of (fun i j => if j = 0 then (c : ℤ) + pz i + ez i else pz i ^ (j.val + 1))
  have hscale : A = Matrix.of (fun i j => pz i ^ 2 * M i j) := by
    ext i j
    by_cases hj : j = 0
    · subst hj
      simp only [A, M, Matrix.of_apply, ↓reduceIte]
      have h1 : (t i : ℤ) * (p i : ℤ) ^ 2 = (c : ℤ) + (p i : ℤ) + (eps i : ℤ) := by
        exact_mod_cast heq i
      dsimp only [pz, tz, ez]
      linarith
    · simp only [A, M, Matrix.of_apply, hj, ↓reduceIte]
      have hj1 : 1 ≤ j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
      rw [← pow_add]
      congr 1
      omega
  have hdet_scale : A.det = (∏ i : Fin (r + 1), pz i ^ 2) * M.det := by
    rw [hscale, Matrix.det_mul_column]
  let A0 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
    Matrix.of (fun i j => if j = 0 then (1 : ℤ) else pz i ^ (j.val + 1))
  let A1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
    Matrix.of (fun i j => if j = 0 then pz i else pz i ^ (j.val + 1))
  let Ae : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
    Matrix.of (fun i j => if j = 0 then ez i else pz i ^ (j.val + 1))
  have hsplit : A.det = (c : ℤ) * A0.det + A1.det + Ae.det := by
    have hA_upd : A = A0.updateCol 0 (((c : ℤ) • (fun _ : Fin (r + 1) => (1 : ℤ)) + pz) + ez) := by
      ext i j
      by_cases hj : j = 0
      · subst hj; simp [A, A0]
      · simp [A, A0, hj]
    have hA1_upd : A1 = A0.updateCol 0 pz := by
      ext i j
      by_cases hj : j = 0
      · subst hj; simp [A1, A0]
      · simp [A1, A0, hj]
    have hAe_upd : Ae = A0.updateCol 0 ez := by
      ext i j
      by_cases hj : j = 0
      · subst hj; simp [Ae, A0]
      · simp [Ae, A0, hj]
    have hA0_upd : A0 = A0.updateCol 0 (fun _ => (1 : ℤ)) := by
      ext i j
      by_cases hj : j = 0
      · subst hj; simp [A0]
      · simp [A0, hj]
    rw [hA_upd, Matrix.det_updateCol_add, Matrix.det_updateCol_add, Matrix.det_updateCol_smul,
      ← hA0_upd, ← hA1_upd, ← hAe_upd]
  have hA0_det : A0.det = (∑ k : Fin (r + 1), ∏ i ∈ Finset.univ.erase k, pz i) * vanderProd pz :=
    det_missing_one pz
  have hA1_det : A1.det = (∏ i : Fin (r + 1), pz i) * vanderProd pz := by
    have hA1_eq : A1 = Matrix.of (fun i j : Fin (r + 1) => pz i ^ (j.val + 1)) := by
      ext i j
      by_cases hj : j = 0
      · subst hj; simp [A1]
      · simp [A1, hj]
    rw [hA1_eq, det_shift_one]
  have hAe_bound : (S : ℤ) ^ r * |Ae.det| ≤ ((r + 1 : ℕ) : ℤ) * (b : ℤ) ^ (2 * r + 1) * vanderProd pz := by
    have hexp : Ae.det = ∑ k : Fin (r + 1),
        (-1 : ℤ) ^ (k.val + 0) * ez k *
          ((∏ i : Fin r, pz (k.succAbove i) ^ 2) * vanderProd (pz ∘ k.succAbove)) := by
      rw [Matrix.det_succ_column Ae 0]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Fin.val_zero, Ae, Matrix.of_apply, ↓reduceIte]
      congr 1
      have hsub : (Ae.submatrix k.succAbove (0 : Fin (r + 1)).succAbove) =
          Matrix.of (fun i j : Fin r => pz (k.succAbove i) ^ 2 * Matrix.vandermonde (pz ∘ k.succAbove) i j) := by
        ext i j
        simp only [Matrix.submatrix_apply, Ae, Matrix.of_apply, Matrix.vandermonde, Function.comp_apply]
        have hne : (0 : Fin (r + 1)).succAbove j ≠ 0 := Fin.succAbove_ne 0 j
        simp only [hne, ↓reduceIte]
        have hval : ((0 : Fin (r + 1)).succAbove j).val = j.val + 1 := by simp [Fin.succAbove]
        rw [hval, ← pow_add]
        congr 1
        omega
      rw [hsub, Matrix.det_mul_column, det_vandermonde_eq]
    have habs : |Ae.det| ≤ ∑ k : Fin (r + 1),
        ez k * ((∏ i : Fin r, pz (k.succAbove i) ^ 2) * vanderProd (pz ∘ k.succAbove)) := by
      rw [hexp]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
      have hneg1 : |(-1 : ℤ) ^ (k.val + 0)| = 1 := by simp
      have hez0 : 0 ≤ ez k := Int.natCast_nonneg _
      have hprod0 : 0 ≤ ∏ i : Fin r, pz (k.succAbove i) ^ 2 :=
        Finset.prod_nonneg (fun _ _ => sq_nonneg _)
      have hv0 : 0 ≤ vanderProd (pz ∘ k.succAbove) :=
        le_of_lt (vanderProd_pos (hpz_mono.comp k.strictMono_succAbove))
      rw [abs_mul, abs_mul, hneg1, one_mul, abs_of_nonneg hez0, abs_of_nonneg (mul_nonneg hprod0 hv0)]
    calc (S : ℤ) ^ r * |Ae.det|
        ≤ (S : ℤ) ^ r * ∑ k : Fin (r + 1),
            ez k * ((∏ i : Fin r, pz (k.succAbove i) ^ 2) * vanderProd (pz ∘ k.succAbove)) :=
          mul_le_mul_of_nonneg_left habs (pow_nonneg (Int.natCast_nonneg S) r)
      _ = ∑ k : Fin (r + 1),
            ez k * (∏ i : Fin r, pz (k.succAbove i) ^ 2) *
              ((S : ℤ) ^ r * vanderProd (pz ∘ k.succAbove)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _; ring
      _ ≤ ∑ _k : Fin (r + 1), (b : ℤ) * (b : ℤ) ^ (2 * r) * vanderProd pz := by
          apply Finset.sum_le_sum
          intro k _
          have he1 : ez k ≤ (b : ℤ) := Int.ofNat_le.mpr (le_of_lt (heps k))
          have hprod : ∏ i : Fin r, pz (k.succAbove i) ^ 2 ≤ (b : ℤ) ^ (2 * r) := by
            have : (b : ℤ) ^ (2 * r) = ∏ _i : Fin r, (b : ℤ) ^ 2 := by
              rw [Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm]
            rw [this]
            apply Finset.prod_le_prod (fun _ _ => sq_nonneg _)
            intro i _
            have hpi : pz (k.succAbove i) ≤ (b : ℤ) := Int.ofNat_le.mpr (hp_hi _)
            have hp0 : 0 ≤ pz (k.succAbove i) := Int.natCast_nonneg _
            nlinarith
          have hvle : (S : ℤ) ^ r * vanderProd (pz ∘ k.succAbove) ≤ vanderProd pz := by
            refine vanderProd_ge_mul_pow (Int.natCast_nonneg S) ?_ hpz_mono k
            intro i j hij
            have hle : p i ≤ p j := le_of_lt (hp_mono hij)
            have hg : (S : ℤ) ≤ ((p j - p i : ℕ) : ℤ) := Int.ofNat_le.mpr (hp_gap i j hij)
            rw [Int.ofNat_sub hle] at hg
            exact hg
          have hprod0 : 0 ≤ ∏ i : Fin r, pz (k.succAbove i) ^ 2 :=
            Finset.prod_nonneg (fun _ _ => sq_nonneg _)
          have hv0 : 0 ≤ (S : ℤ) ^ r * vanderProd (pz ∘ k.succAbove) :=
            mul_nonneg (pow_nonneg (Int.natCast_nonneg S) r)
              (le_of_lt (vanderProd_pos (hpz_mono.comp k.strictMono_succAbove)))
          have hm1 : ez k * (∏ i : Fin r, pz (k.succAbove i) ^ 2) ≤ (b : ℤ) * (b : ℤ) ^ (2 * r) :=
            mul_le_mul he1 hprod hprod0 (Int.natCast_nonneg b)
          exact mul_le_mul hm1 hvle hv0 (mul_nonneg (Int.natCast_nonneg b) (pow_nonneg (Int.natCast_nonneg b) _))
      _ = ((r + 1 : ℕ) : ℤ) * (b : ℤ) ^ (2 * r + 1) * vanderProd pz := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          ring
  have hmain_lo : ((r + 1 : ℕ) : ℤ) * (c : ℤ) * (b : ℤ) ^ r * vanderProd pz ≤
      (2 : ℤ) ^ r * ((c : ℤ) * A0.det + A1.det) := by
    have hA1_nonneg : 0 ≤ A1.det := by
      rw [hA1_det]
      exact mul_nonneg (Finset.prod_nonneg (fun _ _ => Int.natCast_nonneg _)) (le_of_lt hVpos)
    have hsum_lo : ((r + 1 : ℕ) : ℤ) * (b : ℤ) ^ r ≤
        (2 : ℤ) ^ r * ∑ k : Fin (r + 1), ∏ i ∈ Finset.univ.erase k, pz i := by
      rw [Finset.mul_sum]
      calc ((r + 1 : ℕ) : ℤ) * (b : ℤ) ^ r
          = ∑ _k : Fin (r + 1), (b : ℤ) ^ r := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ ≤ ∑ k : Fin (r + 1), (2 : ℤ) ^ r * ∏ i ∈ Finset.univ.erase k, pz i := by
            apply Finset.sum_le_sum
            intro k _
            have hcard : (Finset.univ.erase k).card = r := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]; omega
            have hbpow : (b : ℤ) ^ r = ∏ _i ∈ Finset.univ.erase k, (b : ℤ) := by
              rw [Finset.prod_const, hcard]
            have h2pow : (2 : ℤ) ^ r = ∏ _i ∈ Finset.univ.erase k, (2 : ℤ) := by
              rw [Finset.prod_const, hcard]
            rw [hbpow, h2pow, ← Finset.prod_mul_distrib]
            apply Finset.prod_le_prod (fun _ _ => Int.natCast_nonneg b)
            intro i _
            have := hp_lo i
            dsimp only [pz]
            omega
    rw [mul_add]
    have h1 : ((r + 1 : ℕ) : ℤ) * (c : ℤ) * (b : ℤ) ^ r * vanderProd pz ≤
        (2 : ℤ) ^ r * ((c : ℤ) * A0.det) := by
      rw [hA0_det]
      have : (2 : ℤ) ^ r * ((c : ℤ) * ((∑ k : Fin (r + 1), ∏ i ∈ Finset.univ.erase k, pz i) * vanderProd pz)) =
          (c : ℤ) * ((2 : ℤ) ^ r * ∑ k : Fin (r + 1), ∏ i ∈ Finset.univ.erase k, pz i) * vanderProd pz := by ring
      rw [this]
      have hLHS : ((r + 1 : ℕ) : ℤ) * (c : ℤ) * (b : ℤ) ^ r * vanderProd pz =
          (c : ℤ) * (((r + 1 : ℕ) : ℤ) * (b : ℤ) ^ r) * vanderProd pz := by ring
      rw [hLHS]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum_lo (Int.natCast_nonneg c)) (le_of_lt hVpos)
    have h2 : 0 ≤ (2 : ℤ) ^ r * A1.det := mul_nonneg (by positivity) hA1_nonneg
    linarith
  have hAe_lt : |Ae.det| < (c : ℤ) * A0.det + A1.det := by
    have hNVz : (2 : ℤ) ^ r * (b : ℤ) ^ (r + 1) < (c : ℤ) * (S : ℤ) ^ r := by exact_mod_cast hNV
    have hpos_factor : 0 < (2 : ℤ) ^ r * (S : ℤ) ^ r := by positivity
    have h1 : (2 : ℤ) ^ r * (S : ℤ) ^ r * |Ae.det| ≤
        (2 : ℤ) ^ r * (((r + 1 : ℕ) : ℤ) * (b : ℤ) ^ (2 * r + 1) * vanderProd pz) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hAe_bound (by positivity)
    have h2 : (2 : ℤ) ^ r * (((r + 1 : ℕ) : ℤ) * (b : ℤ) ^ (2 * r + 1) * vanderProd pz) <
        ((r + 1 : ℕ) : ℤ) * (c : ℤ) * (b : ℤ) ^ r * (S : ℤ) ^ r * vanderProd pz := by
      have hr1 : (0 : ℤ) < ((r + 1 : ℕ) : ℤ) := by positivity
      have hbpos : (0 : ℤ) < (b : ℤ) := Int.natCast_pos.mpr hb_pos
      have hfactor : 0 < ((r + 1 : ℕ) : ℤ) * (b : ℤ) ^ r * vanderProd pz := by positivity
      have hL : (2 : ℤ) ^ r * (((r + 1 : ℕ) : ℤ) * (b : ℤ) ^ (2 * r + 1) * vanderProd pz) =
          ((2 : ℤ) ^ r * (b : ℤ) ^ (r + 1)) * (((r + 1 : ℕ) : ℤ) * (b : ℤ) ^ r * vanderProd pz) := by
        have : (b : ℤ) ^ (2 * r + 1) = (b : ℤ) ^ (r + 1) * (b : ℤ) ^ r := by rw [← pow_add]; congr 1; omega
        rw [this]; ring
      have hR : ((r + 1 : ℕ) : ℤ) * (c : ℤ) * (b : ℤ) ^ r * (S : ℤ) ^ r * vanderProd pz =
          ((c : ℤ) * (S : ℤ) ^ r) * (((r + 1 : ℕ) : ℤ) * (b : ℤ) ^ r * vanderProd pz) := by ring
      rw [hL, hR]
      exact mul_lt_mul_of_pos_right hNVz hfactor
    have h3 : ((r + 1 : ℕ) : ℤ) * (c : ℤ) * (b : ℤ) ^ r * (S : ℤ) ^ r * vanderProd pz ≤
        (2 : ℤ) ^ r * (S : ℤ) ^ r * ((c : ℤ) * A0.det + A1.det) := by
      have hL : ((r + 1 : ℕ) : ℤ) * (c : ℤ) * (b : ℤ) ^ r * (S : ℤ) ^ r * vanderProd pz =
          (S : ℤ) ^ r * (((r + 1 : ℕ) : ℤ) * (c : ℤ) * (b : ℤ) ^ r * vanderProd pz) := by ring
      have hR : (2 : ℤ) ^ r * (S : ℤ) ^ r * ((c : ℤ) * A0.det + A1.det) =
          (S : ℤ) ^ r * ((2 : ℤ) ^ r * ((c : ℤ) * A0.det + A1.det)) := by ring
      rw [hL, hR]
      exact mul_le_mul_of_nonneg_left hmain_lo (by positivity)
    nlinarith
  have hAdet_pos : 0 < A.det := by
    rw [hsplit]
    have := neg_abs_le Ae.det
    linarith
  have hmain_hi : (c : ℤ) * A0.det + A1.det ≤ ((r + 2 : ℕ) : ℤ) * (c : ℤ) * (b : ℤ) ^ r * vanderProd pz := by
    rw [hA0_det, hA1_det]
    have hsum_hi : ∑ k : Fin (r + 1), ∏ i ∈ Finset.univ.erase k, pz i ≤ ((r + 1 : ℕ) : ℤ) * (b : ℤ) ^ r := by
      calc ∑ k : Fin (r + 1), ∏ i ∈ Finset.univ.erase k, pz i
          ≤ ∑ _k : Fin (r + 1), (b : ℤ) ^ r := by
            apply Finset.sum_le_sum
            intro k _
            have hcard : (Finset.univ.erase k).card = r := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]; omega
            have hbpow : (b : ℤ) ^ r = ∏ _i ∈ Finset.univ.erase k, (b : ℤ) := by
              rw [Finset.prod_const, hcard]
            rw [hbpow]
            exact Finset.prod_le_prod (fun _ _ => Int.natCast_nonneg _) (fun i _ => Int.ofNat_le.mpr (hp_hi i))
        _ = ((r + 1 : ℕ) : ℤ) * (b : ℤ) ^ r := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hprod_hi : ∏ i : Fin (r + 1), pz i ≤ (b : ℤ) ^ (r + 1) := by
      have : (b : ℤ) ^ (r + 1) = ∏ _i : Fin (r + 1), (b : ℤ) := by
        rw [Finset.prod_const, Finset.card_fin]
      rw [this]
      exact Finset.prod_le_prod (fun _ _ => Int.natCast_nonneg _) (fun i _ => Int.ofNat_le.mpr (hp_hi i))
    have h1 : (c : ℤ) * ((∑ k : Fin (r + 1), ∏ i ∈ Finset.univ.erase k, pz i) * vanderProd pz) ≤
        ((r + 1 : ℕ) : ℤ) * (c : ℤ) * (b : ℤ) ^ r * vanderProd pz := by
      have hL : (c : ℤ) * ((∑ k : Fin (r + 1), ∏ i ∈ Finset.univ.erase k, pz i) * vanderProd pz) =
          (c : ℤ) * (∑ k : Fin (r + 1), ∏ i ∈ Finset.univ.erase k, pz i) * vanderProd pz := by ring
      have hR : ((r + 1 : ℕ) : ℤ) * (c : ℤ) * (b : ℤ) ^ r * vanderProd pz =
          (c : ℤ) * (((r + 1 : ℕ) : ℤ) * (b : ℤ) ^ r) * vanderProd pz := by ring
      rw [hL, hR]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum_hi (Int.natCast_nonneg c)) (le_of_lt hVpos)
    have h2 : (∏ i : Fin (r + 1), pz i) * vanderProd pz ≤ (c : ℤ) * (b : ℤ) ^ r * vanderProd pz := by
      have hbc' : (b : ℤ) ^ (r + 1) ≤ (c : ℤ) * (b : ℤ) ^ r := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hbc) (pow_nonneg (Int.natCast_nonneg b) r)
      exact mul_le_mul_of_nonneg_right (le_trans hprod_hi hbc') (le_of_lt hVpos)
    have h3 : ((r + 1 : ℕ) : ℤ) * (c : ℤ) * (b : ℤ) ^ r * vanderProd pz +
        (c : ℤ) * (b : ℤ) ^ r * vanderProd pz =
        ((r + 2 : ℕ) : ℤ) * (c : ℤ) * (b : ℤ) ^ r * vanderProd pz := by
      push_cast; ring
    linarith
  have hAdet_lt : A.det < 2 * (((r + 2 : ℕ) : ℤ) * (c : ℤ) * (b : ℤ) ^ r * vanderProd pz) := by
    have h1 : A.det < 2 * ((c : ℤ) * A0.det + A1.det) := by
      rw [hsplit]
      have := le_abs_self Ae.det
      linarith
    linarith
  have hprod_le_A : ∏ i : Fin (r + 1), pz i ^ 2 ≤ A.det := by
    have hprod_nonneg : 0 ≤ ∏ i : Fin (r + 1), pz i ^ 2 :=
      Finset.prod_nonneg (fun _ _ => sq_nonneg _)
    have hMpos : 1 ≤ M.det := by
      have : 0 < M.det := by
        by_contra! hle
        have : (∏ i : Fin (r + 1), pz i ^ 2) * M.det ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hprod_nonneg hle
        linarith
      omega
    calc ∏ i : Fin (r + 1), pz i ^ 2
        = (∏ i : Fin (r + 1), pz i ^ 2) * 1 := (mul_one _).symm
      _ ≤ (∏ i : Fin (r + 1), pz i ^ 2) * M.det := mul_le_mul_of_nonneg_left hMpos hprod_nonneg
      _ = A.det := hdet_scale.symm
  have hb_lt_prod : (b : ℤ) ^ (2 * r + 2) < (2 : ℤ) ^ (2 * r + 2) * ∏ i : Fin (r + 1), pz i ^ 2 := by
    have h1 : (b : ℤ) ^ (2 * r + 2) = ∏ _i : Fin (r + 1), (b : ℤ) ^ 2 := by
      rw [Finset.prod_const, Finset.card_fin, ← pow_mul]; ring
    have h2 : (2 : ℤ) ^ (2 * r + 2) * ∏ i : Fin (r + 1), pz i ^ 2 =
        ∏ i : Fin (r + 1), (2 * pz i) ^ 2 := by
      have h2' : (2 : ℤ) ^ (2 * r + 2) = ∏ _i : Fin (r + 1), (2 : ℤ) ^ 2 := by
        rw [Finset.prod_const, Finset.card_fin, ← pow_mul]; ring
      rw [h2', ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _; ring
    rw [h1, h2]
    have hb2_pos : (0 : ℤ) < (b : ℤ) ^ 2 := by
      have : (0 : ℤ) < (b : ℤ) := Int.natCast_pos.mpr hb_pos
      positivity
    refine Finset.prod_lt_prod_of_nonempty (fun _ _ => hb2_pos) ?_ Finset.univ_nonempty
    intro i _
    have hlo : (b : ℤ) < 2 * pz i := by
      have hnat := hp_lo i
      have : (b : ℤ) < ((2 * p i : ℕ) : ℤ) := Int.ofNat_lt.mpr hnat
      push_cast at this
      exact this
    have hb0 : 0 ≤ (b : ℤ) := Int.natCast_nonneg b
    nlinarith
  have hV_le : vanderProd pz ≤ (T : ℤ) ^ ((r + 1) * r / 2) := by
    have h := vanderProd_le_pow hpz_mono (fun i j hij => by
      have hle : p i ≤ p j := le_of_lt (hp_mono hij)
      have hw : ((p j - p i : ℕ) : ℤ) ≤ (T : ℤ) := Int.ofNat_le.mpr (hp_width i j hij)
      rw [Int.ofNat_sub hle] at hw
      exact hw)
    simpa [Nat.add_sub_cancel] using h
  have hcomb : (b : ℤ) ^ (2 * r + 2) <
      (2 : ℤ) ^ (2 * r + 3) * ((r + 2 : ℕ) : ℤ) * (c : ℤ) * (b : ℤ) ^ r * (T : ℤ) ^ ((r + 1) * r / 2) := by
    have hstep1 : (2 : ℤ) ^ (2 * r + 2) * A.det <
        (2 : ℤ) ^ (2 * r + 2) * (2 * (((r + 2 : ℕ) : ℤ) * (c : ℤ) * (b : ℤ) ^ r * vanderProd pz)) :=
      mul_lt_mul_of_pos_left hAdet_lt (by positivity)
    have hstep2 : (2 : ℤ) ^ (2 * r + 2) * (∏ i : Fin (r + 1), pz i ^ 2) ≤ (2 : ℤ) ^ (2 * r + 2) * A.det :=
      mul_le_mul_of_nonneg_left hprod_le_A (by positivity)
    have hstep3 : (2 : ℤ) ^ (2 * r + 2) * (2 * (((r + 2 : ℕ) : ℤ) * (c : ℤ) * (b : ℤ) ^ r * vanderProd pz)) ≤
        (2 : ℤ) ^ (2 * r + 3) * ((r + 2 : ℕ) : ℤ) * (c : ℤ) * (b : ℤ) ^ r * (T : ℤ) ^ ((r + 1) * r / 2) := by
      have hL : (2 : ℤ) ^ (2 * r + 2) * (2 * (((r + 2 : ℕ) : ℤ) * (c : ℤ) * (b : ℤ) ^ r * vanderProd pz)) =
          ((2 : ℤ) ^ (2 * r + 3) * ((r + 2 : ℕ) : ℤ) * (c : ℤ) * (b : ℤ) ^ r) * vanderProd pz := by
        rw [pow_succ]; ring
      rw [hL]
      exact mul_le_mul_of_nonneg_left hV_le (by positivity)
    linarith
  have hcomb_nat : b ^ (2 * r + 2) <
      2 ^ (2 * r + 3) * (r + 2) * c * b ^ r * T ^ ((r + 1) * r / 2) := by
    exact_mod_cast hcomb
  have hLHS : b ^ (2 * r + 2) = b ^ (r + 2) * b ^ r := by rw [← pow_add]; congr 1; omega
  have hRHS : 2 ^ (2 * r + 3) * (r + 2) * c * b ^ r * T ^ ((r + 1) * r / 2) =
      (2 ^ (2 * r + 3) * (r + 2) * c * T ^ ((r + 1) * r / 2)) * b ^ r := by ring
  rw [hLHS, hRHS] at hcomb_nat
  exact Nat.lt_of_mul_lt_mul_right hcomb_nat

/- Part 1B: Dyadic prime count lower bound, Pigeonhole, and polynomial-height stratum bound -/

private lemma centralBinom_factorization_eq_zero_mid {p n : ℕ} (hp : p.Prime)
    (hpn : p ≤ n) (h3 : 2 * n < 3 * p) (hsq : 2 * n < p ^ 2) :
    n.centralBinom.factorization p = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.factorization_def _ hp]
  have hfact := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  have h2n_sub : 2 * n - n = n := by omega
  rw [h2n_sub] at hfact
  have hval : padicValNat p ((2 * n).choose n) + padicValNat p n.factorial + padicValNat p n.factorial =
      padicValNat p (2 * n).factorial := by
    have h1 := padicValNat.mul (p := p) (Nat.choose_pos (by omega : n ≤ 2 * n)).ne' (Nat.factorial_ne_zero n)
    have h2 := padicValNat.mul (p := p) (Nat.mul_pos (Nat.choose_pos (by omega : n ≤ 2 * n)) (Nat.factorial_pos n)).ne'
      (Nat.factorial_ne_zero n)
    rw [← hfact]
    omega
  have hIco12 : Finset.Ico 1 2 = {1} := rfl
  have hv1 : padicValNat p n.factorial = 1 := by
    have hlt : n < p ^ 2 := by nlinarith
    have hlog : Nat.log p n < 2 := Nat.log_lt_of_lt_pow (by omega) hlt
    rw [padicValNat_factorial hlog, hIco12, Finset.sum_singleton, pow_one]
    have h1 : 1 ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
    have h2 : n / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
    omega
  have hv2 : padicValNat p (2 * n).factorial = 2 := by
    have hlog : Nat.log p (2 * n) < 2 := Nat.log_lt_of_lt_pow (by omega) hsq
    rw [padicValNat_factorial hlog, hIco12, Finset.sum_singleton, pow_one]
    have h1 : 2 ≤ (2 * n) / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
    have h2 : (2 * n) / p < 3 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
    omega
  omega

private lemma pow_two_ge_lin_half : ∀ k : ℕ, 13 ≤ k →
    48 * (2 * k + 2) ≤ 2 ^ (k - 2) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hsub : k + 1 - 2 = (k - 2) + 1 := by omega
    rw [hsub, pow_succ']
    omega

private lemma dyadic_primes_lower {b : ℕ} (hb : 2 ^ 26 ≤ b) :
    b ≤ 8 * (Nat.log 2 b + 1) * ((Finset.Icc (b / 2 + 1) b).filter Nat.Prime).card := by
  set n := b / 2 with hn_def
  have hn_lo : 2 ^ 25 ≤ n := by omega
  have h2n_le : 2 * n ≤ b := by omega
  set P := (Finset.Icc (b / 2 + 1) b).filter Nat.Prime
  set P' := (Finset.Icc (n + 1) (2 * n)).filter Nat.Prime
  have hP'_sub : P' ⊆ P := by
    intro p hp
    simp only [P', P, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨by omega, by omega⟩, hp.2⟩
  have hP'_card : P'.card ≤ P.card := Finset.card_le_card hP'_sub
  set C := n.centralBinom
  have hC_ne : C ≠ 0 := Nat.centralBinom_ne_zero n
  have h4n : 4 ^ n < n * C := Nat.four_pow_lt_mul_centralBinom n (by omega)
  have hC_prod : C = ∏ p ∈ C.primeFactors, p ^ (C.factorization p) := by
    simpa [Finsupp.prod, Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self hC_ne).symm
  let S1 := C.primeFactors.filter (fun p => p ^ 2 ≤ 2 * n)
  let S2 := C.primeFactors.filter (fun p => 2 * n < p ^ 2 ∧ 3 * p ≤ 2 * n)
  let S3 := C.primeFactors.filter (fun p => n < p)
  have hS1_sub : S1 ⊆ C.primeFactors := Finset.filter_subset _ _
  have hS2_sub : S2 ⊆ C.primeFactors := Finset.filter_subset _ _
  have hS3_sub : S3 ⊆ C.primeFactors := Finset.filter_subset _ _
  have hC_sub : C.primeFactors ⊆ S1 ∪ S2 ∪ S3 := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hfac_ne : C.factorization p ≠ 0 :=
      (Nat.Prime.factorization_pos_of_dvd hprime hC_ne (Nat.dvd_of_mem_primeFactors hp)).ne'
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : p ^ 2 ≤ 2 * n
    · exact Or.inl (Or.inl ⟨hp, h1⟩)
    · push Not at h1
      by_cases h3 : n < p
      · exact Or.inr ⟨hp, h3⟩
      · push Not at h3
        by_cases h2 : 3 * p ≤ 2 * n
        · exact Or.inl (Or.inr ⟨hp, h1, h2⟩)
        · push Not at h2
          exfalso
          exact hfac_ne (centralBinom_factorization_eq_zero_mid hprime h3 h2 h1)
  have hpf_pos : ∀ p ∈ C.primeFactors, 1 ≤ p ^ (C.factorization p) := fun p hp =>
    Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
  have hpf_le : ∀ p ∈ C.primeFactors, p ^ (C.factorization p) ≤ 2 * n := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hle : C.factorization p ≤ Nat.log p (2 * n) := by
      simpa [C, Nat.centralBinom_eq_two_mul_choose] using Nat.factorization_choose_le_log (p := p) (n := 2 * n) (k := n)
    exact le_trans (Nat.pow_le_pow_right hprime.pos hle) (Nat.pow_log_le_self p (by omega))
  have hC_le_prod : C ≤
      (∏ p ∈ S1, p ^ (C.factorization p)) *
      (∏ p ∈ S2, p ^ (C.factorization p)) *
      (∏ p ∈ S3, p ^ (C.factorization p)) := by
    have hU12 : S1 ∪ S2 ⊆ C.primeFactors := Finset.union_subset hS1_sub hS2_sub
    have hU123 : S1 ∪ S2 ∪ S3 ⊆ C.primeFactors := Finset.union_subset hU12 hS3_sub
    conv_lhs => rw [hC_prod]
    calc ∏ p ∈ C.primeFactors, p ^ (C.factorization p)
        ≤ ∏ p ∈ S1 ∪ S2 ∪ S3, p ^ (C.factorization p) :=
          Finset.prod_le_prod_of_subset_of_one_le' hC_sub (fun p hp _ => hpf_pos p (hU123 hp))
      _ ≤ (∏ p ∈ S1 ∪ S2, p ^ (C.factorization p)) * (∏ p ∈ S3, p ^ (C.factorization p)) := by
          have hmul := Finset.prod_union_inter (s₁ := S1 ∪ S2) (s₂ := S3) (f := fun p => p ^ (C.factorization p))
          have h1 : 1 ≤ ∏ p ∈ (S1 ∪ S2) ∩ S3, p ^ (C.factorization p) :=
            Finset.one_le_prod' (fun p hp => hpf_pos p (hS3_sub (Finset.mem_inter.mp hp).2))
          calc ∏ p ∈ S1 ∪ S2 ∪ S3, p ^ (C.factorization p)
              ≤ (∏ p ∈ S1 ∪ S2 ∪ S3, p ^ (C.factorization p)) * ∏ p ∈ (S1 ∪ S2) ∩ S3, p ^ (C.factorization p) :=
                Nat.le_mul_of_pos_right _ h1
            _ = (∏ p ∈ S1 ∪ S2, p ^ (C.factorization p)) * (∏ p ∈ S3, p ^ (C.factorization p)) := hmul
      _ ≤ (∏ p ∈ S1, p ^ (C.factorization p)) * (∏ p ∈ S2, p ^ (C.factorization p)) *
            (∏ p ∈ S3, p ^ (C.factorization p)) := by
          have hmul := Finset.prod_union_inter (s₁ := S1) (s₂ := S2) (f := fun p => p ^ (C.factorization p))
          have h1 : 1 ≤ ∏ p ∈ S1 ∩ S2, p ^ (C.factorization p) :=
            Finset.one_le_prod' (fun p hp => hpf_pos p (hS2_sub (Finset.mem_inter.mp hp).2))
          have hle12 : ∏ p ∈ S1 ∪ S2, p ^ (C.factorization p) ≤
              (∏ p ∈ S1, p ^ (C.factorization p)) * (∏ p ∈ S2, p ^ (C.factorization p)) := by
            calc ∏ p ∈ S1 ∪ S2, p ^ (C.factorization p)
                ≤ (∏ p ∈ S1 ∪ S2, p ^ (C.factorization p)) * ∏ p ∈ S1 ∩ S2, p ^ (C.factorization p) :=
                  Nat.le_mul_of_pos_right _ h1
              _ = (∏ p ∈ S1, p ^ (C.factorization p)) * (∏ p ∈ S2, p ^ (C.factorization p)) := hmul
          exact Nat.mul_le_mul_right _ hle12
  have hS1_bound : ∏ p ∈ S1, p ^ (C.factorization p) ≤ (2 * n) ^ (Nat.sqrt (2 * n)) := by
    have hcard : S1.card ≤ Nat.sqrt (2 * n) := by
      have hsub : S1 ⊆ Finset.Icc 1 (Nat.sqrt (2 * n)) := by
        intro p hp
        have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        have hsq := (Finset.mem_filter.mp hp).2
        refine Finset.mem_Icc.mpr ⟨hprime.pos, Nat.le_sqrt.mpr ?_⟩
        nlinarith
      calc S1.card ≤ (Finset.Icc 1 (Nat.sqrt (2 * n))).card := Finset.card_le_card hsub
        _ = Nat.sqrt (2 * n) := by simp
    calc ∏ p ∈ S1, p ^ (C.factorization p)
        ≤ ∏ _p ∈ S1, (2 * n) := Finset.prod_le_prod' (fun p hp => hpf_le p (Finset.mem_filter.mp hp).1)
      _ = (2 * n) ^ S1.card := by rw [Finset.prod_const]
      _ ≤ (2 * n) ^ (Nat.sqrt (2 * n)) := Nat.pow_le_pow_right (by omega) hcard
  have hS2_bound : ∏ p ∈ S2, p ^ (C.factorization p) ≤ 4 ^ (2 * n / 3) := by
    have hsub : S2 ⊆ (Finset.range (2 * n / 3 + 1)).filter Nat.Prime := by
      intro p hp
      have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have h3p := (Finset.mem_filter.mp hp).2.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime⟩
    calc ∏ p ∈ S2, p ^ (C.factorization p)
        ≤ ∏ p ∈ S2, p := by
          apply Finset.prod_le_prod'
          intro p hp
          have hsq : 2 * n < p ^ 2 := (Finset.mem_filter.mp hp).2.1
          have hle1 : C.factorization p ≤ 1 := by
            simpa [C, Nat.centralBinom_eq_two_mul_choose] using
              Nat.factorization_choose_le_one (p := p) (n := 2 * n) (k := n) hsq
          have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
          calc p ^ (C.factorization p) ≤ p ^ 1 := Nat.pow_le_pow_right hprime.pos hle1
            _ = p := pow_one p
      _ ≤ ∏ p ∈ (Finset.range (2 * n / 3 + 1)).filter Nat.Prime, p :=
          Finset.prod_le_prod_of_subset_of_one_le' hsub (fun p hp _ => (Finset.mem_filter.mp hp).2.pos)
      _ = primorial (2 * n / 3) := rfl
      _ ≤ 4 ^ (2 * n / 3) := primorial_le_four_pow (2 * n / 3)
  have hS3_bound : ∏ p ∈ S3, p ^ (C.factorization p) ≤ (2 * n) ^ P'.card := by
    have hsub : S3 ⊆ P' := by
      intro p hp
      have hmem := (Finset.mem_filter.mp hp).1
      have hprime := Nat.prime_of_mem_primeFactors hmem
      have hgt := (Finset.mem_filter.mp hp).2
      have hle2n : p ≤ 2 * n := by
        by_contra! hgt2n
        have hzero : C.factorization p = 0 := by
          simpa [C, Nat.centralBinom_eq_two_mul_choose] using
            Nat.factorization_choose_eq_zero_of_lt (p := p) (n := 2 * n) (k := n) hgt2n
        have hpos : 0 < C.factorization p :=
          Nat.Prime.factorization_pos_of_dvd hprime hC_ne (Nat.dvd_of_mem_primeFactors hmem)
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle2n⟩, hprime⟩
    calc ∏ p ∈ S3, p ^ (C.factorization p)
        ≤ ∏ _p ∈ S3, (2 * n) := Finset.prod_le_prod' (fun p hp => hpf_le p (Finset.mem_filter.mp hp).1)
      _ = (2 * n) ^ S3.card := by rw [Finset.prod_const]
      _ ≤ (2 * n) ^ P'.card := Nat.pow_le_pow_right (by omega) (Finset.card_le_card hsub)
  have hcombined : 4 ^ n < n * ((2 * n) ^ (Nat.sqrt (2 * n)) * 4 ^ (2 * n / 3) * (2 * n) ^ P'.card) := by
    have hprod_le : C ≤ (2 * n) ^ (Nat.sqrt (2 * n)) * 4 ^ (2 * n / 3) * (2 * n) ^ P'.card :=
      le_trans hC_le_prod (Nat.mul_le_mul (Nat.mul_le_mul hS1_bound hS2_bound) hS3_bound)
    exact lt_of_lt_of_le h4n (Nat.mul_le_mul_left n hprod_le)
  have h4split : 4 ^ (n / 3) * 4 ^ (2 * n / 3) ≤ 4 ^ n := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hcancel : 4 ^ (n / 3) < n * (2 * n) ^ (Nat.sqrt (2 * n)) * (2 * n) ^ P'.card := by
    have h1 : 4 ^ (n / 3) * 4 ^ (2 * n / 3) <
        (n * (2 * n) ^ (Nat.sqrt (2 * n)) * (2 * n) ^ P'.card) * 4 ^ (2 * n / 3) := by
      calc 4 ^ (n / 3) * 4 ^ (2 * n / 3) ≤ 4 ^ n := h4split
        _ < n * ((2 * n) ^ (Nat.sqrt (2 * n)) * 4 ^ (2 * n / 3) * (2 * n) ^ P'.card) := hcombined
        _ = (n * (2 * n) ^ (Nat.sqrt (2 * n)) * (2 * n) ^ P'.card) * 4 ^ (2 * n / 3) := by ring
    exact Nat.lt_of_mul_lt_mul_right h1
  set m := Nat.log 2 b with hm_def
  have hm_ge : 26 ≤ m := Nat.le_log_of_pow_le (by omega : 1 < 2) hb
  have hb_lt : b < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by omega) b
  have hb_ge : 2 ^ m ≤ b := Nat.pow_log_le_self 2 (by omega)
  have h2n_lt : 2 * n < 2 ^ (m + 1) := by omega
  have hn_lt : n < 2 ^ (m + 1) := by omega
  have hsqrt_le : Nat.sqrt (2 * n) ≤ 2 ^ (m / 2 + 1) := by
    have hle_sq : 2 * n ≤ 2 ^ (m / 2 + 1) * 2 ^ (m / 2 + 1) := by
      have h1 : m + 1 ≤ 2 * (m / 2 + 1) := by omega
      calc 2 * n ≤ 2 ^ (m + 1) := le_of_lt h2n_lt
        _ ≤ 2 ^ (2 * (m / 2 + 1)) := Nat.pow_le_pow_right (by omega) h1
        _ = 2 ^ (m / 2 + 1) * 2 ^ (m / 2 + 1) := by rw [← pow_add]; congr 1; omega
    calc Nat.sqrt (2 * n) ≤ Nat.sqrt (2 ^ (m / 2 + 1) * 2 ^ (m / 2 + 1)) := Nat.sqrt_le_sqrt hle_sq
      _ = 2 ^ (m / 2 + 1) := Nat.sqrt_eq _
  have hpow_cmp : 2 ^ (2 * (n / 3)) < 2 ^ ((m + 1) * (1 + 2 ^ (m / 2 + 1) + P.card)) := by
    have hL : 2 ^ (2 * (n / 3)) = 4 ^ (n / 3) := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
    rw [hL]
    calc 4 ^ (n / 3) < n * (2 * n) ^ (Nat.sqrt (2 * n)) * (2 * n) ^ P'.card := hcancel
      _ ≤ 2 ^ (m + 1) * (2 ^ (m + 1)) ^ (2 ^ (m / 2 + 1)) * (2 ^ (m + 1)) ^ P.card := by
          have ha : n ≤ 2 ^ (m + 1) := le_of_lt hn_lt
          have hb' : (2 * n) ^ (Nat.sqrt (2 * n)) ≤ (2 ^ (m + 1)) ^ (2 ^ (m / 2 + 1)) :=
            le_trans (Nat.pow_le_pow_left (le_of_lt h2n_lt) _) (Nat.pow_le_pow_right (by positivity) hsqrt_le)
          have hc' : (2 * n) ^ P'.card ≤ (2 ^ (m + 1)) ^ P.card :=
            le_trans (Nat.pow_le_pow_left (le_of_lt h2n_lt) _) (Nat.pow_le_pow_right (by positivity) hP'_card)
          exact Nat.mul_le_mul (Nat.mul_le_mul ha hb') hc'
      _ = 2 ^ ((m + 1) * (1 + 2 ^ (m / 2 + 1) + P.card)) := by
          rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
          congr 1; ring
  have hexp : 2 * (n / 3) < (m + 1) * (1 + 2 ^ (m / 2 + 1) + P.card) :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow_cmp
  set X := (m + 1) * (1 + 2 ^ (m / 2 + 1))
  have hlin : X ≤ n / 3 := by
    have hk : 13 ≤ m / 2 := by omega
    have h48 := pow_two_ge_lin_half (m / 2) hk
    have h1 : 48 * (m + 1) ≤ 2 ^ (m / 2 - 2) := by
      have : m + 1 ≤ 2 * (m / 2) + 2 := by omega
      exact le_trans (Nat.mul_le_mul_left 48 this) h48
    have h2 : 1 + 2 ^ (m / 2 + 1) ≤ 2 ^ (m / 2 + 2) := by
      have h1' : 1 ≤ 2 ^ (m / 2 + 1) := Nat.one_le_pow _ _ (by omega)
      have h2' : 2 ^ (m / 2 + 2) = 2 * 2 ^ (m / 2 + 1) := by rw [pow_succ']
      omega
    have h3 : 48 * X ≤ 2 ^ m := by
      calc 48 * X
          = (48 * (m + 1)) * (1 + 2 ^ (m / 2 + 1)) := by dsimp [X]; ring
        _ ≤ 2 ^ (m / 2 - 2) * 2 ^ (m / 2 + 2) := Nat.mul_le_mul h1 h2
        _ = 2 ^ ((m / 2 - 2) + (m / 2 + 2)) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    have hXb : 48 * X ≤ b := le_trans h3 hb_ge
    omega
  have hfinal : n / 3 ≤ (m + 1) * P.card := by
    have hdist : (m + 1) * (1 + 2 ^ (m / 2 + 1) + P.card) = X + (m + 1) * P.card := by
      dsimp [X]; ring
    omega
  have h8 : 8 * (m + 1) * P.card = 8 * ((m + 1) * P.card) := by ring
  omega

private lemma orderEmb_diff_ge {M : ℕ} (emb : Fin M ↪o ℕ) (a b : Fin M) (hab : a.val ≤ b.val) :
    b.val - a.val ≤ emb b - emb a := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d generalizing b with
  | zero =>
    have : a = b := Fin.ext (by omega)
    subst this; simp
  | succ d ih =>
    have hb' : a.val + d < M := by omega
    let b' : Fin M := ⟨a.val + d, hb'⟩
    have hstep := ih b' rfl
    have hlt' : emb b' < emb b := emb.strictMono (show b'.val < b.val by dsimp [b']; omega)
    have hle' : emb a ≤ emb b' := emb.monotone (show a.val ≤ b'.val by dsimp [b']; omega)
    have hb'val : b'.val = a.val + d := rfl
    omega

private lemma exists_spaced_primes {b T r S : ℕ}
    (hb : 2 ^ 26 ≤ b) (hT1 : 1 ≤ T) (_hTb : T ≤ b / 2) (_hr : 2 ≤ r) (hS : 1 ≤ S)
    (hcount : 8 * (Nat.log 2 b + 1) * (b / (2 * T) + 1) * (r * S + 1) ≤ b) :
    ∃ p : Fin (r + 1) → ℕ,
      StrictMono p ∧
      (∀ i, (p i).Prime ∧ b / 2 < p i ∧ p i ≤ b) ∧
      (∀ i j : Fin (r + 1), i < j → S ≤ p j - p i) ∧
      (∀ i j : Fin (r + 1), i < j → p j - p i ≤ T) := by
  set P := (Finset.Icc (b / 2 + 1) b).filter Nat.Prime
  have hP := dyadic_primes_lower hb
  set q := b / (2 * T) + 1
  let B : ℕ → Finset ℕ := fun j => P.filter (fun p => b / 2 + 1 + j * T ≤ p ∧ p ≤ b / 2 + (j + 1) * T)
  have hcover : P ⊆ (Finset.range q).biUnion B := by
    intro p hp
    have hp_mem := (Finset.mem_filter.mp hp).1
    have hp_lo : b / 2 + 1 ≤ p := (Finset.mem_Icc.mp hp_mem).1
    have hp_hi : p ≤ b := (Finset.mem_Icc.mp hp_mem).2
    set j := (p - (b / 2 + 1)) / T with hj_def
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr ?_, ?_⟩
    · have hdiff : p - (b / 2 + 1) ≤ b / 2 := by omega
      have h1 : j ≤ (b / 2) / T := Nat.div_le_div_right hdiff
      rw [Nat.div_div_eq_div_mul] at h1
      omega
    · refine Finset.mem_filter.mpr ⟨hp, ?_, ?_⟩
      · have h1 : j * T ≤ p - (b / 2 + 1) := Nat.div_mul_le_self _ _
        omega
      · have h2 : p - (b / 2 + 1) < j * T + T := by
          have := Nat.lt_div_mul_add (a := p - (b / 2 + 1)) (b := T) (by omega)
          simpa [hj_def] using this
        have hmul : (j + 1) * T = j * T + T := by ring
        omega
  have hsum_card : P.card ≤ ∑ j ∈ Finset.range q, (B j).card :=
    le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
  have hP_ge : q * (r * S + 1) ≤ P.card := by
    have hpos : 0 < 8 * (Nat.log 2 b + 1) := by positivity
    have h1 : 8 * (Nat.log 2 b + 1) * (q * (r * S + 1)) ≤ 8 * (Nat.log 2 b + 1) * P.card := by
      have : 8 * (Nat.log 2 b + 1) * (q * (r * S + 1)) =
          8 * (Nat.log 2 b + 1) * q * (r * S + 1) := by ring
      rw [this]
      exact le_trans hcount hP
    exact Nat.le_of_mul_le_mul_left h1 hpos
  have hex : ∃ j ∈ Finset.range q, r * S + 1 ≤ (B j).card := by
    by_contra! hall
    have hq_ne : q ≠ 0 := Nat.succ_ne_zero _
    have hlt : ∑ j ∈ Finset.range q, (B j).card < ∑ _j ∈ Finset.range q, (r * S + 1) :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hq_ne) (fun j hj => hall j hj)
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hlt
    omega
  obtain ⟨j, _, hjcard⟩ := hex
  let emb : Fin (B j).card ↪o ℕ := (B j).orderEmbOfFin rfl
  let p : Fin (r + 1) → ℕ := fun i => emb ⟨i.val * S, by
    have hi : i.val ≤ r := by omega
    have : i.val * S ≤ r * S := Nat.mul_le_mul_right S hi
    omega⟩
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · intro i1 i2 hlt
    apply emb.strictMono
    show i1.val * S < i2.val * S
    exact Nat.mul_lt_mul_of_pos_right hlt (by omega)
  · intro i
    have hmem : p i ∈ B j := Finset.orderEmbOfFin_mem (B j) rfl _
    have hPmem : p i ∈ P := (Finset.mem_filter.mp hmem).1
    have hprime : (p i).Prime := (Finset.mem_filter.mp hPmem).2
    have hIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hPmem).1
    exact ⟨hprime, by omega, hIcc.2⟩
  · intro i1 i2 hlt
    have hle : i1.val * S ≤ i2.val * S := Nat.mul_le_mul_right S (le_of_lt hlt)
    have hdiff := orderEmb_diff_ge emb ⟨i1.val * S, by
      have : i1.val * S ≤ r * S := Nat.mul_le_mul_right S (by omega)
      omega⟩ ⟨i2.val * S, by
      have : i2.val * S ≤ r * S := Nat.mul_le_mul_right S (by omega)
      omega⟩ hle
    have hS_le : S ≤ i2.val * S - i1.val * S := by
      have h1 : (i1.val + 1) * S ≤ i2.val * S := Nat.mul_le_mul_right S hlt
      have h2 : (i1.val + 1) * S = i1.val * S + S := by ring
      omega
    exact le_trans hS_le hdiff
  · intro i1 i2 _
    have hm1 : p i1 ∈ B j := Finset.orderEmbOfFin_mem (B j) rfl _
    have hm2 : p i2 ∈ B j := Finset.orderEmbOfFin_mem (B j) rfl _
    have h1 := (Finset.mem_filter.mp hm1).2
    have h2 := (Finset.mem_filter.mp hm2).2
    have : (j + 1) * T = j * T + T := by ring
    omega

private lemma exists_band_r_aux {K' b c : ℕ} (hK' : 2 ≤ K')
    (hlo : b ^ 3 ≤ c ^ 2) (hhi : c ^ K' ≤ b ^ (K' ^ 2 + 2 * K' - 1)) :
    ∃ r : ℕ, 2 ≤ r ∧ r ≤ K' ∧
      c ^ r ≤ b ^ (r ^ 2 + 2 * r - 1) ∧
      ((r = 2 ∧ b ^ 3 ≤ c ^ 2) ∨ (3 ≤ r ∧ b ^ (r ^ 2 - 2) ≤ c ^ (r - 1))) := by
  induction K', hK' using Nat.le_induction with
  | base =>
    exact ⟨2, le_rfl, le_rfl, hhi, Or.inl ⟨rfl, hlo⟩⟩
  | succ k hk ih =>
    by_cases hle : c ^ k ≤ b ^ (k ^ 2 + 2 * k - 1)
    · obtain ⟨r, hr2, hrk, h1, h2⟩ := ih hle
      exact ⟨r, hr2, by omega, h1, h2⟩
    · push Not at hle
      refine ⟨k + 1, by omega, le_rfl, hhi, Or.inr ⟨by omega, ?_⟩⟩
      have hexp : (k + 1) ^ 2 - 2 = k ^ 2 + 2 * k - 1 := by
        have h1 : 2 ≤ (k + 1) ^ 2 := by nlinarith
        have h2 : 1 ≤ k ^ 2 + 2 * k := by nlinarith
        zify [h1, h2]; ring
      rw [hexp, Nat.add_sub_cancel]
      exact le_of_lt hle

private lemma exists_band_r {K' b c : ℕ} (hK' : 2 ≤ K') (hb : 1 ≤ b)
    (hlo : b ^ 3 ≤ c ^ 2) (hhi : c ≤ b ^ (K' + 1)) :
    ∃ r : ℕ, 2 ≤ r ∧ r ≤ K' ∧
      c ^ r ≤ b ^ (r ^ 2 + 2 * r - 1) ∧
      ((r = 2 ∧ b ^ 3 ≤ c ^ 2) ∨ (3 ≤ r ∧ b ^ (r ^ 2 - 2) ≤ c ^ (r - 1))) := by
  apply exists_band_r_aux hK' hlo
  calc c ^ K' ≤ (b ^ (K' + 1)) ^ K' := Nat.pow_le_pow_left hhi K'
    _ = b ^ ((K' + 1) * K') := by rw [← pow_mul]
    _ ≤ b ^ (K' ^ 2 + 2 * K' - 1) := by
        apply Nat.pow_le_pow_right hb
        have h1 : (K' + 1) * K' = K' ^ 2 + K' := by ring
        have h2 : 1 ≤ K' ^ 2 + 2 * K' := by nlinarith
        omega

private lemma exists_pow_two_gt_lin (A C : ℕ) (hC : 1 ≤ C) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → A * (m + 1) < 2 ^ (m / C) := by
  let k := A + C + 2
  refine ⟨C * (2 * k + 6), fun m hm => ?_⟩
  set y := m / C with hy_def
  have hy : 2 * k + 6 ≤ y := by
    have h1 := Nat.div_le_div_right (c := C) hm
    rw [Nat.mul_div_cancel_left _ (by omega)] at h1
    exact h1
  have hm_lt : m + 1 ≤ C * (y + 1) := by
    have hdiv := Nat.lt_div_mul_add (a := m) (b := C) (by omega)
    rw [← hy_def] at hdiv
    have hmul : C * (y + 1) = y * C + C := by ring
    omega
  have hpow1 : y / 2 + 1 ≤ 2 ^ (y / 2) := Nat.lt_two_pow_self
  have hpow2 : 2 * A * C + 2 ≤ 2 ^ (y - y / 2) := by
    have hsub : k + 3 ≤ y - y / 2 := by omega
    have hk2 : 2 * A * C + 2 ≤ 2 ^ (k + 3) := by
      have ha : A + 1 ≤ 2 ^ A := by
        have := Nat.lt_two_pow_self (n := A); omega
      have hc : C + 1 ≤ 2 ^ C := by
        have := Nat.lt_two_pow_self (n := C); omega
      have hprod : (A + 1) * (C + 1) ≤ 2 ^ (A + C) := by
        rw [pow_add]; exact Nat.mul_le_mul ha hc
      have h8 : 2 ^ (k + 3) = 2 ^ 5 * 2 ^ (A + C) := by
        rw [← pow_add]; congr 1; dsimp [k]; omega
      rw [h8]
      nlinarith
    exact le_trans hk2 (Nat.pow_le_pow_right (by omega) hsub)
  have h2y : 2 ^ y = 2 ^ (y / 2) * 2 ^ (y - y / 2) := by
    rw [← pow_add]; congr 1; omega
  have hAC : A * (m + 1) ≤ A * C * (y + 1) := by
    calc A * (m + 1) ≤ A * (C * (y + 1)) := Nat.mul_le_mul_left A hm_lt
      _ = A * C * (y + 1) := by ring
  have hprod : (y / 2 + 1) * (2 * A * C + 2) ≤ 2 ^ y := by
    rw [h2y]
    exact Nat.mul_le_mul hpow1 hpow2
  have hy2 : y + 1 ≤ 2 * (y / 2 + 1) := by omega
  have hcmp : A * C * (y + 1) < (y / 2 + 1) * (2 * A * C + 2) := by
    calc A * C * (y + 1) ≤ A * C * (2 * (y / 2 + 1)) := Nat.mul_le_mul_left _ hy2
      _ = (y / 2 + 1) * (2 * A * C) := by ring
      _ < (y / 2 + 1) * (2 * A * C + 2) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  omega

private lemma exists_pow_two_gt_poly (A d C : ℕ) (hC : 1 ≤ C) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → (A * (m + 1)) ^ d < 2 ^ (m / C) := by
  induction d generalizing C with
  | zero =>
    refine ⟨C, fun m hm => ?_⟩
    have h1 : 1 ≤ m / C := (Nat.le_div_iff_mul_le hC).mpr (by omega)
    have h2 : 2 ^ 1 ≤ 2 ^ (m / C) := Nat.pow_le_pow_right (by omega) h1
    simpa using lt_of_lt_of_le (by omega : 1 < 2 ^ 1) h2
  | succ d ih =>
    obtain ⟨M1, hM1⟩ := ih (2 * C) (by omega)
    obtain ⟨M2, hM2⟩ := exists_pow_two_gt_lin A (2 * C) (by omega)
    refine ⟨max M1 M2, fun m hm => ?_⟩
    have h1 := hM1 m (le_trans (le_max_left _ _) hm)
    have h2 := hM2 m (le_trans (le_max_right _ _) hm)
    calc (A * (m + 1)) ^ (d + 1)
        = (A * (m + 1)) ^ d * (A * (m + 1)) := pow_succ _ _
      _ < 2 ^ (m / (2 * C)) * 2 ^ (m / (2 * C)) :=
          Nat.mul_lt_mul_of_lt_of_lt h1 h2
      _ = 2 ^ (m / (2 * C) + m / (2 * C)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (m / C) := by
          apply Nat.pow_le_pow_right (by omega)
          have hdiv : 2 * (m / (2 * C)) ≤ m / C := by
            have hle : (m / (2 * C)) * (2 * C) ≤ m := Nat.div_mul_le_self _ _
            exact (Nat.le_div_iff_mul_le hC).mpr (by linarith)
          omega

private lemma cube_le_sq_of_partner {b c d p y t : ℕ}
    (hb : 2 ^ 20 ≤ b) (hplo : b / 2 < p) (hpb : p ≤ b)
    (hdc : d - c < b / 2) (hy : y ≤ d) (ht : 0 < t) (hyq : y + p = t * p ^ 2) :
    b ^ 3 ≤ c ^ 2 := by
  have h1 : p ^ 2 ≤ y + p := by
    have : 1 * p ^ 2 ≤ t * p ^ 2 := Nat.mul_le_mul_right _ ht
    omega
  have h2 : (b / 2) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h3 : (b / 2) ^ 2 ≤ c + 2 * b := by omega
  have h4 : b ^ 2 ≤ 4 * (b / 2) ^ 2 + 4 * b + 1 := by
    have : b ≤ 2 * (b / 2) + 1 := by omega
    nlinarith
  have h5 : b ^ 2 ≤ 8 * c := by
    have h4c : b ^ 2 ≤ 4 * c + 12 * b + 1 := by linarith
    have h12 : 12 * b + 1 ≤ 4 * c := by
      have : b ≤ 2 * (b / 2) + 1 := by omega
      have hsq : 16 * b ≤ (b / 2) ^ 2 := by
        have : 64 ≤ b / 2 := by omega
        nlinarith
      omega
    omega
  have h6 : b ^ 4 ≤ 64 * c ^ 2 := by
    calc b ^ 4 = (b ^ 2) ^ 2 := by ring
      _ ≤ (8 * c) ^ 2 := Nat.pow_le_pow_left h5 2
      _ = 64 * c ^ 2 := by ring
  have h7 : 64 * b ^ 3 ≤ b ^ 4 := by
    have : 64 ≤ b := by omega
    calc 64 * b ^ 3 ≤ b * b ^ 3 := Nat.mul_le_mul_right _ this
      _ = b ^ 4 := by ring
  omega

private lemma arith_e_bounds {K' r m u : ℕ}
    (hr2 : 2 ≤ r) (hrK' : r ≤ K') (hm_100 : 100 * K' ^ 3 ≤ m)
    (hu_hi : r * u < (r ^ 2 + 2 * r - 1) * (m + 1))
    (hu_lo3 : 3 * m < 2 * u + 2) :
    let num := (r + 2) * m - u - (3 * r + 6)
    let e := (2 * num) / (r * (r + 1))
    u + (3 * r + 6) ≤ (r + 2) * m ∧
    e + 2 ≤ m ∧
    m / (2 * K' ^ 2 * (K' + 1)) ≤ e := by
  have hr_cub : r ^ 3 ≤ K' ^ 3 := Nat.pow_le_pow_left hrK' 3
  have hr_sq : r ^ 2 ≤ K' ^ 2 := Nat.pow_le_pow_left hrK' 2
  have h1 : 1 ≤ r ^ 2 + 2 * r := by nlinarith
  have hident : (r ^ 2 + 2 * r - 1) * (m + 1) + m = r * ((r + 2) * m) + (r ^ 2 + 2 * r - 1) := by
    zify [h1]; ring
  have hru : r * u + m ≤ r * ((r + 2) * m) + (r ^ 2 + 2 * r) := by
    have : r ^ 2 + 2 * r - 1 ≤ r ^ 2 + 2 * r := Nat.sub_le _ _
    linarith
  have hrm : 10 * r ^ 2 + 20 * r + 30 ≤ m := by nlinarith
  have hu_le_rm : u + (3 * r + 6) ≤ (r + 2) * m := by
    have hmul : r * (u + (3 * r + 6)) ≤ r * ((r + 2) * m) := by nlinarith
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  dsimp only
  refine ⟨hu_le_rm, ?_, ?_⟩
  · set num := (r + 2) * m - u - (3 * r + 6)
    have hnum_eq : num + u + (3 * r + 6) = (r + 2) * m := by omega
    have h2num : 2 * num ≤ (2 * r + 1) * m + 2 := by nlinarith
    have hrr : r ^ 2 ≥ r + 2 := by nlinarith
    have hm1 : 1 ≤ m := by omega
    have hmul : r * (r + 1) * (m - 1) + r * (r + 1) = r * (r + 1) * m := by
      zify [hm1]; ring
    have hbound : 2 * num < r * (r + 1) * (m - 1) := by nlinarith
    have hlt : (2 * num) / (r * (r + 1)) < m - 1 :=
      (Nat.div_lt_iff_lt_mul (by nlinarith)).mpr (by linarith)
    omega
  · set num := (r + 2) * m - u - (3 * r + 6)
    have hnum_eq : num + u + (3 * r + 6) = (r + 2) * m := by omega
    have hrnum_eq : r * num + r * u + r * (3 * r + 6) = r * ((r + 2) * m) := by
      calc r * num + r * u + r * (3 * r + 6) = r * (num + u + (3 * r + 6)) := by ring
        _ = r * ((r + 2) * m) := by rw [hnum_eq]
    have hrnum : m ≤ r * (2 * num) := by nlinarith
    set C1 := 2 * K' ^ 2 * (K' + 1)
    have hC1_le : C1 * (m / C1) ≤ m := Nat.mul_div_le m C1
    have hrr_le : r * (r * (r + 1)) ≤ C1 := by
      have : r * (r + 1) ≤ K' * (K' + 1) := Nat.mul_le_mul hrK' (by omega)
      have : r * (r * (r + 1)) ≤ K' * (K' * (K' + 1)) := Nat.mul_le_mul hrK' this
      dsimp [C1]; nlinarith
    have hC1_mul : r * (r * (r + 1) * (m / C1)) ≤ m := by
      calc r * (r * (r + 1) * (m / C1)) = (r * (r * (r + 1))) * (m / C1) := by ring
        _ ≤ C1 * (m / C1) := Nat.mul_le_mul_right _ hrr_le
        _ ≤ m := hC1_le
    have hdiv : r * (r + 1) * (m / C1) ≤ 2 * num :=
      Nat.le_of_mul_le_mul_left (le_trans hC1_mul hrnum) (by omega)
    exact (Nat.le_div_iff_mul_le (by nlinarith)).mpr (by linarith)

private lemma arith_exp_NV {K' r m u : ℕ}
    (hr2 : 2 ≤ r) (hrK' : r ≤ K') (hm_100 : 100 * K' ^ 3 ≤ m)
    (hu_le_rm : u + (3 * r + 6) ≤ (r + 2) * m)
    (hu_lo : m + 2 * (r ^ 2 - 3) * m ≤ 2 * (r - 1) * u + 2 * r) :
    let num := (r + 2) * m - u - (3 * r + 6)
    let e := (2 * num) / (r * (r + 1))
    m / (4 * (K' + 1)) + (r + 1) * (m + 1) ≤ u + r * e := by
  dsimp only
  set num := (r + 2) * m - u - (3 * r + 6)
  set e := (2 * num) / (r * (r + 1)) with he_def
  have hnum_eq : num + u + (3 * r + 6) = (r + 2) * m := by omega
  have h2re : 2 * num < r * (r + 1) * (e + 1) := by
    have h1 := Nat.lt_div_mul_add (a := 2 * num) (b := r * (r + 1)) (by nlinarith)
    rw [← he_def] at h1
    have : r * (r + 1) * (e + 1) = e * (r * (r + 1)) + r * (r + 1) := by ring
    omega
  have h2re' : 2 * (r + 2) * m ≤ 2 * u + 2 * (3 * r + 6) + r * (r + 1) * (e + 1) := by nlinarith
  have hr2_ge : 3 ≤ r ^ 2 := by nlinarith
  have hr1_ge : 1 ≤ r := by omega
  have hu_lo_z : (m : ℤ) + 2 * ((r : ℤ) ^ 2 - 3) * (m : ℤ) ≤
      2 * ((r : ℤ) - 1) * (u : ℤ) + 2 * (r : ℤ) := by
    have hcast : ((m + 2 * (r ^ 2 - 3) * m : ℕ) : ℤ) ≤ ((2 * (r - 1) * u + 2 * r : ℕ) : ℤ) :=
      Int.ofNat_le.mpr hu_lo
    zify [hr2_ge, hr1_ge] at hcast
    exact hcast
  have h2re_z : 2 * ((r : ℤ) + 2) * (m : ℤ) ≤
      2 * (u : ℤ) + 2 * (3 * (r : ℤ) + 6) + (r : ℤ) * ((r : ℤ) + 1) * ((e : ℤ) + 1) := by
    exact_mod_cast h2re'
  have hgoal_z : 2 * ((r : ℤ) + 1) * ((r : ℤ) + 1) * ((m : ℤ) + 1) + (m : ℤ) ≤
      2 * ((r : ℤ) + 1) * ((u : ℤ) + (r : ℤ) * (e : ℤ)) + (4 * (r : ℤ) ^ 2 + 20 * (r : ℤ) + 26) := by
    nlinarith
  have hmain : 2 * (r + 1) * ((r + 1) * (m + 1)) + m ≤
      2 * (r + 1) * (u + r * e) + (4 * r ^ 2 + 20 * r + 26) := by
    have : 2 * (r + 1) * ((r + 1) * (m + 1)) = 2 * (r + 1) * (r + 1) * (m + 1) := by ring
    rw [this]
    exact_mod_cast hgoal_z
  set C2 := 4 * (K' + 1)
  have hC2_le : 2 * (r + 1) * (m / C2) ≤ m / 2 := by
    have h1 : C2 * (m / C2) ≤ m := Nat.mul_div_le m C2
    have h2 : 4 * (r + 1) ≤ C2 := by dsimp [C2]; omega
    have h3 : 4 * (r + 1) * (m / C2) ≤ m := le_trans (Nat.mul_le_mul_right _ h2) h1
    have h4 : 2 * (2 * (r + 1) * (m / C2)) = 4 * (r + 1) * (m / C2) := by ring
    omega
  have hr_cub : r ^ 3 ≤ K' ^ 3 := Nat.pow_le_pow_left hrK' 3
  have hr_sq : r ^ 2 ≤ K' ^ 2 := Nat.pow_le_pow_left hrK' 2
  have hslack : 4 * r ^ 2 + 20 * r + 26 ≤ m - m / 2 := by
    have hhalf : m ≤ 2 * (m - m / 2) := by omega
    nlinarith
  have hmul_le : 2 * (r + 1) * (m / C2 + (r + 1) * (m + 1)) ≤ 2 * (r + 1) * (u + r * e) := by
    have : 2 * (r + 1) * (m / C2 + (r + 1) * (m + 1)) =
        2 * (r + 1) * (m / C2) + 2 * (r + 1) * ((r + 1) * (m + 1)) := by ring
    omega
  exact Nat.le_of_mul_le_mul_left hmul_le (by omega)

/-- Main theorem of Part 1: the residual stratum `2a ≤ b`, `d - c < b / 2`, `d ≤ (b + 1)^K`
with prime-square partners in `[c, d]` has uniformly bounded `b`. -/
theorem det_stratum_bounded (K : ℕ) :
    ∃ B : ℕ, ∀ a b c d : ℕ,
      1 ≤ a → 2 * a ≤ b → b < c → c ≤ d → d - c < b / 2 →
      d ≤ (b + 1) ^ K →
      (∀ p : ℕ, p.Prime → b / 2 < p → p ≤ b →
        ∃ y ∈ Finset.Icc c d, ∃ t : ℕ, 0 < t ∧ y + p = t * p ^ 2) →
      b ≤ B := by
  set K' := max K 2 with hK'_def
  have hK'2 : 2 ≤ K' := le_max_right K 2
  let C1 := 2 * K' ^ 2 * (K' + 1)
  have hC1 : 1 ≤ C1 := by dsimp [C1]; nlinarith
  obtain ⟨M1, hM1⟩ := exists_pow_two_gt_lin (32 * K') C1 hC1
  let C2 := 4 * (K' + 1)
  have hC2 : 1 ≤ C2 := by dsimp [C2]; omega
  obtain ⟨M2, hM2⟩ := exists_pow_two_gt_poly (128 * K') K' C2 hC2
  let M_big := 26 + K' + 100 * K' ^ 3 + M1 + M2
  refine ⟨2 ^ M_big, ?_⟩
  intro a b c d ha h2a hbc hcd hdc hdK hprime
  by_contra hgt
  push Not at hgt
  have hb26 : 2 ^ 26 ≤ b := by
    have : 2 ^ 26 ≤ 2 ^ M_big := Nat.pow_le_pow_right (by omega) (by dsimp [M_big]; omega)
    omega
  set m := Nat.log 2 b with hm_def
  have hm_ge : M_big ≤ m := Nat.le_log_of_pow_le (by omega : 1 < 2) (le_of_lt hgt)
  have hb_ge : 2 ^ m ≤ b := Nat.pow_log_le_self 2 (by omega)
  have hb_lt : b < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by omega) b
  -- Step 1: Lower bound b^3 ≤ c^2 from a single Bertrand prime in (b/2, b]
  have hc_lo : b ^ 3 ≤ c ^ 2 := by
    obtain ⟨p, hp, hplo, hphi⟩ := Nat.exists_prime_lt_and_le_two_mul (b / 2) (by omega)
    have hpb : p ≤ b := by omega
    obtain ⟨y, hy, t, ht, hyq⟩ := hprime p hp hplo hpb
    exact cube_le_sq_of_partner (by omega) hplo hpb hdc (Finset.mem_Icc.mp hy).2 ht hyq
  -- Step 2: Upper bound c ≤ b^(K'+1)
  have hc_hi : c ≤ b ^ (K' + 1) := by
    have hdK' : d ≤ (b + 1) ^ K' :=
      le_trans hdK (Nat.pow_le_pow_right (by omega) (le_max_left K 2))
    have h2K' : 2 ^ K' ≤ b := by
      have : K' ≤ M_big := by dsimp [M_big]; omega
      exact le_trans (Nat.pow_le_pow_right (by omega) this) (le_of_lt hgt)
    calc c ≤ d := hcd
      _ ≤ (b + 1) ^ K' := hdK'
      _ ≤ (2 * b) ^ K' := Nat.pow_le_pow_left (by omega) K'
      _ = 2 ^ K' * b ^ K' := mul_pow 2 b K'
      _ ≤ b * b ^ K' := Nat.mul_le_mul_right _ h2K'
      _ = b ^ (K' + 1) := (pow_succ' b K').symm
  -- Step 3: Pick r ∈ [2, K'] covering c
  obtain ⟨r, hr2, hrK', hr_hi, hr_lo⟩ := exists_band_r hK'2 (by omega) hc_lo hc_hi
  set u := Nat.log 2 c with hu_def
  have hc_ge : 2 ^ u ≤ c := Nat.pow_log_le_self 2 (by omega)
  have hc_lt : c < 2 ^ (u + 1) := Nat.lt_pow_succ_log_self (by omega) c
  have hu_hi : r * u < (r ^ 2 + 2 * r - 1) * (m + 1) := by
    have hpow : 2 ^ (r * u) < 2 ^ ((r ^ 2 + 2 * r - 1) * (m + 1)) := by
      have hpos_exp : r ^ 2 + 2 * r - 1 ≠ 0 := by
        have : 4 ≤ r ^ 2 := by nlinarith
        omega
      calc 2 ^ (r * u) = (2 ^ u) ^ r := by rw [mul_comm, pow_mul]
        _ ≤ c ^ r := Nat.pow_le_pow_left hc_ge r
        _ ≤ b ^ (r ^ 2 + 2 * r - 1) := hr_hi
        _ < (2 ^ (m + 1)) ^ (r ^ 2 + 2 * r - 1) := Nat.pow_lt_pow_left hb_lt hpos_exp
        _ = 2 ^ ((r ^ 2 + 2 * r - 1) * (m + 1)) := by rw [← pow_mul, mul_comm]
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow
  have hu_lo3 : 3 * m < 2 * u + 2 := by
    have hpow : 2 ^ (3 * m) < 2 ^ (2 * u + 2) := by
      calc 2 ^ (3 * m) = (2 ^ m) ^ 3 := by rw [mul_comm, pow_mul]
        _ ≤ b ^ 3 := Nat.pow_le_pow_left hb_ge 3
        _ ≤ c ^ 2 := hc_lo
        _ < (2 ^ (u + 1)) ^ 2 := Nat.pow_lt_pow_left hc_lt (by omega)
        _ = 2 ^ (2 * u + 2) := by rw [← pow_mul]; congr 1; ring
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow
  have hu_lo : m + 2 * (r ^ 2 - 3) * m ≤ 2 * (r - 1) * u + 2 * r := by
    rcases hr_lo with ⟨rfl, _⟩ | ⟨hr3, hbr⟩
    · norm_num; omega
    · have hpow : 2 ^ ((r ^ 2 - 2) * m) < 2 ^ ((r - 1) * (u + 1)) := by
        calc 2 ^ ((r ^ 2 - 2) * m) = (2 ^ m) ^ (r ^ 2 - 2) := by rw [mul_comm, pow_mul]
          _ ≤ b ^ (r ^ 2 - 2) := Nat.pow_le_pow_left hb_ge _
          _ ≤ c ^ (r - 1) := hbr
          _ < (2 ^ (u + 1)) ^ (r - 1) := Nat.pow_lt_pow_left hc_lt (by omega)
          _ = 2 ^ ((r - 1) * (u + 1)) := by rw [← pow_mul, mul_comm]
      have hexp : (r ^ 2 - 2) * m < (r - 1) * (u + 1) :=
        (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow
      have hr2_ge : 3 ≤ r ^ 2 := by nlinarith
      have hsub : (r ^ 2 - 2) * m = (r ^ 2 - 3) * m + m := by
        have : r ^ 2 - 2 = (r ^ 2 - 3) + 1 := by omega
        rw [this, add_mul, one_mul]
      have hmul1 : (r - 1) * (u + 1) = (r - 1) * u + (r - 1) := by ring
      have hmul2 : 2 * (r ^ 2 - 3) * m = 2 * ((r ^ 2 - 3) * m) := by ring
      have hmul3 : 2 * (r - 1) * u = 2 * ((r - 1) * u) := by ring
      omega
  -- Step 4: Choose e, T = 2^e, S
  have hm_100 : 100 * K' ^ 3 ≤ m := by
    have : 100 * K' ^ 3 ≤ M_big := by dsimp [M_big]; omega
    omega
  obtain ⟨hu_le_rm, he_le_m2, he_ge_C1⟩ := arith_e_bounds hr2 hrK' hm_100 hu_hi hu_lo3
  set num := (r + 2) * m - u - (3 * r + 6) with hnum_def
  set e := (2 * num) / (r * (r + 1)) with he_def
  set T := 2 ^ e with hT_def
  set S := T / (32 * r * (m + 1)) with hS_def
  have hT_big : 32 * r * (m + 1) < T := by
    have hm1 : M1 ≤ m := by dsimp [M_big] at hm_ge; omega
    calc 32 * r * (m + 1) ≤ 32 * K' * (m + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 hrK')
      _ < 2 ^ (m / C1) := hM1 m hm1
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) he_ge_C1
  have hS_pos : 1 ≤ S := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
  have hT_le_half : T ≤ b / 2 := by
    have h1 : 2 * T ≤ 2 ^ m := by
      have : 2 * T = 2 ^ (e + 1) := by rw [pow_succ']
      rw [this]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hcount : 8 * (Nat.log 2 b + 1) * (b / (2 * T) + 1) * (r * S + 1) ≤ b := by
    rw [← hm_def]
    have hq_le : b / (2 * T) + 1 ≤ 2 ^ (m - e) := by
      have hlt : b < 2 ^ (m - e) * (2 * T) := by
        have : 2 ^ (m - e) * (2 * T) = 2 ^ (m + 1) := by
          dsimp [T]
          calc 2 ^ (m - e) * (2 * 2 ^ e) = 2 ^ (m - e) * 2 ^ (e + 1) := by rw [pow_succ']
            _ = 2 ^ ((m - e) + (e + 1)) := (pow_add 2 _ _).symm
            _ = 2 ^ (m + 1) := by congr 1; omega
        omega
      have hdiv : b / (2 * T) < 2 ^ (m - e) := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hlt
      omega
    have hS_mul : 8 * (m + 1) * (r * S + 1) ≤ T := by
      have h1 : (32 * r * (m + 1)) * S ≤ T := Nat.mul_div_le T (32 * r * (m + 1))
      have h2 : 8 * (m + 1) * (r * S) * 4 = (32 * r * (m + 1)) * S := by ring
      have h3 : 2 * (8 * (m + 1)) ≤ 32 * r * (m + 1) := by
        have : 16 ≤ 32 * r := by omega
        calc 2 * (8 * (m + 1)) = 16 * (m + 1) := by ring
          _ ≤ (32 * r) * (m + 1) := Nat.mul_le_mul_right _ this
          _ = 32 * r * (m + 1) := by ring
      have h4 : 8 * (m + 1) * (r * S + 1) = 8 * (m + 1) * (r * S) + 8 * (m + 1) := by ring
      omega
    calc 8 * (m + 1) * (b / (2 * T) + 1) * (r * S + 1)
        = (b / (2 * T) + 1) * (8 * (m + 1) * (r * S + 1)) := by ring
      _ ≤ 2 ^ (m - e) * T := Nat.mul_le_mul hq_le hS_mul
      _ = 2 ^ m := by
          dsimp [T]
          rw [← pow_add]
          congr 1; omega
      _ ≤ b := hb_ge
  obtain ⟨p, hp_mono, hp_mem, hp_gap, hp_width⟩ :=
    exists_spaced_primes hb26 (Nat.one_le_pow _ _ (by omega)) hT_le_half hr2 hS_pos hcount
  have hpartner : ∀ i : Fin (r + 1), ∃ y ∈ Finset.Icc c d, ∃ t : ℕ, 0 < t ∧ y + p i = t * p i ^ 2 :=
    fun i => hprime (p i) (hp_mem i).1 (hp_mem i).2.1 (hp_mem i).2.2
  choose y hy_mem t ht_pos hy_eq using hpartner
  let eps : Fin (r + 1) → ℕ := fun i => y i - c
  have heps_lt : ∀ i, eps i < b := by
    intro i
    have h1 := Finset.mem_Icc.mp (hy_mem i)
    dsimp [eps]; omega
  have heq_p : ∀ i, t i * p i ^ 2 = c + p i + eps i := by
    intro i
    have h1 := (Finset.mem_Icc.mp (hy_mem i)).1
    have h2 := hy_eq i
    dsimp [eps]; omega
  have hNV : 2 ^ r * b ^ (r + 1) < c * S ^ r := by
    have hT_le_64S : T ≤ 64 * r * (m + 1) * S := by
      have h1 : T < (32 * r * (m + 1)) * (S + 1) := by
        have hdiv := Nat.lt_div_mul_add (a := T) (b := 32 * r * (m + 1)) (by positivity)
        rw [← hS_def] at hdiv
        have hmul : (32 * r * (m + 1)) * (S + 1) = S * (32 * r * (m + 1)) + 32 * r * (m + 1) := by ring
        omega
      have h2 : (32 * r * (m + 1)) * (S + 1) ≤ 64 * r * (m + 1) * S := by
        have : S + 1 ≤ 2 * S := by omega
        calc (32 * r * (m + 1)) * (S + 1) ≤ (32 * r * (m + 1)) * (2 * S) := Nat.mul_le_mul_left _ this
          _ = 64 * r * (m + 1) * S := by ring
      omega
    have hexp_NV : m / C2 + (r + 1) * (m + 1) ≤ u + r * e :=
      arith_exp_NV hr2 hrK' hm_100 hu_le_rm hu_lo
    have hpoly : (128 * r * (m + 1)) ^ r < 2 ^ (m / C2) := by
      have hm2 : M2 ≤ m := by dsimp [M_big] at hm_ge; omega
      have hbase : 128 * r * (m + 1) ≤ 128 * K' * (m + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 128 hrK')
      calc (128 * r * (m + 1)) ^ r
          ≤ (128 * K' * (m + 1)) ^ r := Nat.pow_le_pow_left hbase r
        _ ≤ (128 * K' * (m + 1)) ^ K' := Nat.pow_le_pow_right (by positivity) hrK'
        _ < 2 ^ (m / C2) := hM2 m hm2
    have h1 : (64 * r * (m + 1)) ^ r * (2 ^ r * b ^ (r + 1)) < (64 * r * (m + 1)) ^ r * (c * S ^ r) := by
      calc (64 * r * (m + 1)) ^ r * (2 ^ r * b ^ (r + 1))
          = (128 * r * (m + 1)) ^ r * b ^ (r + 1) := by
              rw [← mul_assoc, ← mul_pow]
              congr 2; ring
        _ < 2 ^ (m / C2) * (2 ^ (m + 1)) ^ (r + 1) :=
              Nat.mul_lt_mul_of_lt_of_lt hpoly (Nat.pow_lt_pow_left hb_lt (by omega))
        _ = 2 ^ (m / C2 + (r + 1) * (m + 1)) := by rw [← pow_mul, mul_comm (m + 1), ← pow_add]
        _ ≤ 2 ^ (u + r * e) := Nat.pow_le_pow_right (by omega) hexp_NV
        _ = 2 ^ u * (2 ^ e) ^ r := by rw [pow_add, mul_comm r e, pow_mul]
        _ ≤ c * T ^ r := Nat.mul_le_mul hc_ge (le_rfl)
        _ ≤ c * (64 * r * (m + 1) * S) ^ r := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hT_le_64S r)
        _ = (64 * r * (m + 1)) ^ r * (c * S ^ r) := by rw [mul_pow]; ring
    exact Nat.lt_of_mul_lt_mul_left h1
  have hdet := determinant_bound hr2 (le_of_lt hbc) hS_pos p t eps hp_mono
    (fun i => by have := (hp_mem i).2.1; omega)
    (fun i => (hp_mem i).2.2)
    hp_gap hp_width heps_lt heq_p hNV
  have hR_contra : 2 ^ (2 * r + 3) * (r + 2) * c * T ^ ((r + 1) * r / 2) ≤ b ^ (r + 2) := by
    have hr2_pow : r + 2 ≤ 2 ^ (r + 2) := le_of_lt Nat.lt_two_pow_self
    have he_mul : e * ((r + 1) * r / 2) ≤ num := by
      have heven : 2 * ((r + 1) * r / 2) = r * (r + 1) := by
        have h1 := Nat.even_mul_succ_self r
        rcases h1 with ⟨k, hk⟩
        have h2 : (r + 1) * r = 2 * k := by linarith
        rw [h2, Nat.mul_div_right _ (by omega)]
        linarith
      have hdiv : e * (r * (r + 1)) ≤ 2 * num := Nat.div_mul_le_self (2 * num) (r * (r + 1))
      have hmul : 2 * (e * ((r + 1) * r / 2)) = e * (r * (r + 1)) := by
        calc 2 * (e * ((r + 1) * r / 2)) = e * (2 * ((r + 1) * r / 2)) := by ring
          _ = e * (r * (r + 1)) := by rw [heven]
      omega
    calc 2 ^ (2 * r + 3) * (r + 2) * c * T ^ ((r + 1) * r / 2)
        ≤ 2 ^ (2 * r + 3) * 2 ^ (r + 2) * 2 ^ (u + 1) * (2 ^ e) ^ ((r + 1) * r / 2) := by
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hr2_pow) (le_of_lt hc_lt)) le_rfl
      _ = 2 ^ ((2 * r + 3) + (r + 2) + (u + 1) + e * ((r + 1) * r / 2)) := by
          rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      _ ≤ 2 ^ ((r + 2) * m) := by
          apply Nat.pow_le_pow_right (by omega)
          omega
      _ = (2 ^ m) ^ (r + 2) := by rw [mul_comm, pow_mul]
      _ ≤ b ^ (r + 2) := Nat.pow_le_pow_left hb_ge (r + 2)
  exact not_lt_of_ge hR_contra hdet

end E288Det

private lemma pnat_pair_bound (K : ℕ) :
    let test (u v : ℕ+ × ℕ+) : Prop :=
      (∀ p : ℕ, p.Prime → (u.1 : ℕ) ≤ p → p ≤ (u.2 : ℕ) → (u.2 : ℕ) < 2 * p →
        (v.2 : ℕ) < (v.1 : ℕ) + p → ∃ y ∈ Finset.Icc (v.1 : ℕ) (v.2 : ℕ), ∃ t : ℕ, 0 < t ∧ y + p = t * p ^ 2) ∧
      (∀ l : ℕ, (u.1 : ℕ) ≤ l → (u.2 : ℕ) < 2 * l → (v.2 : ℕ) < (v.1 : ℕ) + l →
        ((Finset.Icc l (u.2 : ℕ)).filter Nat.Prime).card ≤ ((v.2 : ℕ) + (u.2 : ℕ)) / l ^ 2)
    ∃ B : ℕ, ∀ u v : ℕ+ × ℕ+,
      u.1 ≤ u.2 → v.1 ≤ v.2 → (u.2 : ℕ) ≤ (v.2 : ℕ) →
      (∃ n : ℕ+, (∑ x ∈ Set.Icc u.1 u.2, (x⁻¹ : ℚ)) + (∑ x ∈ Set.Icc v.1 v.2, (x⁻¹ : ℚ)) = n) →
      test u v →
      (v.2 : ℕ) ≤ ((u.2 : ℕ) + 1) ^ K →
      (u.2 : ℕ) ≤ B := by
  dsimp only
  obtain ⟨B_det, hB_det⟩ := E288Det.det_stratum_bounded K
  obtain ⟨B_short, hB_short⟩ := E288Aux.Erdos288.short_lower_bounded
  obtain ⟨B_long, hB_long⟩ := E288Aux.Erdos288.upper_long_bounded
  obtain ⟨B_sing, hB_sing⟩ := E288Aux.Erdos288.singleton_top_bounded
  obtain ⟨B_wide, hB_wide⟩ := E288Aux.Erdos288.wide_top_bounded
  refine ⟨max 3 (max B_det (max B_short (max B_long (max B_sing B_wide)))), ?_⟩
  intro u v hu hv huv ⟨n, hsum⟩ htest hpoly
  set a := (u.1 : ℕ)
  set b := (u.2 : ℕ)
  set c := (v.1 : ℕ)
  set d := (v.2 : ℕ)
  have ha : 1 ≤ a := u.1.pos
  have hab : a ≤ b := hu
  have hc : 1 ≤ c := v.1.pos
  have hcd : c ≤ d := hv
  have hN : 1 ≤ (n : ℕ) := n.pos
  have hsumH :
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹) =
        (((n : ℕ) : ℚ)) := by
    rw [← E288Aux.pnat_Icc_sum_eq_H u.1 u.2, ← E288Aux.pnat_Icc_sum_eq_H v.1 v.2]
    simpa using hsum
  rcases le_or_gt c b with hcb | hbc
  · -- Overlapping case `c ≤ b`
    have hint : max a c ≤ min b d := by omega
    have hle3 := E288Aux.Erdos288NL2.overlap_le3 a b c d (n : ℕ) ha hab hc hcd hint hN hsumH
    have : b ≤ 3 := le_trans (le_max_left b d) hle3
    exact le_trans this (le_max_left _ _)
  · -- Separated case `b < c`
    have hS : 1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
        (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹) =
          (((n : ℕ) : ℚ)) := ⟨ha, hab, hbc, hcd, hsumH⟩
    rcases le_or_gt (b - a) (d - c) with hshort | hlong
    · have := hB_short a b c d (n : ℕ) hS hshort
      omega
    · rcases lt_or_ge b (2 * a) with hb2a | h2ab
      · rcases eq_or_lt_of_le hcd with hcd_eq | hcd_lt
        · rw [← hcd_eq] at hsumH
          have := hB_sing a b c (n : ℕ) ⟨ha, hab, hbc, le_rfl, hsumH⟩ hb2a
          omega
        · have := hB_wide a b c d (n : ℕ) hS hcd_lt hlong hb2a
          omega
      · rcases le_or_gt b (2 * (d - c + 1) + 1) with hup_long | hup_short
        · have := hB_long a b c d (n : ℕ) hS hup_long
          omega
        · have hdc : d - c < b / 2 := by omega
          have hprime : ∀ p : ℕ, p.Prime → b / 2 < p → p ≤ b →
              ∃ y ∈ Finset.Icc c d, ∃ t : ℕ, 0 < t ∧ y + p = t * p ^ 2 := by
            intro p hp hplo hphi
            exact htest.1 p hp (by omega) hphi (by omega) (by omega)
          have := hB_det a b c d ha h2ab hbc hcd hdc hpoly hprime
          omega

theorem OMA.solution : OMA.R_Erdos288_erdos_288_variants_k_intervals_R2_H2_R1.H2 := by
  unfold OMA.R_Erdos288_erdos_288_variants_k_intervals_R2_H2_R1.H2
  dsimp only
  intro K
  obtain ⟨B, hB⟩ := pnat_pair_bound K
  set M := (B + 1) ^ K
  let box : Set (ℕ+ × ℕ+) := {p : ℕ+ × ℕ+ | (p.1 : ℕ) ≤ M ∧ (p.2 : ℕ) ≤ M}
  have hbox_fin : box.Finite := by
    have hfin1 : {x : ℕ+ | (x : ℕ) ≤ M}.Finite :=
      (Set.finite_le_nat M).preimage (fun a _ b _ h => PNat.coe_injective h)
    refine (hfin1.prod hfin1).subset ?_
    intro p hp
    exact ⟨hp.1, hp.2⟩
  have hpi_fin : (Set.pi Set.univ (fun _ : Fin 2 => box)).Finite :=
    Set.Finite.pi (fun _ => hbox_fin)
  refine hpi_fin.subset ?_
  intro I hI j _
  obtain ⟨hvalid, htest01, htest10, hpoly⟩ := hI
  obtain ⟨n, hsum⟩ := (hvalid 0).2
  rw [Fin.sum_univ_two] at hsum
  have hmin_le_B : min ((I 0).2 : ℕ) ((I 1).2 : ℕ) ≤ B := by
    rcases le_total ((I 0).2 : ℕ) ((I 1).2 : ℕ) with hle | hle
    · rw [min_eq_left hle]
      rw [max_eq_right hle, min_eq_left hle] at hpoly
      exact hB (I 0) (I 1) (hvalid 0).1 (hvalid 1).1 hle ⟨n, hsum⟩ htest01 hpoly
    · rw [min_eq_right hle]
      rw [max_eq_left hle, min_eq_right hle] at hpoly
      exact hB (I 1) (I 0) (hvalid 1).1 (hvalid 0).1 hle ⟨n, (add_comm _ _).trans hsum⟩ htest10 hpoly
  have hmax_le_M : max ((I 0).2 : ℕ) ((I 1).2 : ℕ) ≤ M :=
    le_trans hpoly (Nat.pow_le_pow_left (by omega) K)
  have hj2 : ((I j).2 : ℕ) ≤ M := by
    fin_cases j
    · exact le_trans (le_max_left _ _) hmax_le_M
    · exact le_trans (le_max_right _ _) hmax_le_M
  have hj1 : ((I j).1 : ℕ) ≤ M := le_trans (hvalid j).1 hj2
  exact ⟨hj1, hj2⟩
