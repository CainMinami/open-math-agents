import OMAStatements.S_oeis_a162175
import Mathlib

-- Adapted and combined from https://github.com/decompwlj/Conjecture9inLEAN
-- Rémi Eismann, Apache-2.0. Added equivalence with the OMA finite minimum.

/-
Copyright (c) 2026. Released under the Apache 2.0 license.

# Decomposition into weight × level + jump

Formalization of Section 1 of

  Rémi Eismann, *Decomposition into weight × level + jump and application to a new
  classification of primes*, arXiv:0711.0865.

For an increasing sequence of natural numbers `a : ℕ → ℕ` we define, exactly as in the paper,

* the **jump**   `d n = a (n+1) - a n`,
* `l n = a n - d n` if `a n - d n > d n`, and `l n = 0` otherwise,
* the **weight** `k n = min {k ≥ 1 | k > d n, k ∣ l n}` if `l n ≠ 0`, and `0` otherwise,
* the **level**  `L n = l n / k n` if `k n ≠ 0`, and `0` otherwise,

and we prove that `a n = k n * L n + d n` whenever `l n ≠ 0` (Lemma 1.1 gives the condition
`2 * a (n+1) < 3 * a n` for this).

We also prove the structural lemma that is the arithmetic heart of Conjecture 9:
if `a n` is *classified by level* (`k n > L n`) and `d n ^ 4 ≤ l n`, then
`l n = s * q` with `q` prime and `s ≤ d n`.
-/

namespace WLJ

variable (a : ℕ → ℕ)

/-- The jump (first difference, gap) `d_n = a_{n+1} - a_n`. -/
def jump (n : ℕ) : ℕ := a (n + 1) - a n

/-- `l_n = a_n - d_n` if `a_n - d_n > d_n`, and `0` otherwise. -/
def lval (n : ℕ) : ℕ := if jump a n < a n - jump a n then a n - jump a n else 0

/-- The weight `k_n = min {k ∈ ℕ* | k > d_n, k ∣ l_n}` if `l_n ≠ 0` (equivalently `d_n < l_n`),
and `0` otherwise. The minimum exists because `k = l_n` is admissible. -/
def weight (n : ℕ) : ℕ :=
  if h : jump a n < lval a n then
    Nat.find (p := fun k => jump a n < k ∧ k ∣ lval a n) ⟨lval a n, h, dvd_rfl⟩
  else 0

/-- The level `L_n = l_n / k_n` if `k_n ≠ 0`, and `0` otherwise. -/
def level (n : ℕ) : ℕ := if weight a n ≠ 0 then lval a n / weight a n else 0

/-- `a_n` is *classified by level* when `k_n > L_n`. -/
def ClassifiedByLevel (n : ℕ) : Prop := level a n < weight a n

/-- `a_n` is *classified by weight* when it is classified (`l_n ≠ 0`) and `k_n ≤ L_n`. -/
def ClassifiedByWeight (n : ℕ) : Prop := lval a n ≠ 0 ∧ weight a n ≤ level a n

instance (n : ℕ) : Decidable (ClassifiedByLevel a n) :=
  inferInstanceAs (Decidable (_ < _))

instance (n : ℕ) : Decidable (ClassifiedByWeight a n) :=
  inferInstanceAs (Decidable (_ ∧ _))

variable {a}

/-! ### Basic properties -/

theorem lval_ne_zero_iff {n : ℕ} : lval a n ≠ 0 ↔ jump a n < lval a n := by
  unfold lval; split_ifs <;> omega

theorem lval_eq_of_ne_zero {n : ℕ} (h : lval a n ≠ 0) : lval a n = a n - jump a n := by
  unfold lval at *; split_ifs at * <;> omega

/-- **Lemma 1.1** (Eismann). For an increasing sequence, the decomposition of `a_n` exists
(i.e. `l_n ≠ 0`) if and only if `a_{n+1} < (3/2) a_n`. -/
theorem lemma_1_1 {n : ℕ} (hmono : a n ≤ a (n + 1)) :
    lval a n ≠ 0 ↔ 2 * a (n + 1) < 3 * a n := by
  unfold lval jump; split_ifs <;> omega

theorem weight_spec {n : ℕ} (h : jump a n < lval a n) :
    jump a n < weight a n ∧ weight a n ∣ lval a n := by
  simp only [weight, h, ↓reduceDIte]
  exact Nat.find_spec (p := fun k => jump a n < k ∧ k ∣ lval a n) ⟨lval a n, h, dvd_rfl⟩

theorem weight_le {n e : ℕ} (h : jump a n < lval a n) (he : jump a n < e) (hdvd : e ∣ lval a n) :
    weight a n ≤ e := by
  simp only [weight, h, ↓reduceDIte]
  exact Nat.find_min' (p := fun k => jump a n < k ∧ k ∣ lval a n) _ ⟨he, hdvd⟩

theorem weight_eq_zero_iff {n : ℕ} : weight a n = 0 ↔ lval a n = 0 := by
  constructor
  · intro hw
    by_contra hl
    have := (weight_spec (lval_ne_zero_iff.mp hl)).1
    omega
  · intro hl
    simp [weight, hl]

theorem level_eq {n : ℕ} (h : lval a n ≠ 0) : level a n = lval a n / weight a n := by
  have : weight a n ≠ 0 := fun hw => h (weight_eq_zero_iff.mp hw)
  simp [level, this]

/-- **The decomposition** `a_n = k_n × L_n + d_n`, with `d_n < k_n`: in the Euclidean division of
`a_n` by its weight, the quotient is the level and the remainder is the jump. -/
theorem decomposition {n : ℕ} (h : lval a n ≠ 0) :
    a n = weight a n * level a n + jump a n ∧ jump a n < weight a n := by
  have hlt := lval_ne_zero_iff.mp h
  obtain ⟨hw, hdvd⟩ := weight_spec hlt
  refine ⟨?_, hw⟩
  rw [level_eq h, Nat.mul_div_cancel' hdvd]
  have := lval_eq_of_ne_zero h
  unfold lval at *
  split_ifs at * <;> omega

theorem lval_ne_zero_of_classifiedByLevel {n : ℕ} (h : ClassifiedByLevel a n) :
    lval a n ≠ 0 := by
  intro hl
  have := weight_eq_zero_iff.mpr hl
  unfold ClassifiedByLevel at h
  omega

/-! ### The decomposition only depends on `a n` and `a (n+1)` -/

section congr

variable {b : ℕ → ℕ} {m : ℕ}

theorem jump_congr {n : ℕ} (h0 : a n = b m) (h1 : a (n + 1) = b (m + 1)) :
    jump a n = jump b m := by
  unfold jump; rw [h0, h1]

theorem lval_congr {n : ℕ} (h0 : a n = b m) (h1 : a (n + 1) = b (m + 1)) :
    lval a n = lval b m := by
  unfold lval; rw [jump_congr h0 h1, h0]

theorem weight_congr {n : ℕ} (h0 : a n = b m) (h1 : a (n + 1) = b (m + 1)) :
    weight a n = weight b m := by
  have hj := jump_congr h0 h1
  have hl := lval_congr h0 h1
  rcases lt_or_ge (jump a n) (lval a n) with h | h
  · have h' : jump b m < lval b m := hj ▸ hl ▸ h
    obtain ⟨s1, s2⟩ := weight_spec h
    obtain ⟨s1', s2'⟩ := weight_spec h'
    exact le_antisymm (weight_le h (hj ▸ s1') (hl ▸ s2')) (weight_le h' (hj ▸ s1) (hl ▸ s2))
  · have ha : lval a n = 0 := by by_contra hc; have := lval_ne_zero_iff.mp hc; omega
    have hb : lval b m = 0 := hl ▸ ha
    rw [weight_eq_zero_iff.mpr ha, weight_eq_zero_iff.mpr hb]

theorem level_congr {n : ℕ} (h0 : a n = b m) (h1 : a (n + 1) = b (m + 1)) :
    level a n = level b m := by
  unfold level; rw [weight_congr h0 h1, lval_congr h0 h1]

theorem classifiedByLevel_congr {n : ℕ} (h0 : a n = b m) (h1 : a (n + 1) = b (m + 1)) :
    ClassifiedByLevel a n ↔ ClassifiedByLevel b m := by
  unfold ClassifiedByLevel; rw [weight_congr h0 h1, level_congr h0 h1]

end congr

/-! ### The structural lemma -/

/-- A number `m > d ≥ 1` all of whose prime factors are `≤ d` has a divisor in `(d, d²]`. -/
theorem exists_dvd_of_smooth {d : ℕ} (hd : 1 ≤ d) :
    ∀ m : ℕ, (∀ p, p.Prime → p ∣ m → p ≤ d) → d < m → ∃ e, e ∣ m ∧ d < e ∧ e ≤ d * d := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hsmooth hdm
    have hm1 : m ≠ 1 := by omega
    have hp := Nat.minFac_prime hm1
    obtain ⟨m', hm'⟩ := Nat.minFac_dvd m
    have hple : m.minFac ≤ d := hsmooth _ hp (Nat.minFac_dvd m)
    have hp2 := hp.two_le
    by_cases hm'd : d < m'
    · have hm'lt : m' < m := by
        rw [hm']
        have : 0 < m' := by omega
        nlinarith
      obtain ⟨e, he, h1, h2⟩ := ih m' hm'lt
        (fun p pp hpd => hsmooth p pp (hm' ▸ Dvd.dvd.mul_left hpd _)) hm'd
      exact ⟨e, hm' ▸ Dvd.dvd.mul_left he _, h1, h2⟩
    · refine ⟨m, dvd_rfl, hdm, ?_⟩
      rw [hm']
      exact Nat.mul_le_mul hple (by omega)

/-- If `a_n` is classified by level then `l_n` has no divisor `e` with `d_n < e ≤ √l_n`. -/
theorem no_middle_divisor {n : ℕ} (hlev : ClassifiedByLevel a n) {e : ℕ}
    (he : e ∣ lval a n) (hde : jump a n < e) (hee : e * e ≤ lval a n) : False := by
  have hl := lval_ne_zero_of_classifiedByLevel hlev
  have hlt := lval_ne_zero_iff.mp hl
  have hk : weight a n ≤ e := weight_le hlt hde he
  have hkpos : 0 < weight a n := by have := (weight_spec hlt).1; omega
  unfold ClassifiedByLevel at hlev
  rw [level_eq hl] at hlev
  have h1 : lval a n / e ≤ lval a n / weight a n := Nat.div_le_div_left hk hkpos
  have h2 : e ≤ lval a n / e := (Nat.le_div_iff_mul_le (by omega)).mpr hee
  omega

/-- **Structural lemma.** If `a_n` is classified by level, `d_n ≥ 1` and `d_n ^ 4 ≤ l_n`, then
`l_n = s * q` with `q` a prime and `s ≤ d_n`. -/
theorem lval_eq_mul_prime_of_classifiedByLevel {n : ℕ} (hlev : ClassifiedByLevel a n)
    (hd : 1 ≤ jump a n) (h4 : jump a n ^ 4 ≤ lval a n) :
    ∃ s q, q.Prime ∧ s ≤ jump a n ∧ lval a n = s * q := by
  set d := jump a n with hd_def
  set l := lval a n with hl_def
  have hl := lval_ne_zero_of_classifiedByLevel hlev
  have hlt : d < l := lval_ne_zero_iff.mp hl
  -- `l` has a prime factor `q > d`.
  obtain ⟨q, hq, hql, hdq⟩ : ∃ q, q.Prime ∧ q ∣ l ∧ d < q := by
    by_contra hcon
    push Not at hcon
    obtain ⟨e, he, hde, hed⟩ := exists_dvd_of_smooth hd l (fun p pp hpd => hcon p pp hpd) hlt
    refine no_middle_divisor hlev he hde ?_
    calc e * e ≤ (d * d) * (d * d) := Nat.mul_le_mul hed hed
      _ = d ^ 4 := by ring
      _ ≤ l := h4
  -- `q > √l`
  have hqq : l < q * q := by
    by_contra hcon
    exact no_middle_divisor hlev hql hdq (by omega)
  obtain ⟨s, hs⟩ := hql
  refine ⟨s, q, hq, ?_, show l = s * q by rw [hs, mul_comm]⟩
  by_contra hsd
  push Not at hsd
  have hsq : s < q := by
    by_contra h
    push Not at h
    have : q * q ≤ q * s := Nat.mul_le_mul_left q h
    omega
  refine no_middle_divisor hlev (show s ∣ l from ⟨q, by rw [hs, mul_comm]⟩) hsd ?_
  show s * s ≤ l
  rw [hs]
  calc s * s ≤ q * s := Nat.mul_le_mul_right s hsq.le
    _ = q * s := rfl

end WLJ

/-
# The decomposition applied to the sequence of primes

`P n = Nat.nth Nat.Prime n` is the `n`-th prime, **counted from 0** (`P 0 = 2`, `P 1 = 3`, …).
So the paper's `p_n` is our `P (n - 1)`; this shift is irrelevant for density statements.
-/

namespace WLJ

open Nat

/-- The sequence of primes, `P 0 = 2, P 1 = 3, P 2 = 5, …`. -/
noncomputable abbrev P (n : ℕ) : ℕ := Nat.nth Nat.Prime n

theorem P_prime (n : ℕ) : (P n).Prime := Nat.prime_nth_prime n

theorem P_strictMono : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime

theorem P_lt_succ (n : ℕ) : P n < P (n + 1) := P_strictMono (Nat.lt_succ_self n)

theorem jump_P_pos (n : ℕ) : 1 ≤ jump P n := by
  unfold jump; have := P_lt_succ n; omega

theorem P_succ_eq (n : ℕ) : P (n + 1) = P n + jump P n := by
  unfold jump; have := P_lt_succ n; omega

/-- The paper's identity `p_n = l_n + g_n` (when the decomposition exists). -/
theorem P_eq_lval_add_jump {n : ℕ} (h : lval P n ≠ 0) : P n = lval P n + jump P n := by
  have := lval_eq_of_ne_zero h
  unfold lval at *
  split_ifs at * <;> omega

/-- Sum of the gaps telescopes: `∑_{n < N} g_n = P N - 2`. -/
theorem sum_jump_P (N : ℕ) : ∑ n ∈ Finset.range N, jump P n = P N - P 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 := P_lt_succ N
    have h2 : P 0 ≤ P N := P_strictMono.monotone (Nat.zero_le N)
    unfold jump; omega

/-- Exactly `N` primes are smaller than `P N`. -/
theorem primeCounting'_P (N : ℕ) : Nat.primeCounting' (P N) = N := Nat.primeCounting'_nth_eq N

end WLJ

/-
# The combinatorial counting bound

For every `N` and every `G ≥ 0`, writing `x = P N`,

  #{n < N | P n classified by level}
      ≤ x / (G + 1) + (G⁴ + G + 1) + ∑_{1 ≤ g ≤ G} ∑_{1 ≤ s ≤ g} #{q ≤ x/s | q, s q + g, s q + 2 g prime}.

* The first term counts the `n` with a large gap `g_n > G` (the gaps add up to `< x`).
* The second term counts the `n` with `P n ≤ G⁴ + G`.
* For the remaining `n`, the structural lemma gives `l_n = s q` with `q` prime and `s ≤ g_n`,
  so that `P n = s q + g_n` and `P (n+1) = s q + 2 g_n` are prime: `n` is recorded by a prime
  triple.
-/

namespace WLJ

open Finset

/-- `{q ≤ X | q, s q + g, s q + 2 g are all prime}`. -/
noncomputable def tripleSet (g s : ℕ) (X : ℝ) : Finset ℕ :=
  (range (⌊X⌋₊ + 1)).filter (fun q => q.Prime ∧ (s * q + g).Prime ∧ (s * q + 2 * g).Prime)

/-- The number of `n < N` such that the prime `P n` is classified by level. -/
noncomputable def levelCount (N : ℕ) : ℕ := ((range N).filter (ClassifiedByLevel P)).card

theorem levelCount_le (N G : ℕ) :
    levelCount N ≤ P N / (G + 1) + (G ^ 4 + G + 1) +
      ∑ g ∈ Icc 1 G, ∑ s ∈ Icc 1 g, (tripleSet g s ((P N : ℝ) / s)).card := by
  classical
  set S := (range N).filter (ClassifiedByLevel P) with hS
  set A := S.filter (fun n => G < jump P n)
  set B := S.filter (fun n => P n ≤ G ^ 4 + G)
  set C := S.filter (fun n => jump P n ≤ G ∧ G ^ 4 + G < P n)
  have hsub : S ⊆ A ∪ B ∪ C := by
    intro n hn
    simp only [A, B, C, mem_union, mem_filter]
    by_cases h1 : G < jump P n
    · exact Or.inl (Or.inl ⟨hn, h1⟩)
    by_cases h2 : P n ≤ G ^ 4 + G
    · exact Or.inl (Or.inr ⟨hn, h2⟩)
    exact Or.inr ⟨hn, by omega, by omega⟩
  have hS_le : S.card ≤ A.card + B.card + C.card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (by
      have := card_union_le A B; omega))
  -- Large gaps.
  have hA : A.card ≤ P N / (G + 1) := by
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos G)]
    calc A.card * (G + 1) = A.card • (G + 1) := by rw [smul_eq_mul]
      _ ≤ ∑ n ∈ A, jump P n := card_nsmul_le_sum _ _ _ (fun n hn => by
          simp only [A, mem_filter] at hn; omega)
      _ ≤ ∑ n ∈ range N, jump P n :=
          sum_le_sum_of_subset (fun n hn => by
            simp only [A, S, mem_filter] at hn; exact hn.1.1)
      _ = P N - P 0 := sum_jump_P N
      _ ≤ P N := Nat.sub_le _ _
  -- Small primes.
  have hB : B.card ≤ G ^ 4 + G + 1 := by
    have := card_le_card_of_injOn (s := B) (t := range (G ^ 4 + G + 1)) P
      (fun n hn => by
        simp only [B, coe_filter, Set.mem_ofPred_eq] at hn
        simp only [coe_range, Set.mem_Iio]; omega)
      (P_strictMono.injective.injOn)
    simpa using this
  -- The rest is controlled by prime triples.
  have hC : C.card ≤ ∑ g ∈ Icc 1 G, ∑ s ∈ Icc 1 g, (tripleSet g s ((P N : ℝ) / s)).card := by
    set U := (Icc 1 G).biUnion (fun g => (Icc 1 g).biUnion
      (fun s => (tripleSet g s ((P N : ℝ) / s)).image (fun q => s * q + g)))
    have hmaps : Set.MapsTo P C U := by
      intro n hn
      simp only [C, S, coe_filter, mem_filter, mem_range, Set.mem_ofPred_eq] at hn
      obtain ⟨⟨hnN, hlev⟩, hgG, hPG⟩ := hn
      have hl := lval_ne_zero_of_classifiedByLevel hlev
      have hPeq := P_eq_lval_add_jump hl
      have hg1 := jump_P_pos n
      have h4 : jump P n ^ 4 ≤ lval P n := by
        have : jump P n ^ 4 ≤ G ^ 4 := Nat.pow_le_pow_left hgG 4
        omega
      obtain ⟨s, q, hq, hsg, hlsq⟩ := lval_eq_mul_prime_of_classifiedByLevel hlev hg1 h4
      have hs1 : 1 ≤ s := by
        rcases Nat.eq_zero_or_pos s with h | h
        · rw [h, zero_mul] at hlsq; exact absurd hlsq hl
        · exact h
      have hPN : P n < P N := P_strictMono hnN
      simp only [U, coe_biUnion, coe_Icc, Set.mem_iUnion, coe_image, Set.mem_image,
        Set.mem_Icc, exists_prop]
      refine ⟨jump P n, ⟨hg1, hgG⟩, s, ⟨hs1, hsg⟩, q, ?_, by rw [hPeq, hlsq]⟩
      simp only [tripleSet, coe_filter, mem_range, Set.mem_ofPred_eq]
      refine ⟨?_, hq, ?_, ?_⟩
      · rw [Nat.lt_add_one_iff]
        apply Nat.le_floor
        rw [le_div_iff₀ (by exact_mod_cast hs1)]
        have : q * s ≤ P N := by rw [mul_comm]; omega
        exact_mod_cast this
      · rw [← hlsq, ← hPeq]; exact P_prime n
      · have : s * q + 2 * jump P n = P (n + 1) := by rw [P_succ_eq, hPeq, hlsq]; ring
        rw [this]; exact P_prime (n + 1)
    calc C.card ≤ U.card := card_le_card_of_injOn P hmaps P_strictMono.injective.injOn
      _ ≤ ∑ g ∈ Icc 1 G, ((Icc 1 g).biUnion
            (fun s => (tripleSet g s ((P N : ℝ) / s)).image (fun q => s * q + g))).card :=
          card_biUnion_le
      _ ≤ _ := sum_le_sum (fun g _ => card_biUnion_le.trans
            (sum_le_sum (fun s _ => card_image_le)))
  unfold levelCount
  rw [← hS]
  omega

end WLJ

/-
# Conjecture 9 of arXiv:0711.0865

> The prime numbers classified by level are rarefying among the primes.

Formally: the proportion of the first `N` primes that are classified by level (`k_n > L_n`)
tends to `0` as `N → ∞`.

## Structure of the proof

This file reduces Conjecture 9 to a sieve estimate for prime triples, `TripleSieveBound`:

  `conjecture9_of_sieve : TripleSieveBound → Conjecture9`.

`TripleSieveBound` itself is proved with Brun's pure sieve in `Sieve/SieveBound.lean`
(`WLJ.Sieve.tripleSieveBound`), which also states the unconditional `WLJ.conjecture9 : Conjecture9`.

## Proof outline

Let `x = P N` and `G = ⌊(log x)^{3/2}⌋`. By `levelCount_le`,

  #{n < N | classified by level} ≤ x/(G+1) + (G⁴+G+1) + ∑_{g ≤ G} ∑_{s ≤ g} #{q ≤ x/s | q, sq+g, sq+2g prime}.

The sieve bound gives `≪ x (log G)⁴ (log log x)³ G / (log x)³` for the double sum (the inner
sum over `s` contributes a factor `∑ 1/s ≤ 1 + log G`). Since `N ≫ x / log x` (Chebyshev,
`Chebyshev.pi_ge` in Mathlib), the ratio is

  ≪ 1/√(log x) + (log x)⁷/x + (log log x)⁷/√(log x) → 0.
-/

namespace WLJ

open Finset Real Filter Topology Asymptotics

/-- **The sieve hypothesis.** There is a constant `C` such that, for all `g, s ≥ 1` and `X ≥ 16`,

  #{q ≤ X | q, s q + g, s q + 2 g all prime} ≤ C · X · log(g s + 2)³ · (log log X)³ / (log X)³.

This is a classical consequence of Brun's pure sieve; it is proved in `Sieve/SieveBound.lean`. -/
def TripleSieveBound : Prop :=
  ∃ C : ℝ, ∀ g s : ℕ, 1 ≤ g → 1 ≤ s → ∀ X : ℝ, 16 ≤ X →
    ((tripleSet g s X).card : ℝ) ≤ C * X * log (g * s + 2) ^ 3 * log (log X) ^ 3 / log X ^ 3

/-- **Conjecture 9** of the paper: the primes classified by level are rarefying among
the primes, i.e. `#{n < N | P n is classified by level} / N → 0`. -/
def Conjecture9 : Prop :=
  Tendsto (fun N : ℕ => (levelCount N : ℝ) / N) atTop (𝓝 0)

/-! ### Step 1: summing the sieve bound -/

theorem sum_tripleSet_le {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ g s : ℕ, 1 ≤ g → 1 ≤ s → ∀ X : ℝ, 16 ≤ X →
      ((tripleSet g s X).card : ℝ) ≤ C * X * log (g * s + 2) ^ 3 * log (log X) ^ 3 / log X ^ 3)
    {x : ℝ} {G : ℕ} (hG1 : 1 ≤ G) (hGx : (G : ℝ) ≤ √x / 16) :
    ∑ g ∈ Icc 1 G, ∑ s ∈ Icc 1 g, ((tripleSet g s (x / s)).card : ℝ) ≤
      8 * C * x * log ((G : ℝ) ^ 2 + 2) ^ 3 * log (log x) ^ 3 / log x ^ 3 *
        (G * (1 + log G)) := by
  have hG1' : (1 : ℝ) ≤ G := by exact_mod_cast hG1
  have hsqrt : 16 ≤ √x := by linarith
  have hx0 : 0 < x := Real.sqrt_pos.mp (by linarith)
  have hxsq : √x * √x = x := Real.mul_self_sqrt hx0.le
  have hx1 : 1 < x := by nlinarith
  have hlogx : 0 < log x := Real.log_pos hx1
  have hloglogx : 0 ≤ log (log x) := by
    apply Real.log_nonneg
    rw [Real.le_log_iff_exp_le hx0]
    have := Real.exp_one_lt_d9
    nlinarith
  set K := 8 * C * x * log ((G : ℝ) ^ 2 + 2) ^ 3 * log (log x) ^ 3 / log x ^ 3 with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ log ((G : ℝ) ^ 2 + 2) := Real.log_nonneg (by nlinarith)
    rw [hK]; positivity
  have hterm : ∀ g ∈ Icc 1 G, ∀ s ∈ Icc 1 g,
      ((tripleSet g s (x / s)).card : ℝ) ≤ K * (1 / s) := by
    intro g hg s hs
    rw [mem_Icc] at hg hs
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs.1
    have hsG : (s : ℝ) ≤ G := by exact_mod_cast hs.2.trans hg.2
    have hgG : (g : ℝ) ≤ G := by exact_mod_cast hg.2
    have hg0 : (0 : ℝ) ≤ g := by positivity
    have hspos : (0 : ℝ) < s := by linarith
    have hX1 : 16 * √x ≤ x / s := by
      rw [le_div_iff₀ hspos]
      nlinarith
    have hX16 : 16 ≤ x / s := by nlinarith
    have hXsq : √x ≤ x / s := by nlinarith
    have hXx : x / s ≤ x := div_le_self hx0.le hs1
    have hXpos : 0 < x / s := by linarith
    have hlogX_ge : log x / 2 ≤ log (x / s) := by
      rw [← Real.log_sqrt hx0.le]; exact Real.log_le_log (by positivity) hXsq
    have hlogX_le : log (x / s) ≤ log x := Real.log_le_log hXpos hXx
    have hlogX_one : 1 ≤ log (x / s) := by
      rw [Real.le_log_iff_exp_le hXpos]
      have := Real.exp_one_lt_d9
      linarith
    have hll0 : 0 ≤ log (log (x / s)) := Real.log_nonneg hlogX_one
    have hll : log (log (x / s)) ≤ log (log x) := Real.log_le_log (by linarith) hlogX_le
    have hgs0 : 0 ≤ log ((g : ℝ) * s + 2) := Real.log_nonneg (by nlinarith)
    have hgs : log ((g : ℝ) * s + 2) ≤ log ((G : ℝ) ^ 2 + 2) :=
      Real.log_le_log (by positivity) (by nlinarith)
    calc ((tripleSet g s (x / s)).card : ℝ)
        ≤ C * (x / s) * log ((g : ℝ) * s + 2) ^ 3 * log (log (x / s)) ^ 3 / log (x / s) ^ 3 :=
          hC g s hg.1 hs.1 (x / s) hX16
      _ ≤ C * (x / s) * log ((G : ℝ) ^ 2 + 2) ^ 3 * log (log x) ^ 3 / (log x / 2) ^ 3 := by
          have hGA : 0 ≤ log ((G : ℝ) ^ 2 + 2) := Real.log_nonneg (by nlinarith)
          gcongr
      _ = K * (1 / s) := by
          rw [hK]; field_simp; ring
  calc ∑ g ∈ Icc 1 G, ∑ s ∈ Icc 1 g, ((tripleSet g s (x / s)).card : ℝ)
      ≤ ∑ g ∈ Icc 1 G, ∑ s ∈ Icc 1 g, K * (1 / (s : ℝ)) :=
        sum_le_sum fun g hg => sum_le_sum fun s hs => hterm g hg s hs
    _ = ∑ g ∈ Icc 1 G, K * (harmonic g : ℝ) := by
        refine sum_congr rfl fun g _ => ?_
        rw [← mul_sum, harmonic_eq_sum_Icc]
        push_cast
        simp [one_div]
    _ ≤ ∑ g ∈ Icc 1 G, K * (1 + log G) := by
        refine sum_le_sum fun g hg => ?_
        rw [mem_Icc] at hg
        gcongr
        refine (harmonic_le_one_add_log g).trans ?_
        gcongr
        · exact_mod_cast hg.1
        · exact hg.2
    _ = K * (G * (1 + log G)) := by
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
        push_cast
        ring

/-! ### Step 2: the number of primes -/

theorem primeCounting_P (N : ℕ) : Nat.primeCounting (P N) = N + 1 := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, ← Nat.primeCounting',
    primeCounting'_P]
  simp [P_prime N]

theorem tendsto_P : Tendsto (fun N => (P N : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp P_strictMono.tendsto_atTop

/-- `N ≥ x / (2 log x)` where `x = P N`, as soon as `log (x+1) + log x ≤ x (log 2 - 1/2)`. -/
theorem N_ge {N : ℕ} (hlog : 1 ≤ log (P N : ℝ))
    (h : log ((P N : ℝ) + 1) + log (P N : ℝ) ≤ (P N : ℝ) * (log 2 - 1 / 2)) :
    (P N : ℝ) / (2 * log (P N : ℝ)) ≤ N := by
  have hpi := Chebyshev.pi_ge (P N)
  rw [primeCounting_P] at hpi
  push_cast at hpi
  have hy : 0 < log (P N : ℝ) := by linarith
  rw [div_le_iff₀ hy] at hpi
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-! ### Step 3: the final estimate -/

/-- The explicit majorant of the proportion `levelCount N / N`, as a function of `x = P N`. -/
noncomputable def majorant (C x : ℝ) : ℝ :=
  2 / √(log x) + 6 * (log x ^ 7 / x) + 3072 * C * (log (log x) ^ 7 / √(log x))

theorem tendsto_majorant (C : ℝ) : Tendsto (majorant C) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x => 2 / √(log x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_log_atTop)
  have h2 : Tendsto (fun x => log x ^ 7 / x) atTop (𝓝 0) := by
    have := tendsto_pow_log_div_mul_add_atTop 1 0 7 one_ne_zero
    simpa using this
  have h3 : Tendsto (fun y => log y ^ 7 / √y) atTop (𝓝 0) := by
    have := (isLittleO_log_rpow_rpow_atTop (7 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    rw [Real.sqrt_eq_rpow]
    norm_cast
  have h3' := h3.comp tendsto_log_atTop
  have := (h1.add (h2.const_mul 6)).add (h3'.const_mul (3072 * C))
  rw [show (0 : ℝ) = 0 + 6 * 0 + 3072 * C * 0 by ring]
  exact this

theorem levelCount_div_le {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ g s : ℕ, 1 ≤ g → 1 ≤ s → ∀ X : ℝ, 16 ≤ X →
      ((tripleSet g s X).card : ℝ) ≤ C * X * log (g * s + 2) ^ 3 * log (log X) ^ 3 / log X ^ 3)
    {N : ℕ} (hE1 : 3 ≤ log (P N : ℝ))
    (hE2 : log (P N : ℝ) * √(log (P N : ℝ)) ≤ √(P N : ℝ) / 16)
    (hE3 : log ((P N : ℝ) + 1) + log (P N : ℝ) ≤ (P N : ℝ) * (log 2 - 1 / 2)) :
    (levelCount N : ℝ) / N ≤ majorant C (P N) := by
  set x : ℝ := (P N : ℝ) with hx
  set y := log x with hy
  have hy3 : 3 ≤ y := hE1
  have hy0 : 0 < y := by linarith
  have hsy1 : 1 ≤ √y := by rw [Real.one_le_sqrt]; linarith
  have hsyy : √y * √y = y := Real.mul_self_sqrt hy0.le
  have hsy0 : 0 < √y := by linarith
  have hx0 : 0 < x := by rw [hx]; exact_mod_cast (P_prime N).pos
  set G : ℕ := ⌊y * √y⌋₊ with hG
  have hGle : (G : ℝ) ≤ y * √y := Nat.floor_le (by positivity)
  have hGlt : y * √y < G + 1 := Nat.lt_floor_add_one _
  have hG1 : 1 ≤ G := Nat.le_floor (by push_cast; nlinarith)
  have hG1' : (1 : ℝ) ≤ G := by exact_mod_cast hG1
  have hGx : (G : ℝ) ≤ √x / 16 := hGle.trans hE2
  -- the counting bound, in `ℝ`
  have hcount : (levelCount N : ℝ) ≤ x / (G + 1) + ((G : ℝ) ^ 4 + G + 1) +
      8 * C * x * log ((G : ℝ) ^ 2 + 2) ^ 3 * log y ^ 3 / y ^ 3 * (G * (1 + log G)) := by
    have h := levelCount_le N G
    have h' : (levelCount N : ℝ) ≤ ((P N / (G + 1) : ℕ) : ℝ) + ((G : ℝ) ^ 4 + G + 1) +
        ∑ g ∈ Icc 1 G, ∑ s ∈ Icc 1 g, ((tripleSet g s ((P N : ℝ) / s)).card : ℝ) := by
      exact_mod_cast h
    have hdiv : ((P N / (G + 1) : ℕ) : ℝ) ≤ x / (G + 1) := by
      rw [hx]; exact_mod_cast Nat.cast_div_le
    have hsum := sum_tripleSet_le hC0 hC hG1 hGx
    linarith
  -- `N ≥ x / (2 y)`
  have hN : x / (2 * y) ≤ N := N_ge (by linarith) hE3
  have hxy : 0 < x / (2 * y) := by positivity
  have hcount0 : (0 : ℝ) ≤ levelCount N := by positivity
  -- bounds on the pieces
  have hlogy : 1 ≤ log y := by
    rw [Real.le_log_iff_exp_le hy0]
    have := Real.exp_one_lt_d9
    linarith
  have hlogG : log G ≤ log y + log y / 2 := by
    calc log G ≤ log (y * √y) := Real.log_le_log (by positivity) hGle
      _ = log y + log y / 2 := by
        rw [Real.log_mul hy0.ne' hsy0.ne', Real.log_sqrt hy0.le]
  have hlogG0 : 0 ≤ log (G : ℝ) := Real.log_nonneg hG1'
  have hA : log ((G : ℝ) ^ 2 + 2) ≤ 4 * log y := by
    rw [← Real.log_rpow hy0]
    apply Real.log_le_log (by positivity)
    have hG2 : (G : ℝ) ^ 2 ≤ y ^ 3 := by
      calc (G : ℝ) ^ 2 ≤ (y * √y) ^ 2 := by gcongr
        _ = y ^ 3 := by rw [mul_pow, Real.sq_sqrt hy0.le]; ring
    have : y ^ 3 + 2 ≤ y ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      nlinarith [pow_pos hy0 3]
    linarith
  have hA0 : 0 ≤ log ((G : ℝ) ^ 2 + 2) := Real.log_nonneg (by nlinarith)
  have hG4 : (G : ℝ) ^ 4 + G + 1 ≤ 3 * y ^ 6 := by
    have hGy : (G : ℝ) ≤ y ^ 2 := by
      calc (G : ℝ) ≤ y * √y := hGle
        _ ≤ y * y := by gcongr; nlinarith
        _ = y ^ 2 := by ring
    have : (G : ℝ) ^ 4 ≤ y ^ 6 := by
      calc (G : ℝ) ^ 4 ≤ (y * √y) ^ 4 := by gcongr
        _ = y ^ 6 := by
          rw [mul_pow, show √y ^ 4 = (√y * √y) ^ 2 by ring, hsyy]; ring
    have : y ^ 2 ≤ y ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have : (1 : ℝ) ≤ y ^ 6 := one_le_pow₀ (by linarith)
    linarith
  calc (levelCount N : ℝ) / N
      ≤ (levelCount N : ℝ) / (x / (2 * y)) := div_le_div_of_nonneg_left hcount0 hxy hN
    _ = (levelCount N : ℝ) * (2 * y / x) := by field_simp
    _ ≤ (x / (G + 1) + ((G : ℝ) ^ 4 + G + 1) +
          8 * C * x * log ((G : ℝ) ^ 2 + 2) ^ 3 * log y ^ 3 / y ^ 3 * (G * (1 + log G))) *
          (2 * y / x) := by gcongr
    _ = 2 * y / (G + 1) + ((G : ℝ) ^ 4 + G + 1) * 2 * y / x +
          16 * C * G * (1 + log G) * log ((G : ℝ) ^ 2 + 2) ^ 3 * log y ^ 3 / y ^ 2 := by
        field_simp
        ring
    _ ≤ 2 / √y + 6 * (y ^ 7 / x) + 3072 * C * (log y ^ 7 / √y) := by
        gcongr ?_ + ?_ + ?_
        · rw [div_le_div_iff₀ (by positivity) hsy0]
          nlinarith
        · rw [div_le_iff₀ hx0, mul_div_assoc', div_mul_cancel₀ _ hx0.ne']
          nlinarith [pow_pos hy0 6]
        · calc 16 * C * G * (1 + log G) * log ((G : ℝ) ^ 2 + 2) ^ 3 * log y ^ 3 / y ^ 2
              ≤ 16 * C * (y * √y) * (3 * log y) * (4 * log y) ^ 3 * log y ^ 3 / y ^ 2 := by
                gcongr
                linarith
            _ = 3072 * C * (log y ^ 7 / √y) := by
                field_simp
                rw [Real.sq_sqrt hy0.le]
                ring
    _ = majorant C x := by simp [majorant, hy]

/-- **Conjecture 9, conditional on the sieve bound.** If `TripleSieveBound` holds, then the primes
classified by level have density zero among the primes. -/
theorem conjecture9_of_sieve (H : TripleSieveBound) : Conjecture9 := by
  obtain ⟨C₀, hC₀⟩ := H
  set C := max C₀ 0 with hCdef
  have hC0 : 0 ≤ C := le_max_right _ _
  have hC : ∀ g s : ℕ, 1 ≤ g → 1 ≤ s → ∀ X : ℝ, 16 ≤ X →
      ((tripleSet g s X).card : ℝ) ≤ C * X * log (g * s + 2) ^ 3 * log (log X) ^ 3 / log X ^ 3 := by
    intro g s hg hs X hX
    refine (hC₀ g s hg hs X hX).trans ?_
    have hX0 : 0 < X := by linarith
    have hlogX : 1 ≤ log X := by
      rw [Real.le_log_iff_exp_le hX0]
      have := Real.exp_one_lt_d9
      linarith
    have : 0 ≤ log (log X) := Real.log_nonneg hlogX
    have : 0 ≤ log ((g : ℝ) * s + 2) := Real.log_nonneg (by
      have : (0 : ℝ) ≤ g * s := by positivity
      linarith)
    gcongr
    exact le_max_left _ _
  -- the three eventual conditions on `x`
  have hE1 : ∀ᶠ x : ℝ in atTop, 3 ≤ log x := tendsto_log_atTop.eventually_ge_atTop 3
  have hE2 : ∀ᶠ x : ℝ in atTop, log x * √(log x) ≤ √x / 16 := by
    have h := (isLittleO_log_rpow_rpow_atTop (3 / 2 : ℝ)
      (by norm_num : (0 : ℝ) < 1 / 2)).bound (by norm_num : (0 : ℝ) < 1 / 16)
    filter_upwards [h, hE1, eventually_gt_atTop (0 : ℝ)] with x hx hx3 hx0
    have hl0 : 0 < log x := by linarith
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hx
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hl0, Real.rpow_one,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hx
    linarith
  have hE3 : ∀ᶠ x : ℝ in atTop, log (x + 1) + log x ≤ x * (log 2 - 1 / 2) := by
    have h := isLittleO_log_id_atTop.bound (by norm_num : (0 : ℝ) < 1 / 20)
    filter_upwards [h, eventually_ge_atTop (20 : ℝ)] with x hx hx20
    have hx0 : 0 < x := by linarith
    rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)), id, Real.norm_of_nonneg hx0.le] at hx
    have h2 : log (x + 1) ≤ log 2 + log x := by
      rw [← Real.log_mul (by norm_num) hx0.ne']
      exact Real.log_le_log (by linarith) (by linarith)
    have := Real.log_two_gt_d9
    have := Real.log_two_lt_d9
    nlinarith
  have hev : ∀ᶠ N : ℕ in atTop, (levelCount N : ℝ) / N ≤ majorant C (P N) := by
    filter_upwards [tendsto_P.eventually hE1, tendsto_P.eventually hE2,
      tendsto_P.eventually hE3] with N h1 h2 h3
    exact levelCount_div_le hC0 hC h1 h2 h3
  exact squeeze_zero' (Eventually.of_forall fun N => by positivity) hev
    ((tendsto_majorant C).comp tendsto_P)

end WLJ

/-
# Elementary estimates for sums and products over primes

* `prod_one_sub_inv_le`: the Euler product bound `∏_{p < N} (1 - 1/p) ≤ 1 / log N`,
  deduced from Mathlib's Euler product for `n ↦ n^{-σ}` by letting `σ → 1⁺`.
* `sum_primesBelow_inv_le`: a Mertens-type upper bound
  `∑_{p < N} 1/p ≤ cM · (1 + log (log₂ N + 1))`, deduced from Mathlib's Chebyshev bound
  `π(x) ≪ x / log x` by summing over dyadic blocks.
* `prod_primeFactors_inv_le`: `∏_{p ∣ m} (1 - 1/p)⁻¹ ≤ e · (log₂ m + 1)`.
-/

namespace WLJ.Sieve

open Real Finset Filter Topology

/-! ### The Euler product lower bound -/

theorem sum_rpow_le_prod_primesBelow (N : ℕ) {σ : ℝ} (hσ : 1 < σ) :
    ∑ m ∈ Ico 1 N, (m : ℝ) ^ (-σ) ≤ ∏ p ∈ N.primesBelow, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  classical
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n : ℝ) ^ (-σ)
      map_one' := by simp
      map_mul' := fun a b => by
        push_cast
        exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _) }
  have hsum : Summable f := Real.summable_nat_rpow.mpr (by linarith)
  have h := EulerProduct.prod_primesBelow_geometric_eq_tsum_smoothNumbers hsum N
  have hf : ∀ n : ℕ, f n = (n : ℝ) ^ (-σ) := fun n => rfl
  simp only [hf] at h
  rw [h]
  have hsub : Summable (fun m : N.smoothNumbers => ((m : ℕ) : ℝ) ^ (-σ)) :=
    (hsum.subtype N.smoothNumbers)
  have hmem : ∀ m ∈ Ico 1 N, m ∈ N.smoothNumbers := fun m hm => by
    rw [mem_Ico] at hm
    exact Nat.mem_smoothNumbers_of_lt (by omega) hm.2
  calc ∑ m ∈ Ico 1 N, (m : ℝ) ^ (-σ)
      = ∑ m ∈ (Ico 1 N).subtype (· ∈ N.smoothNumbers), ((m : ℕ) : ℝ) ^ (-σ) :=
        (sum_subtype_of_mem (fun m : ℕ => (m : ℝ) ^ (-σ)) hmem).symm
    _ ≤ ∑' m : N.smoothNumbers, ((m : ℕ) : ℝ) ^ (-σ) :=
        hsub.sum_le_tsum _ (fun _ _ => by positivity)

theorem sum_inv_le_prod_primesBelow (N : ℕ) :
    ∑ m ∈ Ico 1 N, (1 / (m : ℝ)) ≤ ∏ p ∈ N.primesBelow, (1 - 1 / (p : ℝ))⁻¹ := by
  have hcont_sum : Tendsto (fun σ : ℝ => ∑ m ∈ Ico 1 N, (m : ℝ) ^ (-σ)) (𝓝[>] 1)
      (𝓝 (∑ m ∈ Ico 1 N, (m : ℝ) ^ (-(1 : ℝ)))) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    apply tendsto_finsetSum
    intro m hm
    rw [mem_Ico] at hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm.1
    have hm0 : (m : ℝ) ≠ 0 := by linarith
    exact ((continuous_const.rpow continuous_neg (fun _ => Or.inl hm0)).tendsto 1)
  have hcont_prod : Tendsto (fun σ : ℝ => ∏ p ∈ N.primesBelow, (1 - (p : ℝ) ^ (-σ))⁻¹) (𝓝[>] 1)
      (𝓝 (∏ p ∈ N.primesBelow, (1 - (p : ℝ) ^ (-(1 : ℝ)))⁻¹)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    apply tendsto_finsetProd
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hc : Tendsto (fun σ : ℝ => (p : ℝ) ^ (-σ)) (𝓝 1) (𝓝 ((p : ℝ) ^ (-(1 : ℝ)))) :=
      (continuous_const.rpow continuous_neg (fun _ => Or.inl hp0)).tendsto 1
    refine (tendsto_const_nhds.sub hc).inv₀ ?_
    rw [Real.rpow_neg_one]
    have : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hle := le_of_tendsto_of_tendsto hcont_sum hcont_prod
    (eventually_nhdsWithin_of_forall fun σ hσ => sum_rpow_le_prod_primesBelow N hσ)
  simpa [Real.rpow_neg_one] using hle

/-- **Euler product bound.** For `N ≥ 2`, `∏_{p < N} (1 - 1/p) ≤ 1 / log N`. -/
theorem prod_one_sub_inv_le {N : ℕ} (hN : 2 ≤ N) :
    ∏ p ∈ N.primesBelow, (1 - 1 / (p : ℝ)) ≤ 1 / log N := by
  have hharm : log N ≤ ∑ m ∈ Ico 1 N, (1 / (m : ℝ)) := by
    have h := log_add_one_le_harmonic (N - 1)
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    have hIcc : Icc 1 (N - 1) = Ico 1 N := by
      ext m; simp only [mem_Icc, mem_Ico]; omega
    rw [hIcc] at h
    have hc : ((N - 1 : ℕ) : ℝ) + 1 = N := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hc] at h
    simpa [one_div] using h
  have hlog : 0 < log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hprod := (hharm.trans (sum_inv_le_prod_primesBelow N))
  rw [prod_inv_distrib] at hprod
  have hpos : 0 < ∏ p ∈ N.primesBelow, (1 - 1 / (p : ℝ)) := by
    apply prod_pos
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  rw [le_inv_comm₀ hlog hpos] at hprod
  rwa [one_div]

/-! ### A Mertens-type upper bound -/

/-- The constant in the Mertens-type bound. -/
noncomputable def cM : ℝ := 4 * (log 4 + 1) / log 2

theorem cM_pos : 0 < cM := by
  unfold cM
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have := Real.log_pos (by norm_num : (1 : ℝ) < 4)
  positivity

/-- `π(2^{J+1}) ≤ cM · 2^J / (J+1)`. -/
theorem primeCounting_two_pow_le (J : ℕ) :
    (Nat.primeCounting (2 ^ (J + 1)) : ℝ) ≤ cM * 2 ^ J / (J + 1) := by
  set x : ℝ := 2 ^ (J + 1) with hx
  have hx2 : (2 : ℝ) ≤ x := by
    rw [hx]; calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (J + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h := Chebyshev.pi_le_log4_mul_div (x := x) (by linarith)
  have hfl : ⌊x⌋₊ = 2 ^ (J + 1) := by rw [hx]; exact_mod_cast Nat.floor_natCast (2 ^ (J + 1))
  rw [hfl] at h
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlogsqrt : log √x = (J + 1) * log 2 / 2 := by
    rw [Real.log_sqrt (by linarith), hx, Real.log_pow]; push_cast; ring
  have hls_pos : 0 < log √x := by rw [hlogsqrt]; positivity
  -- `√x ≤ x / log √x` because `log √x ≤ √x`
  have hsq : √x ≤ x / log √x := by
    rw [le_div_iff₀ hls_pos]
    have h1 : log √x ≤ √x := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have h2 : √x * √x = x := Real.mul_self_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg x]
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  calc (Nat.primeCounting (2 ^ (J + 1)) : ℝ) ≤ log 4 * x / log √x + √x := h
    _ ≤ log 4 * x / log √x + x / log √x := by linarith
    _ = (log 4 + 1) * x / log √x := by ring
    _ = cM * 2 ^ J / (J + 1) := by
        rw [hlogsqrt, hx, cM]
        field_simp
        ring

theorem sum_primesBelow_two_pow_le (J : ℕ) :
    ∑ p ∈ (2 ^ J : ℕ).primesBelow, (1 / (p : ℝ)) ≤ cM * harmonic J := by
  induction J with
  | zero => simp
  | succ J ih =>
    classical
    set S := (2 ^ (J + 1)).primesBelow
    have hsplit := sum_filter_add_sum_filter_not S (fun p => 2 ^ J ≤ p) (fun p => 1 / (p : ℝ))
    have hlow : S.filter (fun p => ¬ 2 ^ J ≤ p) = (2 ^ J : ℕ).primesBelow := by
      ext p
      simp only [S, mem_filter, Nat.mem_primesBelow]
      constructor
      · rintro ⟨⟨_, hp⟩, h⟩; exact ⟨by omega, hp⟩
      · rintro ⟨h, hp⟩; exact ⟨⟨by rw [pow_succ]; omega, hp⟩, by omega⟩
    have hblock : ∑ p ∈ S.filter (fun p => 2 ^ J ≤ p), (1 / (p : ℝ)) ≤ cM / (J + 1) := by
      calc ∑ p ∈ S.filter (fun p => 2 ^ J ≤ p), (1 / (p : ℝ))
          ≤ ∑ p ∈ S.filter (fun p => 2 ^ J ≤ p), (1 / (2 : ℝ) ^ J) := by
            apply sum_le_sum
            intro p hp
            rw [mem_filter] at hp
            have : (2 : ℝ) ^ J ≤ p := by exact_mod_cast hp.2
            gcongr
        _ = (S.filter (fun p => 2 ^ J ≤ p)).card * (1 / (2 : ℝ) ^ J) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (Nat.primeCounting (2 ^ (J + 1)) : ℝ) * (1 / (2 : ℝ) ^ J) := by
            gcongr
            have h1 := card_filter_le S (fun p => 2 ^ J ≤ p)
            have h2 : S.card ≤ Nat.primeCounting (2 ^ (J + 1)) := by
              rw [Nat.primesBelow_card_eq_primeCounting']
              exact Nat.monotone_primeCounting' (Nat.le_succ _)
            exact_mod_cast h1.trans h2
        _ ≤ cM * 2 ^ J / (J + 1) * (1 / (2 : ℝ) ^ J) := by
            gcongr; exact primeCounting_two_pow_le J
        _ = cM / (J + 1) := by field_simp
    rw [← hsplit, hlow]
    calc _ ≤ cM / (J + 1) + cM * harmonic J := add_le_add hblock ih
      _ = cM * harmonic (J + 1) := by rw [harmonic_succ]; push_cast; ring

/-- **Mertens-type bound.** `∑_{p < N} 1/p ≤ cM · (1 + log (log₂ N + 1))`. -/
theorem sum_primesBelow_inv_le (N : ℕ) :
    ∑ p ∈ N.primesBelow, (1 / (p : ℝ)) ≤ cM * (1 + log (Nat.log 2 N + 1)) := by
  set J := Nat.log 2 N + 1
  have hsub : N.primesBelow ⊆ (2 ^ J : ℕ).primesBelow := by
    intro p hp
    rw [Nat.mem_primesBelow] at hp ⊢
    exact ⟨hp.1.trans (Nat.lt_pow_succ_log_self (by norm_num) N), hp.2⟩
  calc ∑ p ∈ N.primesBelow, (1 / (p : ℝ)) ≤ ∑ p ∈ (2 ^ J : ℕ).primesBelow, (1 / (p : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ cM * harmonic J := sum_primesBelow_two_pow_le J
    _ ≤ cM * (1 + log J) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast harmonic_le_one_add_log J) cM_pos.le
    _ = cM * (1 + log (Nat.log 2 N + 1)) := by simp [J]

/-! ### The local factor `∏_{p ∣ m} (1 - 1/p)⁻¹` -/

theorem prod_Icc_div_eq (y : ℕ) (hy : 1 ≤ y) :
    ∏ n ∈ Icc 2 y, (1 - 1 / (n : ℝ))⁻¹ = y := by
  induction y with
  | zero => omega
  | succ y ih =>
    rcases Nat.eq_zero_or_pos y with rfl | hy0
    · simp
    rw [prod_Icc_succ_top (by omega), ih hy0]
    push_cast
    have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy0
    have hy0' : (y : ℝ) ≠ 0 := by linarith
    have : (1 - 1 / ((y : ℝ) + 1)) = y / (y + 1) := by field_simp; ring
    rw [this, inv_div]
    field_simp

/-- `∏_{p ∣ m} (1 - 1/p)⁻¹ ≤ e · (log₂ m + 1)`. -/
theorem prod_primeFactors_inv_le {m : ℕ} (hm : m ≠ 0) :
    ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ))⁻¹ ≤ exp 1 * (Nat.log 2 m + 1) := by
  classical
  set y := Nat.log 2 m + 1 with hy
  have hfac : ∀ p ∈ m.primeFactors, (2 : ℝ) ≤ p := fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hpos : ∀ p : ℕ, (2 : ℝ) ≤ p → 0 ≤ (1 - 1 / (p : ℝ))⁻¹ := fun p hp => by
    have : 1 / (p : ℝ) ≤ 1 / 2 := by gcongr
    have : 0 < 1 - 1 / (p : ℝ) := by linarith
    positivity
  have hone : ∀ p : ℕ, (2 : ℝ) ≤ p → 1 ≤ (1 - 1 / (p : ℝ))⁻¹ := fun p hp => by
    have h1 : 1 / (p : ℝ) ≤ 1 / 2 := by gcongr
    have h2 : 0 < 1 - 1 / (p : ℝ) := by linarith
    rw [one_le_inv₀ h2]
    have : 0 < 1 / (p : ℝ) := by positivity
    linarith
  rw [← prod_filter_mul_prod_filter_not m.primeFactors (fun p => p ≤ y)]
  -- small primes
  have hsmall : ∏ p ∈ m.primeFactors.filter (fun p => p ≤ y), (1 - 1 / (p : ℝ))⁻¹ ≤ y := by
    calc ∏ p ∈ m.primeFactors.filter (fun p => p ≤ y), (1 - 1 / (p : ℝ))⁻¹
        ≤ ∏ n ∈ Icc 2 y, (1 - 1 / (n : ℝ))⁻¹ := by
          apply prod_le_prod_of_subset_of_one_le
          · intro p hp
            rw [mem_filter] at hp
            rw [mem_Icc]
            exact ⟨(Nat.prime_of_mem_primeFactors hp.1).two_le, hp.2⟩
          · intro p hp; exact hpos p (hfac p (mem_filter.mp hp).1)
          · intro n hn _
            rw [mem_Icc] at hn
            exact hone n (by exact_mod_cast hn.1)
      _ = y := prod_Icc_div_eq y (by omega)
  -- large primes
  set D := m.primeFactors.filter (fun p => ¬ p ≤ y)
  have hDcard : D.card < y := by
    have h1 : 2 ^ D.card ≤ ∏ p ∈ D, p := by
      rw [← prod_const]
      exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        (fun p hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le)
    have h2 : ∏ p ∈ D, p ∣ m :=
      (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd m)
    have h3 := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) h2
    have := Nat.le_log_of_pow_le (by norm_num) (h1.trans h3)
    omega
  have hy0 : (0 : ℝ) < y := by positivity
  have hlarge : ∏ p ∈ D, (1 - 1 / (p : ℝ))⁻¹ ≤ exp 1 := by
    calc ∏ p ∈ D, (1 - 1 / (p : ℝ))⁻¹ ≤ ∏ p ∈ D, (1 + 1 / (y : ℝ)) := by
          apply Finset.prod_le_prod
          · intro p hp; exact hpos p (hfac p (mem_filter.mp hp).1)
          · intro p hp
            rw [mem_filter] at hp
            have hpy : (y : ℝ) + 1 ≤ p := by exact_mod_cast (show y + 1 ≤ p by omega)
            have hp1 : (0 : ℝ) < p - 1 := by linarith
            have : (1 - 1 / (p : ℝ))⁻¹ = 1 + 1 / (p - 1) := by
              have : (p : ℝ) ≠ 0 := by linarith
              field_simp
              ring
            rw [this]
            gcongr
            linarith
      _ = (1 + 1 / (y : ℝ)) ^ D.card := prod_const _
      _ ≤ (exp (1 / (y : ℝ))) ^ D.card := by
          gcongr; linarith [Real.add_one_le_exp (1 / (y : ℝ))]
      _ = exp (D.card / (y : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ exp 1 := by
          gcongr
          rw [div_le_one hy0]
          exact_mod_cast hDcard.le
  have hDpos : 0 ≤ ∏ p ∈ D, (1 - 1 / (p : ℝ))⁻¹ :=
    prod_nonneg fun p hp => hpos p (hfac p (mem_filter.mp hp).1)
  calc (∏ p ∈ m.primeFactors.filter (fun p => p ≤ y), (1 - 1 / (p : ℝ))⁻¹) *
        ∏ p ∈ D, (1 - 1 / (p : ℝ))⁻¹ ≤ y * exp 1 := by
        apply mul_le_mul hsmall hlarge hDpos hy0.le
    _ = exp 1 * (Nat.log 2 m + 1) := by rw [hy]; push_cast; ring

end WLJ.Sieve

/-
# Counting roots of `F(q) = q (s q + g) (s q + 2 g)` modulo products of primes

* `rootCount g s m = #{r < m | m ∣ F(r)}`.
* It is multiplicative on coprime moduli (Chinese remainder theorem): `rootCount_mul`.
* For a prime `p ∤ 2 g s` it equals `3`: `rootCount_prime`.
* Hence `rootCount (∏_{p ∈ B} p) = 3 ^ |B|` for a set `B` of such primes: `rootCount_prod`.
* The number of `q < M` with `m ∣ F(q)` is `M · rootCount m / m` up to an error at most
  `rootCount m`: `abs_card_dvd_sub_le`.
-/

namespace WLJ.Sieve

open Finset

/-- The polynomial `F(q) = q (s q + g) (s q + 2 g)`. -/
def F (g s q : ℕ) : ℕ := q * (s * q + g) * (s * q + 2 * g)

theorem F_modEq {g s a b m : ℕ} (h : a ≡ b [MOD m]) : F g s a ≡ F g s b [MOD m] := by
  unfold F
  have h1 : s * a + g ≡ s * b + g [MOD m] := (h.mul_left s).add_right g
  have h2 : s * a + 2 * g ≡ s * b + 2 * g [MOD m] := (h.mul_left s).add_right _
  exact (h.mul h1).mul h2

theorem dvd_F_iff_mod {g s m q : ℕ} : m ∣ F g s q ↔ m ∣ F g s (q % m) :=
  (F_modEq (Nat.mod_modEq q m).symm).dvd_iff dvd_rfl

/-- The number of roots of `F` modulo `m`. -/
def rootCount (g s m : ℕ) : ℕ := ((range m).filter (fun r => m ∣ F g s r)).card

theorem rootCount_one (g s : ℕ) : rootCount g s 1 = 1 := by
  simp [rootCount]

theorem rootCount_mul {g s m n : ℕ} (hmn : m.Coprime n) (hm : m ≠ 0) (hn : n ≠ 0) :
    rootCount g s (m * n) = rootCount g s m * rootCount g s n := by
  unfold rootCount
  rw [← card_product]
  refine card_nbij' (fun r => (r % m, r % n))
    (fun ab => (Nat.chineseRemainder hmn ab.1 ab.2 : ℕ)) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hr
    simp only [coe_product, coe_filter, mem_range, Set.mem_prod, Set.mem_ofPred_eq]
    refine ⟨⟨Nat.mod_lt _ (Nat.pos_of_ne_zero hm), ?_⟩, ⟨Nat.mod_lt _ (Nat.pos_of_ne_zero hn), ?_⟩⟩
    · exact dvd_F_iff_mod.mp (dvd_trans (dvd_mul_right m n) hr.2)
    · exact dvd_F_iff_mod.mp (dvd_trans (dvd_mul_left n m) hr.2)
  · rintro ⟨a, b⟩ hab
    simp only [coe_product, coe_filter, mem_range, Set.mem_prod, Set.mem_ofPred_eq] at hab
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
    set c := Nat.chineseRemainder hmn a b
    refine ⟨Nat.chineseRemainder_lt_mul hmn a b hm hn, ?_⟩
    apply hmn.mul_dvd_of_dvd_of_dvd
    · exact ((F_modEq c.prop.1).dvd_iff dvd_rfl).mpr hab.1.2
    · exact ((F_modEq c.prop.2).dvd_iff dvd_rfl).mpr hab.2.2
  · intro r hr
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hr
    have hu := Nat.chineseRemainder_modEq_unique hmn (Nat.mod_modEq r m).symm
      (Nat.mod_modEq r n).symm
    have hlt := Nat.chineseRemainder_lt_mul hmn (r % m) (r % n) hm hn
    exact (Nat.ModEq.eq_of_lt_of_lt hu hr.1 hlt).symm
  · rintro ⟨a, b⟩ hab
    simp only [coe_product, coe_filter, mem_range, Set.mem_prod, Set.mem_ofPred_eq] at hab
    set c := Nat.chineseRemainder hmn a b
    have h1 : (c : ℕ) % m = a % m := c.prop.1
    have h2 : (c : ℕ) % n = b % n := c.prop.2
    simp only [Prod.mk.injEq]
    exact ⟨by rw [h1, Nat.mod_eq_of_lt hab.1.1], by rw [h2, Nat.mod_eq_of_lt hab.2.1]⟩

/-- For a prime `p ∤ 2 g s`, `F` has exactly three roots modulo `p`. -/
theorem rootCount_prime {g s p : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ 2 * g * s) :
    rootCount g s p = 3 := by
  have := Fact.mk hp
  have hp2 : ¬ p ∣ 2 := fun h => hpd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
  have hpg : ¬ p ∣ g := fun h => hpd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
  have hps : ¬ p ∣ s := fun h => hpd (dvd_mul_of_dvd_right h _)
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h; apply hp2; exact_mod_cast (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
  have hg : (g : ZMod p) ≠ 0 := fun h => hpg ((ZMod.natCast_eq_zero_iff g p).mp h)
  have hs : (s : ZMod p) ≠ 0 := fun h => hps ((ZMod.natCast_eq_zero_iff s p).mp h)
  -- the three roots in `ZMod p`
  have hroots : ∀ x : ZMod p, x * (s * x + g) * (s * x + 2 * g) = 0 ↔
      x = 0 ∨ x = -(g : ZMod p) / s ∨ x = -(2 * g : ZMod p) / s := by
    intro x
    simp only [mul_eq_zero]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · right; left; rw [eq_div_iff hs]; linear_combination h
      · right; right; rw [eq_div_iff hs]; linear_combination h
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · left; right; rw [h, mul_div_cancel₀ _ hs]; ring
      · right; rw [h, mul_div_cancel₀ _ hs]; ring
  have h12 : (0 : ZMod p) ≠ -(g : ZMod p) / s := by
    intro h
    rw [eq_div_iff hs] at h
    exact hg (by linear_combination h)
  have h13 : (0 : ZMod p) ≠ -(2 * g : ZMod p) / s := by
    intro h
    rw [eq_div_iff hs] at h
    exact mul_ne_zero h2 hg (by linear_combination h)
  have h23 : -(g : ZMod p) / s ≠ -(2 * g : ZMod p) / s := by
    intro h
    rw [div_eq_div_iff hs hs] at h
    exact mul_ne_zero hg hs (by linear_combination h)
  -- transfer to `range p`
  unfold rootCount
  have hbij : ((range p).filter (fun r => p ∣ F g s r)).card =
      ((Finset.univ : Finset (ZMod p)).filter
        (fun x : ZMod p => x * ((s : ZMod p) * x + (g : ZMod p)) * ((s : ZMod p) * x + 2 * (g : ZMod p)) = 0)).card := by
    refine card_nbij' (fun r => (r : ZMod p)) (fun x => x.val) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hr
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      have := (ZMod.natCast_eq_zero_iff (F g s r) p).mpr hr.2
      simpa [F] using this
    · intro x hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
      refine ⟨ZMod.val_lt x, ?_⟩
      rw [← ZMod.natCast_eq_zero_iff]
      simpa [F, ZMod.natCast_val, ZMod.cast_id] using hx
    · intro r hr
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hr
      exact ZMod.val_natCast_of_lt hr.1
    · intro x _
      simp
  rw [hbij]
  have hset : (Finset.univ : Finset (ZMod p)).filter
      (fun x : ZMod p => x * ((s : ZMod p) * x + (g : ZMod p)) * ((s : ZMod p) * x + 2 * (g : ZMod p)) = 0) =
        {0, -(g : ZMod p) / s, -(2 * g : ZMod p) / s} := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    exact hroots x
  rw [hset, card_insert_of_notMem (by simp [h12, h13]), card_pair h23]

theorem rootCount_prod {g s : ℕ} (B : Finset ℕ)
    (hB : ∀ p ∈ B, p.Prime ∧ ¬ p ∣ 2 * g * s) :
    rootCount g s (∏ p ∈ B, p) = 3 ^ B.card := by
  induction B using Finset.induction_on with
  | empty => simp [rootCount_one]
  | insert p B hpB ih =>
    have hp := hB p (mem_insert_self p B)
    have hB' : ∀ q ∈ B, q.Prime ∧ ¬ q ∣ 2 * g * s := fun q hq => hB q (mem_insert_of_mem hq)
    rw [prod_insert hpB, card_insert_of_notMem hpB, pow_succ]
    have hcop : p.Coprime (∏ q ∈ B, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hp.1 (hB' q hq).1).mpr (fun h => hpB (h ▸ hq))
    have hprod0 : (∏ q ∈ B, q) ≠ 0 :=
      prod_ne_zero_iff.mpr fun q hq => (hB' q hq).1.ne_zero
    rw [rootCount_mul hcop hp.1.ne_zero hprod0, rootCount_prime hp.1 hp.2, ih hB', mul_comm]

/-! ### Counting in residue classes -/

theorem card_filter_dvd_eq_sum {g s m : ℕ} (hm : m ≠ 0) (M : ℕ) :
    ((range M).filter (fun q => m ∣ F g s q)).card =
      ∑ r ∈ (range m).filter (fun r => m ∣ F g s r),
        ((range M).filter (fun q => q % m = r)).card := by
  rw [card_eq_sum_card_fiberwise (f := fun q => q % m)]
  · apply sum_congr rfl
    intro r hr
    simp only [mem_filter, mem_range] at hr
    congr 1
    ext q
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, dvd_F_iff_mod.mpr (h3 ▸ hr.2)⟩, h3⟩
  · intro q hq
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hq
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
    exact ⟨Nat.mod_lt _ (Nat.pos_of_ne_zero hm), dvd_F_iff_mod.mp hq.2⟩

theorem abs_card_mod_eq_sub_le {m r : ℕ} (hm : m ≠ 0) (hr : r < m) (M : ℕ) :
    |(((range M).filter (fun q => q % m = r)).card : ℝ) - M / m| ≤ 1 := by
  have hcount := Nat.count_modEq_card M (Nat.pos_of_ne_zero hm) r
  rw [Nat.count_eq_card_filter_range] at hcount
  have heq : (range M).filter (fun q => q % m = r) = (range M).filter (· ≡ r [MOD m]) := by
    ext q; simp [Nat.ModEq, Nat.mod_eq_of_lt hr]
  rw [heq, hcount]
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hdiv : ((M / m : ℕ) : ℝ) ≤ M / m := Nat.cast_div_le
  have hdiv2 : (M : ℝ) / m < (M / m : ℕ) + 1 := by
    rw [div_lt_iff₀ hm']
    have := Nat.lt_div_mul_add (a := M) (Nat.pos_of_ne_zero hm)
    exact_mod_cast (by nlinarith [this] : M < (M / m + 1) * m)
  rw [abs_le]
  split_ifs <;> push_cast <;> constructor <;> linarith

/-- The number of `q < M` with `m ∣ F(q)` is `M · ρ(m)/m + O(ρ(m))`. -/
theorem abs_card_dvd_sub_le {g s m : ℕ} (hm : m ≠ 0) (M : ℕ) :
    |(((range M).filter (fun q => m ∣ F g s q)).card : ℝ) - M * rootCount g s m / m| ≤
      rootCount g s m := by
  rw [card_filter_dvd_eq_sum hm M]
  unfold rootCount
  set R := (range m).filter (fun r => m ∣ F g s r)
  have hR : (M : ℝ) * R.card / m = ∑ r ∈ R, ((M : ℝ) / m) := by
    rw [sum_const, nsmul_eq_mul]; ring
  push_cast
  rw [hR, ← sum_sub_distrib]
  calc |∑ r ∈ R, ((((range M).filter (fun q => q % m = r)).card : ℝ) - M / m)|
      ≤ ∑ r ∈ R, |(((range M).filter (fun q => q % m = r)).card : ℝ) - M / m| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ R, (1 : ℝ) :=
        sum_le_sum fun r hr => abs_card_mod_eq_sub_le hm (mem_range.mp (mem_filter.mp hr).1) M
    _ = R.card := by simp

end WLJ.Sieve

/-
# Brun's pure sieve for the prime triples `q, s q + g, s q + 2 g`

Main result (`tripleCountN_le`): for every `z, k, M`, writing
`P = {p < z prime | p ∤ 2 g s}`,

  #{q < M | q, sq+g, sq+2g prime}
    ≤ z + M · (∏_{p ∈ P} (1 - 3/p) + e^{-(2k+1)} · exp(3e ∑_{p ∈ P} 1/p)) + (3 (z+1))^{2k}.

Ingredients:
* the Bonferroni inequalities (truncated inclusion–exclusion at an even level is an upper bound),
* the count in residue classes from `RootCount.lean`,
* Rankin's trick for the tail of the inclusion–exclusion sum.
-/

namespace WLJ.Sieve

open Finset Real

/-! ### Combinatorial lemmas -/

/-- Bonferroni: truncated alternating binomial sums at an even level dominate `[n = 0]`. -/
theorem bonferroni (n k : ℕ) :
    (if n = 0 then (1 : ℝ) else 0) ≤ ∑ j ∈ range (2 * k + 1), (-1 : ℝ) ^ j * n.choose j := by
  rcases n with _ | n
  · rw [sum_range_succ']
    simp
  · have h := Int.alternating_sum_range_choose_eq_choose (n := n) (m := 2 * k)
    have h' : ∑ j ∈ range (2 * k + 1), (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ) =
        (n.choose (2 * k) : ℝ) := by
      have := congrArg (fun z : ℤ => (z : ℝ)) h
      push_cast at this
      rw [this, pow_mul]
      simp
    simp only [Nat.succ_ne_zero, ite_false]
    rw [h']
    positivity

/-- Grouping a sum over subsets of size `≤ m` according to the size. -/
theorem sum_powerset_filter_card_le {α : Type*} (A : Finset α) (m : ℕ) (g : ℕ → ℝ) :
    ∑ B ∈ A.powerset.filter (fun B => B.card ≤ m), g B.card =
      ∑ j ∈ range (m + 1), (A.card.choose j : ℝ) * g j := by
  rw [sum_filter, sum_powerset_apply_card (fun j => if j ≤ m then g j else 0)]
  set n := A.card
  set N := max n m
  have h1 : ∑ j ∈ range (n + 1), (n.choose j) • (if j ≤ m then g j else 0) =
      ∑ j ∈ range (N + 1), (n.choose j : ℝ) * (if j ≤ m then g j else 0) := by
    simp only [nsmul_eq_mul]
    apply sum_subset
    · intro j hj; simp only [mem_range] at hj ⊢; omega
    · intro j _ hj
      simp only [mem_range, not_lt] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  have h2 : ∑ j ∈ range (m + 1), (n.choose j : ℝ) * g j =
      ∑ j ∈ range (N + 1), (n.choose j : ℝ) * (if j ≤ m then g j else 0) := by
    have h3 : ∑ j ∈ range (m + 1), (n.choose j : ℝ) * g j =
        ∑ j ∈ range (m + 1), (n.choose j : ℝ) * (if j ≤ m then g j else 0) := by
      apply sum_congr rfl
      intro j hj
      simp only [mem_range] at hj
      rw [ite_eq_left_iff.mpr (fun h => absurd (by omega) h)]
    rw [h3]
    apply sum_subset
    · intro j hj; simp only [mem_range] at hj ⊢; omega
    · intro j _ hj
      simp only [mem_range, not_lt] at hj
      rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]; simp
  rw [h1, h2]

theorem sum_powerset_subset_eq {α : Type*} [DecidableEq α] {A P : Finset α} (hAP : A ⊆ P)
    (m : ℕ) (h : Finset α → ℝ) :
    ∑ B ∈ A.powerset.filter (fun B => B.card ≤ m), h B =
      ∑ B ∈ P.powerset.filter (fun B => B.card ≤ m), if B ⊆ A then h B else 0 := by
  rw [← sum_filter]
  congr 1
  ext B
  simp only [mem_filter, mem_powerset]
  constructor
  · rintro ⟨hBA, hc⟩; exact ⟨⟨hBA.trans hAP, hc⟩, hBA⟩
  · rintro ⟨⟨_, hc⟩, hBA⟩; exact ⟨hBA, hc⟩

/-! ### The sifted set and Bonferroni -/

/-- The integers `q < M` such that `F(q)` has no prime factor in `P`. -/
def siftSet (g s : ℕ) (P : Finset ℕ) (M : ℕ) : Finset ℕ :=
  (range M).filter (fun q => ∀ p ∈ P, ¬ p ∣ F g s q)

/-- The number of `q < M` with `(∏_{p ∈ B} p) ∣ F(q)`. -/
def mult (g s : ℕ) (B : Finset ℕ) (M : ℕ) : ℕ :=
  ((range M).filter (fun q => (∏ p ∈ B, p) ∣ F g s q)).card

theorem prod_dvd_iff {g s q : ℕ} {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) :
    (∏ p ∈ B, p) ∣ F g s q ↔ ∀ p ∈ B, p ∣ F g s q := by
  constructor
  · intro h p hp; exact (dvd_prod_of_mem _ hp).trans h
  · intro h; exact Finset.prod_primes_dvd _ (fun p hp => (hB p hp).prime) h

theorem card_siftSet_le (g s : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (k M : ℕ) :
    ((siftSet g s P M).card : ℝ) ≤
      ∑ B ∈ P.powerset.filter (fun B => B.card ≤ 2 * k), (-1 : ℝ) ^ B.card * mult g s B M := by
  classical
  set A : ℕ → Finset ℕ := fun q => P.filter (fun p => p ∣ F g s q) with hA
  have hAP : ∀ q, A q ⊆ P := fun q => filter_subset _ _
  calc ((siftSet g s P M).card : ℝ)
      = ∑ q ∈ range M, (if (A q).card = 0 then (1 : ℝ) else 0) := by
        unfold siftSet
        rw [natCast_card_filter]
        apply sum_congr rfl
        intro q _
        congr 1
        simp only [A, card_eq_zero, filter_eq_empty_iff]
    _ ≤ ∑ q ∈ range M, ∑ j ∈ range (2 * k + 1), (-1 : ℝ) ^ j * ((A q).card.choose j) :=
        sum_le_sum fun q _ => bonferroni _ _
    _ = ∑ q ∈ range M, ∑ B ∈ P.powerset.filter (fun B => B.card ≤ 2 * k),
          (if B ⊆ A q then (-1 : ℝ) ^ B.card else 0) := by
        apply sum_congr rfl
        intro q _
        rw [← sum_powerset_subset_eq (hAP q) (2 * k) (fun B => (-1 : ℝ) ^ B.card),
          sum_powerset_filter_card_le (A q) (2 * k) (fun j => (-1 : ℝ) ^ j)]
        apply sum_congr rfl; intro j _; ring
    _ = ∑ B ∈ P.powerset.filter (fun B => B.card ≤ 2 * k),
          ∑ q ∈ range M, (if B ⊆ A q then (-1 : ℝ) ^ B.card else 0) := sum_comm
    _ = ∑ B ∈ P.powerset.filter (fun B => B.card ≤ 2 * k), (-1 : ℝ) ^ B.card * mult g s B M := by
        apply sum_congr rfl
        intro B hB
        simp only [mem_filter, mem_powerset] at hB
        have hBp : ∀ p ∈ B, p.Prime := fun p hp => hP p (hB.1 hp)
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
        congr 2
        unfold mult
        congr 1
        ext q
        simp only [mem_filter, mem_range, A, prod_dvd_iff hBp]
        constructor
        · rintro ⟨hq, hsub⟩; exact ⟨hq, fun p hp => (mem_filter.mp (hsub hp)).2⟩
        · rintro ⟨hq, hdiv⟩; exact ⟨hq, fun p hp => mem_filter.mpr ⟨hB.1 hp, hdiv p hp⟩⟩

/-! ### Main term and Rankin's trick -/

theorem prod_one_sub_eq (P : Finset ℕ) (f : ℕ → ℝ) :
    ∏ p ∈ P, (1 - f p) = ∑ B ∈ P.powerset, (-1 : ℝ) ^ B.card * ∏ p ∈ B, f p := by
  have := prod_one_add (f := fun p => -f p) P
  simp only [← sub_eq_add_neg] at this
  rw [this]
  apply sum_congr rfl
  intro B _
  rw [prod_neg]

theorem truncated_le (P : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) (k : ℕ) :
    ∑ B ∈ P.powerset.filter (fun B => B.card ≤ 2 * k), (-1 : ℝ) ^ B.card * ∏ p ∈ B, f p ≤
      ∏ p ∈ P, (1 - f p) + exp (-(2 * k + 1 : ℝ)) * exp (exp 1 * ∑ p ∈ P, f p) := by
  have hfull := prod_one_sub_eq P f
  rw [← sum_filter_add_sum_filter_not P.powerset (fun B => B.card ≤ 2 * k)] at hfull
  set R := P.powerset.filter (fun B => ¬ B.card ≤ 2 * k)
  have hrest : |∑ B ∈ R, (-1 : ℝ) ^ B.card * ∏ p ∈ B, f p| ≤
      exp (-(2 * k + 1 : ℝ)) * exp (exp 1 * ∑ p ∈ P, f p) := by
    calc |∑ B ∈ R, (-1 : ℝ) ^ B.card * ∏ p ∈ B, f p|
        ≤ ∑ B ∈ R, |(-1 : ℝ) ^ B.card * ∏ p ∈ B, f p| := abs_sum_le_sum_abs _ _
      _ = ∑ B ∈ R, ∏ p ∈ B, f p := by
          apply sum_congr rfl; intro B _
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (prod_nonneg fun p _ => hf p)]
      _ ≤ ∑ B ∈ R, exp (B.card - (2 * k + 1 : ℝ)) * ∏ p ∈ B, f p := by
          apply sum_le_sum
          intro B hB
          simp only [R, mem_filter, not_le] at hB
          have : (1 : ℝ) ≤ exp (B.card - (2 * k + 1 : ℝ)) := by
            rw [Real.one_le_exp_iff]
            have : (2 * k + 1 : ℝ) ≤ B.card := by exact_mod_cast hB.2
            linarith
          have h0 : 0 ≤ ∏ p ∈ B, f p := prod_nonneg fun p _ => hf p
          nlinarith
      _ ≤ ∑ B ∈ P.powerset, exp (B.card - (2 * k + 1 : ℝ)) * ∏ p ∈ B, f p := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          intro B _ _; exact mul_nonneg (exp_pos _).le (prod_nonneg fun p _ => hf p)
      _ = exp (-(2 * k + 1 : ℝ)) * ∑ B ∈ P.powerset, ∏ p ∈ B, (exp 1 * f p) := by
          rw [mul_sum]
          apply sum_congr rfl; intro B _
          rw [prod_mul_distrib, prod_const, ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
          ring_nf
      _ = exp (-(2 * k + 1 : ℝ)) * ∏ p ∈ P, (1 + exp 1 * f p) := by rw [prod_one_add]
      _ ≤ exp (-(2 * k + 1 : ℝ)) * exp (∑ p ∈ P, exp 1 * f p) := by
          gcongr
          exact Real.prod_one_add_le_exp_sum P (fun p => mul_nonneg (exp_pos 1).le (hf p))
      _ = exp (-(2 * k + 1 : ℝ)) * exp (exp 1 * ∑ p ∈ P, f p) := by rw [mul_sum]
  have := (abs_le.mp hrest).1
  linarith

/-! ### The error term -/

theorem sum_three_pow_le (P : Finset ℕ) (m : ℕ) :
    ∑ B ∈ P.powerset.filter (fun B => B.card ≤ m), (3 : ℝ) ^ B.card ≤ (3 * (P.card + 1)) ^ m := by
  rw [sum_powerset_filter_card_le P m (fun j => (3 : ℝ) ^ j)]
  set n := P.card
  calc ∑ j ∈ range (m + 1), (n.choose j : ℝ) * 3 ^ j
      ≤ ∑ j ∈ range (m + 1), (m.choose j : ℝ) * (3 * n) ^ j * 1 ^ (m - j) := by
        apply sum_le_sum
        intro j hj
        simp only [mem_range] at hj
        have h1 : (n.choose j : ℝ) ≤ n ^ j := by exact_mod_cast Nat.choose_le_pow n j
        have h2 : (1 : ℝ) ≤ m.choose j := by exact_mod_cast Nat.choose_pos (by omega)
        rw [one_pow, mul_one, mul_pow]
        have h3 : (0 : ℝ) ≤ 3 ^ j := by positivity
        have h4 : (0 : ℝ) ≤ (n : ℝ) ^ j := by positivity
        have h5 : (n.choose j : ℝ) ≤ m.choose j * n ^ j := h1.trans (le_mul_of_one_le_left h4 h2)
        calc (n.choose j : ℝ) * 3 ^ j ≤ (m.choose j * n ^ j) * 3 ^ j :=
              mul_le_mul_of_nonneg_right h5 h3
          _ = m.choose j * (3 ^ j * n ^ j) := by ring
    _ = (3 * n + 1) ^ m := by rw [add_pow]; apply sum_congr rfl; intro j _; ring
    _ ≤ (3 * (n + 1)) ^ m := by gcongr; linarith

/-! ### Brun's sieve -/

theorem card_siftSet_le_brun (g s : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ ¬ p ∣ 2 * g * s)
    (k M : ℕ) :
    ((siftSet g s P M).card : ℝ) ≤
      M * (∏ p ∈ P, (1 - 3 / (p : ℝ)) +
        exp (-(2 * k + 1 : ℝ)) * exp (exp 1 * ∑ p ∈ P, 3 / (p : ℝ))) +
      (3 * (P.card + 1)) ^ (2 * k) := by
  set 𝓑 := P.powerset.filter (fun B => B.card ≤ 2 * k)
  have hB : ∀ B ∈ 𝓑, (-1 : ℝ) ^ B.card * mult g s B M ≤
      M * ((-1 : ℝ) ^ B.card * ∏ p ∈ B, (3 / (p : ℝ))) + 3 ^ B.card := by
    intro B hB
    simp only [𝓑, mem_filter, mem_powerset] at hB
    have hBp : ∀ p ∈ B, p.Prime ∧ ¬ p ∣ 2 * g * s := fun p hp => hP p (hB.1 hp)
    have hprod0 : (∏ p ∈ B, p) ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hBp p hp).1.ne_zero
    have hest := abs_card_dvd_sub_le (g := g) (s := s) hprod0 M
    rw [rootCount_prod B hBp] at hest
    have hmain : (M : ℝ) * ((3 ^ B.card : ℕ) : ℝ) / ((∏ p ∈ B, p : ℕ) : ℝ) =
        M * ∏ p ∈ B, (3 / (p : ℝ)) := by
      rw [prod_div_distrib, prod_const]; push_cast; ring
    rw [hmain] at hest
    unfold mult
    push_cast at hest ⊢
    have hsign : (-1 : ℝ) ^ B.card = 1 ∨ (-1 : ℝ) ^ B.card = -1 := neg_one_pow_eq_or ℝ _
    rw [abs_le] at hest
    obtain ⟨hl, hr⟩ := hest
    rcases hsign with h | h <;> rw [h] <;> linarith
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  calc ((siftSet g s P M).card : ℝ)
      ≤ ∑ B ∈ 𝓑, (-1 : ℝ) ^ B.card * mult g s B M :=
        card_siftSet_le g s P (fun p hp => (hP p hp).1) k M
    _ ≤ ∑ B ∈ 𝓑, (M * ((-1 : ℝ) ^ B.card * ∏ p ∈ B, (3 / (p : ℝ))) + 3 ^ B.card) :=
        sum_le_sum hB
    _ = M * ∑ B ∈ 𝓑, (-1 : ℝ) ^ B.card * ∏ p ∈ B, (3 / (p : ℝ)) +
          ∑ B ∈ 𝓑, (3 : ℝ) ^ B.card := by rw [sum_add_distrib, mul_sum]
    _ ≤ M * (∏ p ∈ P, (1 - 3 / (p : ℝ)) +
          exp (-(2 * k + 1 : ℝ)) * exp (exp 1 * ∑ p ∈ P, 3 / (p : ℝ))) +
        (3 * (P.card + 1)) ^ (2 * k) := by
        gcongr
        · exact truncated_le P (fun p => 3 / (p : ℝ)) (fun p => by positivity) k
        · exact sum_three_pow_le P (2 * k)

/-! ### From the sifted set to prime triples -/

/-- `{q < M | q, s q + g, s q + 2 g all prime}`. -/
def tripleSetN (g s M : ℕ) : Finset ℕ :=
  (range M).filter (fun q => q.Prime ∧ (s * q + g).Prime ∧ (s * q + 2 * g).Prime)

/-- The sieving primes: `p < z`, `p ∤ 2 g s`. -/
def sievePrimes (g s z : ℕ) : Finset ℕ := z.primesBelow.filter (fun p => ¬ p ∣ 2 * g * s)

theorem sievePrimes_spec {g s z : ℕ} : ∀ p ∈ sievePrimes g s z, p.Prime ∧ ¬ p ∣ 2 * g * s := by
  intro p hp
  simp only [sievePrimes, mem_filter, Nat.mem_primesBelow] at hp
  exact ⟨hp.1.2, hp.2⟩

theorem card_sievePrimes_le (g s z : ℕ) : (sievePrimes g s z).card ≤ z := by
  calc (sievePrimes g s z).card ≤ z.primesBelow.card := card_filter_le _ _
    _ ≤ (range z).card := card_le_card (filter_subset _ _)
    _ = z := card_range z

theorem card_tripleSetN_le_sift {g s : ℕ} (hs : 1 ≤ s) (z M : ℕ) :
    (tripleSetN g s M).card ≤ z + (siftSet g s (sievePrimes g s z) M).card := by
  classical
  have hsub : tripleSetN g s M ⊆ range z ∪ siftSet g s (sievePrimes g s z) M := by
    intro q hq
    simp only [tripleSetN, mem_filter, mem_range] at hq
    obtain ⟨hqM, hq1, hq2, hq3⟩ := hq
    rw [mem_union]
    by_cases hqz : q < z
    · exact Or.inl (mem_range.mpr hqz)
    right
    simp only [siftSet, mem_filter, mem_range]
    refine ⟨hqM, fun p hp hdvd => ?_⟩
    have hpP := sievePrimes_spec p hp
    simp only [sievePrimes, mem_filter, Nat.mem_primesBelow] at hp
    have hpz := hp.1.1
    have hge : ∀ r : ℕ, r.Prime → q ≤ r → p ∣ r → False := fun r hr hqr hpr => by
      have := (Nat.prime_dvd_prime_iff_eq hpP.1 hr).mp hpr
      omega
    unfold F at hdvd
    rcases (Nat.Prime.dvd_mul hpP.1).mp hdvd with h | h
    · rcases (Nat.Prime.dvd_mul hpP.1).mp h with h' | h'
      · exact hge q hq1 le_rfl h'
      · exact hge _ hq2 (by nlinarith) h'
    · exact hge _ hq3 (by nlinarith) h
  calc (tripleSetN g s M).card ≤ (range z ∪ siftSet g s (sievePrimes g s z) M).card :=
        card_le_card hsub
    _ ≤ (range z).card + (siftSet g s (sievePrimes g s z) M).card := card_union_le _ _
    _ = z + (siftSet g s (sievePrimes g s z) M).card := by rw [card_range]

/-- **Brun's sieve bound for prime triples.** -/
theorem card_tripleSetN_le {g s : ℕ} (hs : 1 ≤ s) (z k M : ℕ) :
    ((tripleSetN g s M).card : ℝ) ≤
      z + M * (∏ p ∈ sievePrimes g s z, (1 - 3 / (p : ℝ)) +
        exp (-(2 * k + 1 : ℝ)) * exp (3 * exp 1 * ∑ p ∈ sievePrimes g s z, 1 / (p : ℝ))) +
      (3 * (z + 1)) ^ (2 * k) := by
  have h1 : ((tripleSetN g s M).card : ℝ) ≤ z + (siftSet g s (sievePrimes g s z) M).card := by
    exact_mod_cast card_tripleSetN_le_sift hs z M
  have h2 := card_siftSet_le_brun g s (sievePrimes g s z) sievePrimes_spec k M
  have h3 : ((sievePrimes g s z).card : ℝ) ≤ z := by exact_mod_cast card_sievePrimes_le g s z
  have h4 : (3 * ((sievePrimes g s z).card + 1 : ℝ)) ^ (2 * k) ≤ (3 * (z + 1)) ^ (2 * k) := by
    gcongr
  have h5 : exp 1 * ∑ p ∈ sievePrimes g s z, 3 / (p : ℝ) =
      3 * exp 1 * ∑ p ∈ sievePrimes g s z, 1 / (p : ℝ) := by
    rw [mul_sum, mul_sum]; apply sum_congr rfl; intro p _; ring
  rw [h5] at h2
  linarith

end WLJ.Sieve

/-
# Proof of `TripleSieveBound`

We combine Brun's sieve (`Brun.lean`) with the prime estimates (`PrimeSums.lean`) and choose

  k = ⌈(a + 3)(3 + log log X)⌉,  z = ⌊exp(log X / (4k))⌋,   where a = 3 e cM,

to obtain, for all `g, s ≥ 1` and `X ≥ 16`,

  #{q ≤ X | q, sq+g, sq+2g prime} ≤ C · X · log(gs+2)³ · (log log X)³ / (log X)³.
-/

namespace WLJ.Sieve

open Finset Real Filter Asymptotics

/-! ### Bounds for the sieving primes -/

theorem natLog_mul_log_two_le {n : ℕ} (hn : n ≠ 0) : (Nat.log 2 n : ℝ) * log 2 ≤ log n := by
  have h : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn
  push_cast at h
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) h

theorem one_le_log_three : 1 ≤ log 3 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

theorem local_factor_le {g s : ℕ} (hg : 1 ≤ g) (hs : 1 ≤ s) :
    ∏ p ∈ (2 * g * s).primeFactors, (1 - 1 / (p : ℝ))⁻¹ ≤ 4 * exp 1 * log (g * s + 2) := by
  have hm : 2 * g * s ≠ 0 := by positivity
  refine (prod_primeFactors_inv_le hm).trans ?_
  have hgs : (1 : ℝ) ≤ g * s := by
    have : (1 : ℝ) ≤ g := by exact_mod_cast hg
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    nlinarith
  have hlg : 1 ≤ log ((g : ℝ) * s + 2) :=
    one_le_log_three.trans (Real.log_le_log (by norm_num) (by linarith))
  have hnl := natLog_mul_log_two_le hm
  have hl2 := Real.log_two_gt_d9
  have hlog : log ((2 * g * s : ℕ) : ℝ) ≤ log 2 + log ((g : ℝ) * s + 2) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    apply Real.log_le_log (by positivity)
    push_cast; nlinarith
  have hN : (Nat.log 2 (2 * g * s) : ℝ) ≤ 1 + 2 * log ((g : ℝ) * s + 2) := by
    have h1 : (Nat.log 2 (2 * g * s) : ℝ) * log 2 ≤ log 2 + log ((g : ℝ) * s + 2) :=
      hnl.trans hlog
    have h0 : (0 : ℝ) ≤ Nat.log 2 (2 * g * s) := Nat.cast_nonneg _
    nlinarith
  have he := (exp_pos 1).le
  calc exp 1 * ((Nat.log 2 (2 * g * s) : ℕ) + 1 : ℝ) ≤ exp 1 * (4 * log ((g : ℝ) * s + 2)) := by
        gcongr; linarith
    _ = 4 * exp 1 * log (g * s + 2) := by ring

theorem prod_sievePrimes_le {g s z : ℕ} (hg : 1 ≤ g) (hs : 1 ≤ s) (hz : 2 ≤ z) :
    ∏ p ∈ sievePrimes g s z, (1 - 3 / (p : ℝ)) ≤ (4 * exp 1 * log (g * s + 2) / log z) ^ 3 := by
  classical
  set P' := sievePrimes g s z
  set D := z.primesBelow.filter (fun p => p ∣ 2 * g * s)
  have hP'3 : ∀ p ∈ P', (3 : ℝ) ≤ p := by
    intro p hp
    obtain ⟨hpp, hpd⟩ := sievePrimes_spec p hp
    have : p ≠ 2 := by
      rintro rfl; exact hpd (dvd_mul_of_dvd_left (dvd_mul_right 2 g) s)
    have := hpp.two_le
    exact_mod_cast (show 3 ≤ p by omega)
  have hfac_pos : ∀ p ∈ z.primesBelow, 0 < 1 - 1 / (p : ℝ) := by
    intro p hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := by gcongr
    linarith
  -- step 1: `1 - 3/p ≤ (1 - 1/p)^3`
  have h1 : ∏ p ∈ P', (1 - 3 / (p : ℝ)) ≤ (∏ p ∈ P', (1 - 1 / (p : ℝ))) ^ 3 := by
    rw [← prod_pow]
    apply Finset.prod_le_prod
    · intro p hp
      have := hP'3 p hp
      rw [sub_nonneg, div_le_one (by linarith)]; exact this
    · intro p hp
      have := hP'3 p hp
      have hp0 : (0 : ℝ) < p := by linarith
      have : (1 - 1 / (p : ℝ)) ^ 3 - (1 - 3 / p) = (3 * p - 1) / p ^ 3 := by
        field_simp; ring
      have : 0 ≤ (3 * (p : ℝ) - 1) / p ^ 3 := div_nonneg (by linarith) (by positivity)
      linarith
  -- step 2: split off the primes dividing `2 g s`
  have hsplit := prod_filter_mul_prod_filter_not z.primesBelow (fun p => p ∣ 2 * g * s)
    (fun p => 1 - 1 / (p : ℝ))
  have hDpos : 0 < ∏ p ∈ D, (1 - 1 / (p : ℝ)) :=
    prod_pos fun p hp => hfac_pos p (mem_filter.mp hp).1
  have hP'pos : 0 ≤ ∏ p ∈ P', (1 - 1 / (p : ℝ)) :=
    prod_nonneg fun p hp => (hfac_pos p (mem_filter.mp hp).1).le
  have hDinv : (∏ p ∈ D, (1 - 1 / (p : ℝ)))⁻¹ ≤ 4 * exp 1 * log (g * s + 2) := by
    rw [← prod_inv_distrib]
    refine le_trans ?_ (local_factor_le hg hs)
    apply prod_le_prod_of_subset_of_one_le
    · intro p hp
      simp only [D, mem_filter, Nat.mem_primesBelow] at hp
      rw [Nat.mem_primeFactors]
      exact ⟨hp.1.2, hp.2, by positivity⟩
    · intro p hp; exact (inv_pos.mpr (hfac_pos p (mem_filter.mp hp).1)).le
    · intro p hp _
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have h1 : 1 / (p : ℝ) ≤ 1 / 2 := by gcongr
      have h2 : 0 < 1 - 1 / (p : ℝ) := by linarith
      rw [one_le_inv₀ h2]
      have : 0 < 1 / (p : ℝ) := by positivity
      linarith
  have hall := prod_one_sub_inv_le hz
  have hlogz : 0 < log z := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have h2 : ∏ p ∈ P', (1 - 1 / (p : ℝ)) ≤ 4 * exp 1 * log (g * s + 2) / log z := by
    have heq : ∏ p ∈ P', (1 - 1 / (p : ℝ)) =
        (∏ p ∈ z.primesBelow, (1 - 1 / (p : ℝ))) * (∏ p ∈ D, (1 - 1 / (p : ℝ)))⁻¹ := by
      rw [← hsplit]
      have hD0 : (∏ p ∈ D, (1 - 1 / (p : ℝ))) ≠ 0 := hDpos.ne'
      field_simp
      rw [mul_comm]
      rfl
    rw [heq]
    calc (∏ p ∈ z.primesBelow, (1 - 1 / (p : ℝ))) * (∏ p ∈ D, (1 - 1 / (p : ℝ)))⁻¹
        ≤ (1 / log z) * (4 * exp 1 * log (g * s + 2)) := by
          apply mul_le_mul hall hDinv (inv_pos.mpr hDpos).le (by positivity)
      _ = 4 * exp 1 * log (g * s + 2) / log z := by ring
  calc ∏ p ∈ P', (1 - 3 / (p : ℝ)) ≤ (∏ p ∈ P', (1 - 1 / (p : ℝ))) ^ 3 := h1
    _ ≤ (4 * exp 1 * log (g * s + 2) / log z) ^ 3 := by gcongr

theorem sum_sievePrimes_le (g s z : ℕ) :
    ∑ p ∈ sievePrimes g s z, (1 / (p : ℝ)) ≤ cM * (1 + log (Nat.log 2 z + 1)) :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
    (sum_primesBelow_inv_le z)

theorem prod_sievePrimes_nonneg (g s z : ℕ) : 0 ≤ ∏ p ∈ sievePrimes g s z, (1 - 3 / (p : ℝ)) := by
  apply prod_nonneg
  intro p hp
  obtain ⟨hpp, hpd⟩ := sievePrimes_spec p hp
  have : p ≠ 2 := by rintro rfl; exact hpd (dvd_mul_of_dvd_left (dvd_mul_right 2 g) s)
  have := hpp.two_le
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  rw [sub_nonneg, div_le_one (by linarith)]; exact h3

/-- The constant `a = 3 e cM` governing the size of the sieve tail. -/
noncomputable def aConst : ℝ := 3 * exp 1 * cM

theorem aConst_pos : 0 < aConst := by unfold aConst; have := cM_pos; positivity

/-- Brun's bound with all prime sums estimated. -/
theorem card_tripleSet_le_param {g s : ℕ} (hg : 1 ≤ g) (hs : 1 ≤ s) {X : ℝ} (hX : 1 ≤ X)
    (z k : ℕ) (hz : 2 ≤ z) :
    ((tripleSet g s X).card : ℝ) ≤
      z + 2 * X * ((4 * exp 1 * log (g * s + 2) / log z) ^ 3 +
        exp (-(2 * k + 1 : ℝ)) * exp (aConst * (1 + log (Nat.log 2 z + 1)))) +
      (3 * (z + 1)) ^ (2 * k) := by
  have h := card_tripleSetN_le (g := g) hs z k (⌊X⌋₊ + 1)
  have hT : tripleSet g s X = tripleSetN g s (⌊X⌋₊ + 1) := rfl
  rw [hT]
  have hM : ((⌊X⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * X := by
    push_cast; have := Nat.floor_le (show 0 ≤ X by linarith); linarith
  have hB0 : 0 ≤ ∏ p ∈ sievePrimes g s z, (1 - 3 / (p : ℝ)) +
      exp (-(2 * k + 1 : ℝ)) * exp (3 * exp 1 * ∑ p ∈ sievePrimes g s z, 1 / (p : ℝ)) :=
    add_nonneg (prod_sievePrimes_nonneg g s z) (by positivity)
  have hB : ∏ p ∈ sievePrimes g s z, (1 - 3 / (p : ℝ)) +
      exp (-(2 * k + 1 : ℝ)) * exp (3 * exp 1 * ∑ p ∈ sievePrimes g s z, 1 / (p : ℝ)) ≤
      (4 * exp 1 * log (g * s + 2) / log z) ^ 3 +
        exp (-(2 * k + 1 : ℝ)) * exp (aConst * (1 + log (Nat.log 2 z + 1))) := by
    have hexp : 3 * exp 1 * ∑ p ∈ sievePrimes g s z, 1 / (p : ℝ) ≤
        aConst * (1 + log (Nat.log 2 z + 1)) := by
      rw [aConst, mul_assoc (3 * exp 1) cM]
      exact mul_le_mul_of_nonneg_left (sum_sievePrimes_le g s z) (by positivity)
    exact add_le_add (prod_sievePrimes_le hg hs hz)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (exp_pos _).le)
  have := mul_le_mul hM hB hB0 (by linarith)
  linarith

/-! ### Choice of parameters and asymptotics -/

theorem exp_three_log {L : ℝ} (h : 0 < L) : exp (3 * log L) = L ^ 3 := by
  rw [show (3 : ℝ) * log L = log (L ^ 3) by rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]

/-- The constant `K` with `k ≤ K log log X`. -/
noncomputable def KConst : ℝ := 4 * aConst + 13

theorem KConst_pos : 0 < KConst := by unfold KConst; have := aConst_pos; positivity

theorem eventually_mul_log_le (c : ℝ) : ∀ᶠ L : ℝ in atTop, c * log L ≤ L := by
  have h := isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / (|c| + 1) by positivity)
  filter_upwards [h, eventually_ge_atTop 1] with L hL hL1
  have hl : 0 ≤ log L := Real.log_nonneg hL1
  rw [Real.norm_of_nonneg hl, id, Real.norm_of_nonneg (by linarith)] at hL
  have hc := abs_nonneg c
  calc c * log L ≤ |c| * log L := mul_le_mul_of_nonneg_right (le_abs_self c) hl
    _ ≤ (|c| + 1) * log L := by nlinarith
    _ ≤ (|c| + 1) * (1 / (|c| + 1) * L) := by gcongr
    _ = L := by field_simp

/-- The four conditions on `L = log X` used in the final estimate. -/
def GoodL (L : ℝ) : Prop :=
  exp 1 ≤ L ∧ 8 * KConst * log L ≤ L ∧ 4 * log L ≤ L ∧ (4 * KConst * log 6 + 6) * log L ≤ L

theorem eventually_goodL : ∀ᶠ L : ℝ in atTop, GoodL L := by
  filter_upwards [eventually_ge_atTop (exp 1), eventually_mul_log_le (8 * KConst),
    eventually_mul_log_le 4, eventually_mul_log_le (4 * KConst * log 6 + 6)] with L h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

theorem log_three_lt_two : log 3 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have := Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)
  linarith

/-- The tail of the sieve is at most `L⁻³`. -/
theorem tail_le {L : ℝ} {k z : ℕ} (hLpos : 0 < L) (hlogL : 1 ≤ log L)
    (hk_lo : (aConst + 3) * (3 + log L) ≤ k) (hz0 : z ≠ 0) (hzL : log (z : ℝ) ≤ L) :
    exp (-(2 * k + 1 : ℝ)) * exp (aConst * (1 + log (Nat.log 2 z + 1))) ≤ 1 / L ^ 3 := by
  have ha := aConst_pos
  have hnl : (Nat.log 2 z : ℝ) + 1 ≤ 3 * L := by
    have h1 := natLog_mul_log_two_le hz0
    have := Real.log_two_gt_d9
    have h0 : (0 : ℝ) ≤ Nat.log 2 z := Nat.cast_nonneg _
    have hL1 : 1 ≤ L := by
      by_contra h
      push Not at h
      have : log L ≤ 0 := Real.log_nonpos hLpos.le h.le
      linarith
    nlinarith
  have hlog3 : log ((Nat.log 2 z : ℝ) + 1) ≤ 2 + log L := by
    calc log ((Nat.log 2 z : ℝ) + 1) ≤ log (3 * L) := Real.log_le_log (by positivity) hnl
      _ = log 3 + log L := Real.log_mul (by norm_num) hLpos.ne'
      _ ≤ 2 + log L := by linarith [log_three_lt_two]
  have hexp : -(2 * k + 1 : ℝ) + aConst * (1 + log (Nat.log 2 z + 1)) ≤ -(3 * log L) := by
    have : aConst * (1 + log ((Nat.log 2 z : ℝ) + 1)) ≤ aConst * (3 + log L) :=
      mul_le_mul_of_nonneg_left (by linarith) ha.le
    nlinarith
  rw [← Real.exp_add]
  calc exp (-(2 * k + 1 : ℝ) + aConst * (1 + log (Nat.log 2 z + 1)))
      ≤ exp (-(3 * log L)) := Real.exp_le_exp.mpr hexp
    _ = 1 / L ^ 3 := by rw [Real.exp_neg, exp_three_log hLpos, one_div]

/-- The error term `(3(z+1))^{2k}` is at most `e^L / L³`. -/
theorem error_le {L y : ℝ} {k z : ℕ} (hLpos : 0 < L) (hk_hi : (k : ℝ) ≤ KConst * log L)
    (hky : 2 * (k : ℝ) * y = L / 2) (hz : (z : ℝ) ≤ exp y) (hy1 : 1 ≤ exp y)
    (hL4 : (4 * KConst * log 6 + 6) * log L ≤ L) :
    (3 * ((z : ℝ) + 1)) ^ (2 * k) * L ^ 3 ≤ exp L := by
  have hl6 : 0 < log 6 := Real.log_pos (by norm_num)
  have hpow : (3 * ((z : ℝ) + 1)) ^ (2 * k) ≤ (6 * exp y) ^ (2 * k) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h6 : (6 * exp y) ^ (2 * k) = exp (2 * k * log 6 + L / 2) := by
    rw [Real.exp_add, ← hky, mul_pow]
    congr 1
    · rw [← Real.exp_log (show (0 : ℝ) < 6 by norm_num), ← Real.exp_nat_mul,
        Real.exp_log (show (0 : ℝ) < 6 by norm_num)]
      push_cast; ring_nf
    · rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have hk : 2 * k * log 6 ≤ 2 * (KConst * log L) * log 6 := by gcongr
  calc (3 * ((z : ℝ) + 1)) ^ (2 * k) * L ^ 3
      ≤ exp (2 * k * log 6 + L / 2) * exp (3 * log L) := by
        rw [← h6, exp_three_log hLpos]; gcongr
    _ = exp (2 * k * log 6 + L / 2 + 3 * log L) := by rw [← Real.exp_add]
    _ ≤ exp L := by
        apply Real.exp_le_exp.mpr
        nlinarith

/-- The main term. -/
theorem mainTerm_le {L y lg : ℝ} {k z : ℕ} (hLpos : 0 < L) (hlg : 0 ≤ lg)
    (hk_hi : (k : ℝ) ≤ KConst * log L) (hyk : y * (4 * k) = L)
    (hlogz : y / 2 ≤ log (z : ℝ)) (hlogz_pos : 0 < log (z : ℝ)) :
    (4 * exp 1 * lg / log z) ^ 3 ≤ (32 * exp 1 * KConst) ^ 3 * lg ^ 3 * log L ^ 3 / L ^ 3 := by
  have hK := KConst_pos
  have : 4 * exp 1 * lg / log z ≤ 32 * exp 1 * KConst * lg * log L / L := by
    rw [div_le_div_iff₀ hlogz_pos hLpos]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1 : L ≤ 8 * k * log z := by nlinarith
    have h2 : 0 ≤ 4 * exp 1 * lg := by positivity
    calc 4 * exp 1 * lg * L ≤ 4 * exp 1 * lg * (8 * k * log z) :=
          mul_le_mul_of_nonneg_left h1 h2
      _ ≤ 4 * exp 1 * lg * (8 * (KConst * log L) * log z) := by gcongr
      _ = 32 * exp 1 * KConst * lg * log L * log z := by ring
  calc (4 * exp 1 * lg / log z) ^ 3 ≤ (32 * exp 1 * KConst * lg * log L / L) ^ 3 := by
        gcongr
    _ = (32 * exp 1 * KConst) ^ 3 * lg ^ 3 * log L ^ 3 / L ^ 3 := by ring

set_option maxHeartbeats 1000000 in
theorem card_tripleSet_le_large {g s : ℕ} (hg : 1 ≤ g) (hs : 1 ≤ s) {X : ℝ} (hX : 1 ≤ X)
    (hL : GoodL (log X)) :
    ((tripleSet g s X).card : ℝ) ≤
      (4 + 2 * (32 * exp 1 * KConst) ^ 3) * X * log (g * s + 2) ^ 3 * log (log X) ^ 3 /
        log X ^ 3 := by
  obtain ⟨hL1, hL2, hL3, hL4⟩ := hL
  have hX0 : 0 < X := by linarith
  have he := Real.exp_one_gt_d9
  have hLpos : 0 < log X := by linarith
  have hexpL : exp (log X) = X := Real.exp_log hX0
  have hlogL : 1 ≤ log (log X) := by rw [Real.le_log_iff_exp_le hLpos]; exact hL1
  have ha := aConst_pos
  have hK := KConst_pos
  -- the parameter `k`
  obtain ⟨k, hk_lo, hk_hi⟩ : ∃ k : ℕ, (aConst + 3) * (3 + log (log X)) ≤ k ∧
      (k : ℝ) ≤ KConst * log (log X) := by
    refine ⟨⌈(aConst + 3) * (3 + log (log X))⌉₊, Nat.le_ceil _, ?_⟩
    have := Nat.ceil_lt_add_one (show 0 ≤ (aConst + 3) * (3 + log (log X)) by positivity)
    have h1 : (3 * aConst + 10) * 1 ≤ (3 * aConst + 10) * log (log X) :=
      mul_le_mul_of_nonneg_left hlogL (by linarith)
    rw [KConst]; nlinarith
  have hk1 : (1 : ℝ) ≤ k := by nlinarith
  have hk0 : (0 : ℝ) < k := by linarith
  -- the parameter `z`
  obtain ⟨y, hyk⟩ : ∃ y : ℝ, y * (4 * k) = log X := ⟨log X / (4 * k), by field_simp⟩
  have hy2 : 2 ≤ y := by nlinarith
  have hyL : y ≤ log X / 4 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]; nlinarith
  have hexpy : 2 * 2 ≤ exp y := by
    have h1 : exp 2 ≤ exp y := Real.exp_le_exp.mpr hy2
    have h2 : exp 2 = exp 1 * exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  obtain ⟨z, hz_le, hz_ge⟩ : ∃ z : ℕ, (z : ℝ) ≤ exp y ∧ exp y - 1 < z :=
    ⟨⌊exp y⌋₊, Nat.floor_le (exp_pos y).le, by have := Nat.lt_floor_add_one (exp y); linarith⟩
  have hz2' : (2 : ℝ) ≤ z := by linarith
  have hz2 : 2 ≤ z := by exact_mod_cast hz2'
  have hlogz : y / 2 ≤ log (z : ℝ) := by
    have h1 : exp y / 2 ≤ z := by linarith
    have h2 : log (exp y / 2) ≤ log z := Real.log_le_log (by positivity) h1
    rw [Real.log_div (exp_pos y).ne' (by norm_num), Real.log_exp] at h2
    have := Real.log_two_lt_d9
    linarith
  have hexp_le : exp y ≤ exp (log X / 4) := Real.exp_le_exp.mpr hyL
  have hzX : (z : ℝ) ≤ X := by
    have : exp (log X / 4) ≤ exp (log X) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hlogz_pos : 0 < log (z : ℝ) := Real.log_pos (by linarith)
  have hzL : log (z : ℝ) ≤ log X := Real.log_le_log (by linarith) hzX
  -- the four pieces
  have hmain := card_tripleSet_le_param hg hs hX z k hz2
  set lg := log ((g : ℝ) * s + 2) with hlgdef
  have hlg : 1 ≤ lg := by
    have : (1 : ℝ) ≤ g * s := by
      have : (1 : ℝ) ≤ g := by exact_mod_cast hg
      have : (1 : ℝ) ≤ s := by exact_mod_cast hs
      nlinarith
    exact one_le_log_three.trans (Real.log_le_log (by norm_num) (by linarith))
  have hL3pos : 0 < log X ^ 3 := by positivity
  have hT1 : (z : ℝ) ≤ X / log X ^ 3 := by
    rw [le_div_iff₀ hL3pos]
    have h3 : log X ^ 3 ≤ exp (3 * log X / 4) := by
      rw [← exp_three_log hLpos]; apply Real.exp_le_exp.mpr; linarith
    calc (z : ℝ) * log X ^ 3 ≤ exp (log X / 4) * exp (3 * log X / 4) := by
          gcongr; linarith
      _ = exp (log X) := by rw [← Real.exp_add]; ring_nf
      _ = X := hexpL
  have hT2 := mainTerm_le hLpos (by linarith : (0 : ℝ) ≤ lg) hk_hi hyk hlogz
    hlogz_pos
  have hT3 := tail_le hLpos hlogL hk_lo (by omega) hzL
  have hT4 : (3 * ((z : ℝ) + 1)) ^ (2 * k) ≤ X / log X ^ 3 := by
    rw [le_div_iff₀ hL3pos]
    calc (3 * ((z : ℝ) + 1)) ^ (2 * k) * log X ^ 3 ≤ exp (log X) :=
          error_le hLpos hk_hi (by nlinarith) hz_le (by linarith) hL4
      _ = X := hexpL
  -- assembling
  have hfinal : ((tripleSet g s X).card : ℝ) ≤
      X / log X ^ 3 + 2 * X * ((32 * exp 1 * KConst) ^ 3 * lg ^ 3 * log (log X) ^ 3 / log X ^ 3 +
        1 / log X ^ 3) + X / log X ^ 3 := by
    exact hmain.trans (add_le_add (add_le_add hT1 (mul_le_mul_of_nonneg_left
      (add_le_add hT2 hT3) (by positivity : (0 : ℝ) ≤ 2 * X))) hT4)
  have hone : 1 ≤ lg ^ 3 * log (log X) ^ 3 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hlg) (one_le_pow₀ hlogL)
  have hc : 0 ≤ 2 * (32 * exp 1 * KConst) ^ 3 := by positivity
  calc ((tripleSet g s X).card : ℝ)
      ≤ X / log X ^ 3 + 2 * X * ((32 * exp 1 * KConst) ^ 3 * lg ^ 3 * log (log X) ^ 3 /
          log X ^ 3 + 1 / log X ^ 3) + X / log X ^ 3 := hfinal
    _ = (X / log X ^ 3) * (4 + 2 * (32 * exp 1 * KConst) ^ 3 * (lg ^ 3 * log (log X) ^ 3)) := by
        field_simp; ring
    _ ≤ (X / log X ^ 3) * ((4 + 2 * (32 * exp 1 * KConst) ^ 3) * (lg ^ 3 * log (log X) ^ 3)) := by
        gcongr
        nlinarith
    _ = (4 + 2 * (32 * exp 1 * KConst) ^ 3) * X * lg ^ 3 * log (log X) ^ 3 / log X ^ 3 := by
        ring

/-- **The sieve bound for prime triples** (`TripleSieveBound`), proved by Brun's pure sieve. -/
theorem tripleSieveBound : TripleSieveBound := by
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp eventually_goodL
  set X₀ := max 16 (exp L₀) with hX₀
  set C₁ : ℝ := 4 + 2 * (32 * exp 1 * KConst) ^ 3
  refine ⟨max C₁ (2 * log X₀ ^ 3), ?_⟩
  intro g s hg hs X hX
  have hX1 : 1 ≤ X := by linarith
  have hlg : 1 ≤ log ((g : ℝ) * s + 2) := by
    have : (1 : ℝ) ≤ g * s := by
      have : (1 : ℝ) ≤ g := by exact_mod_cast hg
      have : (1 : ℝ) ≤ s := by exact_mod_cast hs
      nlinarith
    exact one_le_log_three.trans (Real.log_le_log (by norm_num) (by linarith))
  have hlog16 : exp 1 ≤ log X := by
    have h16 : log 16 ≤ log X := Real.log_le_log (by norm_num) hX
    have : log (16 : ℝ) = 4 * log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    have := Real.exp_one_lt_d9
    linarith
  have hLpos : 0 < log X := by have := exp_pos 1; linarith
  have hloglog : 1 ≤ log (log X) := by rw [Real.le_log_iff_exp_le hLpos]; exact hlog16
  have hR0 : 0 ≤ X * log ((g : ℝ) * s + 2) ^ 3 * log (log X) ^ 3 / log X ^ 3 := by positivity
  by_cases hbig : X₀ ≤ X
  · have hgood : GoodL (log X) := by
      apply hL₀
      have : exp L₀ ≤ X := (le_max_right _ _).trans hbig
      calc L₀ = log (exp L₀) := (Real.log_exp L₀).symm
        _ ≤ log X := Real.log_le_log (exp_pos _) this
    have h := card_tripleSet_le_large hg hs hX1 hgood
    calc ((tripleSet g s X).card : ℝ)
        ≤ C₁ * X * log ((g : ℝ) * s + 2) ^ 3 * log (log X) ^ 3 / log X ^ 3 := h
      _ = C₁ * (X * log ((g : ℝ) * s + 2) ^ 3 * log (log X) ^ 3 / log X ^ 3) := by ring
      _ ≤ max C₁ (2 * log X₀ ^ 3) *
            (X * log ((g : ℝ) * s + 2) ^ 3 * log (log X) ^ 3 / log X ^ 3) := by
          gcongr; exact le_max_left _ _
      _ = _ := by ring
  · push Not at hbig
    have htriv : ((tripleSet g s X).card : ℝ) ≤ 2 * X := by
      have h1 : (tripleSet g s X).card ≤ ⌊X⌋₊ + 1 := by
        unfold tripleSet
        exact (card_filter_le _ _).trans (by rw [card_range])
      have h2 : ((⌊X⌋₊ + 1 : ℕ) : ℝ) ≤ X + 1 := by
        push_cast; linarith [Nat.floor_le (show 0 ≤ X by linarith)]
      have : ((tripleSet g s X).card : ℝ) ≤ ((⌊X⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    have hlogX : log X ≤ log X₀ := Real.log_le_log (by linarith) hbig.le
    have hfac : 1 ≤ log ((g : ℝ) * s + 2) ^ 3 * log (log X) ^ 3 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hlg) (one_le_pow₀ hloglog)
    have hXL : 0 ≤ X / log X ^ 3 := div_nonneg (by linarith) (pow_nonneg hLpos.le 3)
    calc ((tripleSet g s X).card : ℝ) ≤ 2 * X := htriv
      _ = 2 * log X ^ 3 * (X / log X ^ 3) := by field_simp
      _ ≤ 2 * log X₀ ^ 3 * (X / log X ^ 3 * (log ((g : ℝ) * s + 2) ^ 3 * log (log X) ^ 3)) := by
          exact mul_le_mul (by gcongr) (le_mul_of_one_le_right hXL hfac)
            hXL (mul_nonneg (by norm_num) (pow_nonneg (hLpos.le.trans hlogX) 3))
      _ ≤ max C₁ (2 * log X₀ ^ 3) *
            (X / log X ^ 3 * (log ((g : ℝ) * s + 2) ^ 3 * log (log X) ^ 3)) := by
          gcongr; exact le_max_right _ _
      _ = _ := by ring

end WLJ.Sieve

namespace WLJ

/-- **Conjecture 9** of arXiv:0711.0865, proved unconditionally: the primes classified by
level are rarefying among the primes. -/
theorem conjecture9 : Conjecture9 := conjecture9_of_sieve Sieve.tripleSieveBound

end WLJ

open OMA.S_oeis_a162175

private theorem weight_eq_find (n : ℕ) : weight n = WLJ.weight WLJ.P n := by
  let S := (Finset.Icc 1 (ell n)).filter (fun d => d ∣ ell n ∧ primeGap n < d)
  change (if h : S.Nonempty then S.min' h else 0) = _
  split
  · next h =>
      obtain ⟨hm, hd, hg⟩ := Finset.mem_filter.mp (S.min'_mem h)
      have hl : WLJ.jump WLJ.P n < WLJ.lval WLJ.P n :=
        lt_of_lt_of_le hg (Finset.mem_Icc.mp hm).2
      obtain ⟨hw, hv⟩ := WLJ.weight_spec hl
      apply le_antisymm _ (WLJ.weight_le hl hg hd)
      apply Finset.min'_le
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.zero_lt_of_lt hw, Nat.le_of_dvd (Nat.zero_lt_of_lt hl) hv⟩, hv, hw⟩
  · next h =>
      have hn : ¬ WLJ.jump WLJ.P n < WLJ.lval WLJ.P n := by
        intro hg
        exact h ⟨ell n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨Nat.zero_lt_of_lt hg, le_rfl⟩, dvd_rfl, hg⟩⟩
      rw [WLJ.weight, dif_neg hn]

theorem OMA.solution : type_of% @OMA.S_oeis_a162175.main := by
  have hc : IsLevelClassified = WLJ.ClassifiedByLevel WLJ.P := by
    funext n
    unfold IsLevelClassified level WLJ.ClassifiedByLevel WLJ.level
    rw [weight_eq_find, ite_not]
    rfl
  have he : levelCount = WLJ.levelCount := by
    funext N
    unfold levelCount WLJ.levelCount
    simp only [hc]
  rw [he]
  exact WLJ.conjecture9
