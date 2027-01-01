import OMAReductions.R_oeis_a387231_c2_R3_H4_R1

/-!
# A387231, fixed-distance descent

Credit for the project statement, delayed-product framework and greedy-sequence
lemmas goes to @Tina-Sprant. We adapt the full-multiple argument of R3.recent
below. We also reuse @ordinarybob's checked prime-pair sieve with attribution.

The two counts are compared by shifting disjoint intervals of length
floor(xT / 100000). Small active external primes are treated together, using
a finite approximation to the product density. For larger primes the initial
rows are thin and the shifted rows have bounded overlap. There are at least
1.8 times as many candidate values as delayed products up to an arbitrarily
small normalized loss.

If the greedy rule has used a candidate, its predecessor or successor supplies
another delay. The remaining successors are products of a bounded coefficient
and two large primes. Every such product outside a sparse set supplies an
arbitrarily large fixed number of distinct auxiliary values. The prime-pair
estimate controls both the excluded small shifts and collisions. The constants
for the final pool of prime pairs are independent of the number of auxiliary
values. This order of choices gives the required coefficients.
-/

/-! ## 1. Prime pairs (the existing R3.H3 proof) -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0bf3dce4f1bc6c9fbb17597edcb6bcc5bad6967b/proofs/oeis-a387231-c2.R3.H3.lean (via LTS Wiki)
-- @ordinarybob. The prime-pair estimate is reused, with the prime-counting bound made public here.

-- Credit: @ordinarybob

/-!
# Proof of oeis-a387231-c2.R3.H3

We prove the two-prime shifted linear sieve bound using Selberg's upper bound sieve
combined with Chebyshev's elementary prime-counting bound:

1. From `Nat.choose (2 * M) M ≤ 4 ^ M`, we obtain `(Nat.log 2 X + 1) * π(X) ≤ 20 * X`
   for all `X : ℕ`, giving `#{r prime ≤ A * T} ≤ 20 * A * T / (log_2 T + 1)`.
2. For fixed `1 ≤ u, v, j ≤ A` and sign `s = ±j`, every prime pair `(p, q)` with
   `u * p + s = v * q` and `p > A * z + A` avoids divisibility of `p * (u * p + s)`
   by every prime `ℓ ≤ z` not dividing `M = 2 * u * v * j`.
3. By Selberg's upper bound sieve over squarefree `d ≤ z` coprime to `M` with
   `ω(d) = 2^{ω_p(d)}`, `h(d) = ω(d) / d`, `g(d) = ∏_{p ∣ d} 2 / (p - 2)`, we construct
   weights `λ_d` with `λ_1 = 1`, `|λ_d| ≤ 1`, and quadratic form `Q(λ) = 1 / G(z)`.
4. Counting roots of `n * (u * n + s) ≡ 0 (mod d)` via the Chinese Remainder Theorem
   yields `S(X, z) ≤ X / G(z) + z^4`.
5. Comparing `g(p) = 2 / (p - 2) ≥ ∑_{k ≥ 1} (k + 1) / p^k` gives
   `G(z) ≥ (∑_{a ≤ Y, gcd(a, M) = 1} 1 / a)^2 ≥ c_M * (log_2 T)^2` via a dyadic
   harmonic lower bound. Multiplying by `π(A * T)` gives `E.card = O_A(T^2 / (log_2 T)^3)`,
   which beats `T^2 / (C * (log_2 T + 1)^2)` for `T > B(A, C)`.
-/

namespace OMA.P_oeis_a387231_c2_R3_H3

open Finset

-- ### Part 1: Elementary Chebyshev Upper Bound

private lemma prod_primes_dvd_of_forall_dvd {S : Finset ℕ} {N : ℕ}
    (hP : ∀ p ∈ S, p.Prime) (hD : ∀ p ∈ S, p ∣ N) :
    (∏ p ∈ S, p) ∣ N := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have haP : a.Prime := hP a (Finset.mem_insert_self a s)
    have haD : a ∣ N := hD a (Finset.mem_insert_self a s)
    have hsD : (∏ p ∈ s, p) ∣ N :=
      ih (fun p hp => hP p (Finset.mem_insert_of_mem hp))
         (fun p hp => hD p (Finset.mem_insert_of_mem hp))
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hpP : p.Prime := hP p (Finset.mem_insert_of_mem hp)
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact (haP.coprime_iff_not_dvd).mpr
        (fun hd => hne ((hpP.eq_one_or_self_of_dvd a hd).resolve_left haP.ne_one))
    exact hcop.mul_dvd_of_dvd_of_dvd haD hsD

private lemma prime_dvd_central_binom {M p : ℕ} (hp : p.Prime) (hlo : M < p) (hhi : p ≤ 2 * M) :
    p ∣ (2 * M).choose M := by
  have hmul : (2 * M).choose M * M.factorial * M.factorial = (2 * M).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show M ≤ 2 * M by omega)
    simpa [show 2 * M - M = M by omega] using h
  have hdvd : p ∣ (2 * M).factorial := hp.dvd_factorial.mpr hhi
  have hndvd : ¬ p ∣ M.factorial := mt hp.dvd_factorial.mp (not_le.mpr hlo)
  rw [← hmul] at hdvd
  rcases hp.dvd_mul.mp hdvd with h1 | h2
  · rcases hp.dvd_mul.mp h1 with h3 | h4
    · exact h3
    · exact absurd h4 hndvd
  · exact absurd h2 hndvd

private lemma dyadic_primes_bound (j : ℕ) :
    j * ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card ≤ 2 ^ (j + 1) := by
  set M : ℕ := 2 ^ j
  set P : Finset ℕ := (Finset.Ioc M (2 * M)).filter Nat.Prime
  have h2M : 2 * M = 2 ^ (j + 1) := by
    dsimp [M]
    rw [pow_succ, mul_comm]
  have hPeq : ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) = P := by
    simp [P, M, h2M]
  rw [hPeq]
  have hchoose_pos : 0 < (2 * M).choose M := Nat.choose_pos (by omega)
  have hchoose_le : (2 * M).choose M ≤ 2 ^ (2 * M) := by
    have hsum : ∑ i ∈ Finset.range (2 * M + 1), (2 * M).choose i = 2 ^ (2 * M) :=
      Nat.sum_range_choose (2 * M)
    rw [← hsum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hprod_dvd : (∏ p ∈ P, p) ∣ (2 * M).choose M := by
    refine prod_primes_dvd_of_forall_dvd (fun p hp => (Finset.mem_filter.mp hp).2) (fun p hp => ?_)
    have hmem := Finset.mem_filter.mp hp
    have hIoc := Finset.mem_Ioc.mp hmem.1
    exact prime_dvd_central_binom hmem.2 hIoc.1 hIoc.2
  have hprod_le : (∏ p ∈ P, p) ≤ 2 ^ (2 * M) :=
    (Nat.le_of_dvd hchoose_pos hprod_dvd).trans hchoose_le
  have hpow_le : M ^ P.card ≤ ∏ p ∈ P, p := by
    calc
      M ^ P.card = ∏ _p ∈ P, M := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ P, p := Finset.prod_le_prod' fun p hp =>
        le_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
  have h2pow : 2 ^ (j * P.card) ≤ 2 ^ (2 * M) := by
    calc
      2 ^ (j * P.card) = M ^ P.card := by dsimp [M]; rw [pow_mul]
      _ ≤ 2 ^ (2 * M) := hpow_le.trans hprod_le
  have hle : j * P.card ≤ 2 * M := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2pow
  simpa [h2M] using hle

private lemma sum_two_pow_succ_le (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), 2 ^ (j + 1) ≤ 4 * 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have : 2 ^ (k + 1 + 1) = 4 * 2 ^ k := by ring
    have : 4 * 2 ^ (k + 1) = 8 * 2 ^ k := by ring
    omega

lemma chebyshev_upper (X : ℕ) :
    (Nat.log 2 X + 1) * ((Finset.Icc 1 X).filter Nat.Prime).card ≤ 20 * X := by
  by_cases hX4 : X < 4
  · interval_cases X <;> decide
  have hX : 4 ≤ X := by omega
  set k : ℕ := Nat.log 2 X
  have hk2 : 2 ≤ k := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 2 ≤ X)
  have h2k_le : 2 ^ k ≤ X := Nat.pow_log_le_self 2 (by omega)
  have hX_lt : X < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
  set h : ℕ := k / 2
  have hsub : (Finset.Icc 1 X).filter Nat.Prime ⊆
      Finset.Icc 1 (2 ^ h) ∪
        (Finset.Icc h k).biUnion (fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) := by
    intro p hp
    have hmem := Finset.mem_filter.mp hp
    have hIcc := Finset.mem_Icc.mp hmem.1
    rw [Finset.mem_union]
    by_cases hsmall : p ≤ 2 ^ h
    · left
      exact Finset.mem_Icc.mpr ⟨hIcc.1, hsmall⟩
    · right
      have h2h_pos : 1 ≤ 2 ^ h := Nat.one_le_two_pow
      rw [Finset.mem_biUnion]
      refine ⟨Nat.log 2 (p - 1), ?_, ?_⟩
      · rw [Finset.mem_Icc]
        constructor
        · exact Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
        · have hlt : Nat.log 2 (p - 1) < k + 1 :=
            Nat.log_lt_of_lt_pow (by omega) (by omega : p - 1 < 2 ^ (k + 1))
          omega
      · rw [Finset.mem_filter, Finset.mem_Ioc]
        refine ⟨⟨?_, ?_⟩, hmem.2⟩
        · have := Nat.pow_log_le_self 2 (by omega : p - 1 ≠ 0)
          omega
        · have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (p - 1)
          omega
  have hcard_le : ((Finset.Icc 1 X).filter Nat.Prime).card ≤
      2 ^ h + ∑ j ∈ Finset.Icc h k, ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card := by
    calc
      ((Finset.Icc 1 X).filter Nat.Prime).card
          ≤ (Finset.Icc 1 (2 ^ h) ∪
              (Finset.Icc h k).biUnion
                (fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime)).card :=
        Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 (2 ^ h)).card +
            ((Finset.Icc h k).biUnion
              (fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime)).card :=
        Finset.card_union_le _ _
      _ ≤ 2 ^ h + ∑ j ∈ Finset.Icc h k,
            ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card := by
        have hc1 : (Finset.Icc 1 (2 ^ h)).card = 2 ^ h := by simp
        rw [hc1]
        exact Nat.add_le_add_left Finset.card_biUnion_le _
  have hfirst : h * 2 ^ h ≤ X := by
    have h1 : h ≤ 2 ^ h := le_of_lt Nat.lt_two_pow_self
    calc
      h * 2 ^ h ≤ 2 ^ h * 2 ^ h := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (h + h) := (pow_add 2 h h).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ X := h2k_le
  have hsecond : h * ∑ j ∈ Finset.Icc h k,
      ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card ≤ 4 * X := by
    rw [Finset.mul_sum]
    calc
      ∑ j ∈ Finset.Icc h k, h * ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card
          ≤ ∑ j ∈ Finset.Icc h k, j * ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card := by
        refine Finset.sum_le_sum fun j hj => ?_
        exact Nat.mul_le_mul_right _ (Finset.mem_Icc.mp hj).1
      _ ≤ ∑ j ∈ Finset.Icc h k, 2 ^ (j + 1) := by
        refine Finset.sum_le_sum fun j _ => dyadic_primes_bound j
      _ ≤ ∑ j ∈ Finset.range (k + 1), 2 ^ (j + 1) := by
        refine Finset.sum_le_sum_of_subset (fun j hj => ?_)
        rw [Finset.mem_range]
        have := (Finset.mem_Icc.mp hj).2
        omega
      _ ≤ 4 * 2 ^ k := sum_two_pow_succ_le k
      _ ≤ 4 * X := Nat.mul_le_mul_left 4 h2k_le
  have hmul_h : h * ((Finset.Icc 1 X).filter Nat.Prime).card ≤ 5 * X := by
    calc
      h * ((Finset.Icc 1 X).filter Nat.Prime).card
          ≤ h * (2 ^ h + ∑ j ∈ Finset.Icc h k,
              ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card) :=
        Nat.mul_le_mul_left h hcard_le
      _ = h * 2 ^ h + h * ∑ j ∈ Finset.Icc h k,
              ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card := Nat.mul_add _ _ _
      _ ≤ X + 4 * X := Nat.add_le_add hfirst hsecond
      _ = 5 * X := by ring
  have hk_le_4h : k + 1 ≤ 4 * h := by omega
  calc
    (k + 1) * ((Finset.Icc 1 X).filter Nat.Prime).card
        ≤ (4 * h) * ((Finset.Icc 1 X).filter Nat.Prime).card := Nat.mul_le_mul_right _ hk_le_4h
    _ = 4 * (h * ((Finset.Icc 1 X).filter Nat.Prime).card) := by ring
    _ ≤ 4 * (5 * X) := Nat.mul_le_mul_left 4 hmul_h
    _ = 20 * X := by ring

-- ### Part 2: Multiplicative Arithmetic Functions on Squarefree Odd Integers

open Classical

private def wf (d : ℕ) : ℕ := 2 ^ d.primeFactors.card
private def hf (d : ℕ) : ℚ := (wf d : ℚ) / (d : ℚ)
private def gf (d : ℕ) : ℚ := ∏ p ∈ d.primeFactors, (2 : ℚ) / ((p : ℚ) - 2)
private def muf (d : ℕ) : ℚ := (-1 : ℚ) ^ d.primeFactors.card

private lemma prime_ge_three_of_coprime_two {d p : ℕ} (h2 : d.Coprime 2)
    (hp : p ∈ d.primeFactors) : 3 ≤ p := by
  have hinfo := Nat.mem_primeFactors.mp hp
  have hge2 : 2 ≤ p := hinfo.1.two_le
  have hne2 : p ≠ 2 := by
    intro h
    subst h
    have hd : 2 ∣ Nat.gcd d 2 := Nat.dvd_gcd hinfo.2.1 dvd_rfl
    rw [h2] at hd
    omega
  omega

private lemma wf_pos (d : ℕ) : 0 < wf d := Nat.two_pow_pos _

private lemma wf_le_self {d : ℕ} (hd : 0 < d) : wf d ≤ d := by
  unfold wf
  calc
    2 ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, 2 := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ d.primeFactors, p := Finset.prod_le_prod' fun p hp =>
      (Nat.mem_primeFactors.mp hp).1.two_le
    _ ≤ d := Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)

private lemma hf_pos {d : ℕ} (hd : 0 < d) : 0 < hf d := by
  unfold hf
  have h1 : (0 : ℚ) < (wf d : ℚ) := by exact_mod_cast wf_pos d
  have h2 : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  exact div_pos h1 h2

private lemma gf_pos {d : ℕ} (h2 : d.Coprime 2) : 0 < gf d := by
  unfold gf
  refine Finset.prod_pos fun p hp => ?_
  have hp3 : 3 ≤ p := prime_ge_three_of_coprime_two h2 hp
  have hpq : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3
  have : (0 : ℚ) < (p : ℚ) - 2 := by linarith
  exact div_pos (by norm_num) this

private lemma muf_sq (d : ℕ) : muf d * muf d = 1 := by
  unfold muf
  rw [← mul_pow]
  norm_num

private lemma abs_muf (d : ℕ) : |muf d| = 1 := by
  unfold muf
  rw [abs_pow, abs_neg, abs_one, one_pow]

private lemma primeFactors_prod_of_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).primeFactors = s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have ha : a.Prime := hs a (Finset.mem_insert_self a t)
    have ht : ∀ p ∈ t, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hprod_ne : (∏ p ∈ t, p) ≠ 0 :=
      (Finset.prod_pos fun p hp => (ht p hp).pos).ne'
    rw [Finset.prod_insert hat, Nat.primeFactors_mul ha.ne_zero hprod_ne,
        ha.primeFactors, ih ht]
    ext x
    simp

private lemma sum_divisors_eq_sum_powerset {d : ℕ} (hd : Squarefree d) (f : ℕ → ℚ) :
    ∑ a ∈ d.divisors, f a = ∑ s ∈ d.primeFactors.powerset, f (∏ p ∈ s, p) := by
  have hd_ne : d ≠ 0 := hd.ne_zero
  have hd_prod : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hd
  refine Finset.sum_bij (fun a _ => a.primeFactors) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors ha) hd_ne
  · intro a₁ ha₁ a₂ ha₂ heq
    have hsq1 : Squarefree a₁ := hd.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha₁)
    have hsq2 : Squarefree a₂ := hd.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha₂)
    rw [← Nat.prod_primeFactors_of_squarefree hsq1, ← Nat.prod_primeFactors_of_squarefree hsq2, heq]
  · intro s hs
    have hs_sub : s ⊆ d.primeFactors := Finset.mem_powerset.mp hs
    have hs_pr : ∀ p ∈ s, p.Prime := fun p hp => (Nat.mem_primeFactors.mp (hs_sub hp)).1
    refine ⟨∏ p ∈ s, p, ?_, primeFactors_prod_of_primes hs_pr⟩
    rw [Nat.mem_divisors]
    refine ⟨?_, hd_ne⟩
    rw [← hd_prod]
    exact Finset.prod_dvd_prod_of_subset s d.primeFactors id hs_sub
  · intro a ha
    have hsq : Squarefree a := hd.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha)
    rw [Nat.prod_primeFactors_of_squarefree hsq]

private lemma prod_one_add (F : Finset ℕ) (f : ℕ → ℚ) :
    ∏ p ∈ F, (1 + f p) = ∑ s ∈ F.powerset, ∏ p ∈ s, f p := by
  have h1 : ∏ p ∈ F, (1 + f p) = ∏ p ∈ F, (f p + 1) :=
    Finset.prod_congr rfl fun p _ => add_comm _ _
  rw [h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun s _ => by simp

private lemma sqfree_coprime_of_mul {a b : ℕ} (h : Squarefree (a * b)) : a.Coprime b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  have ha0 : a ≠ 0 := left_ne_zero_of_mul h.ne_zero
  have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha0)
  have hg_ge2 : 2 ≤ Nat.gcd a b := by omega
  let p := (Nat.gcd a b).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpa : p ∣ a := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left a b)
  have hpb : p ∣ b := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right a b)
  exact hp.not_isUnit (h p (mul_dvd_mul hpa hpb))

private lemma sum_divisors_muf {d : ℕ} (hd : Squarefree d) :
    ∑ a ∈ d.divisors, muf a = if d = 1 then 1 else 0 := by
  rw [sum_divisors_eq_sum_powerset hd muf]
  have h1 : ∀ s ∈ d.primeFactors.powerset, muf (∏ p ∈ s, p) = ∏ _p ∈ s, (-1 : ℚ) := by
    intro s hs
    have hs_pr : ∀ p ∈ s, p.Prime :=
      fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_powerset.mp hs hp)).1
    unfold muf
    rw [primeFactors_prod_of_primes hs_pr, Finset.prod_const]
  rw [Finset.sum_congr rfl h1]
  have hprod : ∏ _p ∈ d.primeFactors, (1 + (-1 : ℚ)) =
      ∑ s ∈ d.primeFactors.powerset, ∏ _p ∈ s, (-1 : ℚ) :=
    prod_one_add d.primeFactors (fun _ => (-1 : ℚ))
  rw [← hprod]
  by_cases hd1 : d = 1
  · subst hd1
    simp
  · rw [if_neg hd1]
    have hne : d.primeFactors.Nonempty := by
      have hge2 : 2 ≤ d := by
        have := hd.ne_zero
        omega
      exact ⟨d.minFac, Nat.mem_primeFactors.mpr
        ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd d, hd.ne_zero⟩⟩
    obtain ⟨p, hp⟩ := hne
    exact Finset.prod_eq_zero hp (by norm_num)

private lemma inv_hf_eq_sum_divisors_inv_gf {d : ℕ} (hd : Squarefree d) (h2 : d.Coprime 2) :
    (hf d)⁻¹ = ∑ r ∈ d.divisors, (gf r)⁻¹ := by
  rw [sum_divisors_eq_sum_powerset hd (fun r => (gf r)⁻¹)]
  have hterm : ∀ s ∈ d.primeFactors.powerset,
      (gf (∏ p ∈ s, p))⁻¹ = ∏ p ∈ s, (((p : ℚ) - 2) / 2) := by
    intro s hs
    have hs_pr : ∀ p ∈ s, p.Prime :=
      fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_powerset.mp hs hp)).1
    unfold gf
    rw [primeFactors_prod_of_primes hs_pr, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p _ => by rw [inv_div]
  rw [Finset.sum_congr rfl hterm]
  have hprod : ∏ p ∈ d.primeFactors, (1 + ((p : ℚ) - 2) / 2) =
      ∑ s ∈ d.primeFactors.powerset, ∏ p ∈ s, (((p : ℚ) - 2) / 2) :=
    prod_one_add d.primeFactors (fun p => ((p : ℚ) - 2) / 2)
  rw [← hprod]
  have hd_prod : (d : ℚ) = ∏ p ∈ d.primeFactors, (p : ℚ) := by
    have := Nat.prod_primeFactors_of_squarefree hd
    conv_lhs => rw [← this]
    push_cast
    rfl
  unfold hf wf
  rw [inv_div, hd_prod]
  have hpow : ((2 ^ d.primeFactors.card : ℕ) : ℚ) = ∏ _p ∈ d.primeFactors, (2 : ℚ) := by
    push_cast
    rw [Finset.prod_const]
  rw [hpow, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have _ := prime_ge_three_of_coprime_two h2 hp
  ring

private lemma gf_div_hf_eq_sum_divisors_gf {d : ℕ} (hd : Squarefree d) (h2 : d.Coprime 2) :
    gf d / hf d = ∑ a ∈ d.divisors, gf a := by
  rw [sum_divisors_eq_sum_powerset hd gf]
  have hterm : ∀ s ∈ d.primeFactors.powerset,
      gf (∏ p ∈ s, p) = ∏ p ∈ s, ((2 : ℚ) / ((p : ℚ) - 2)) := by
    intro s hs
    have hs_pr : ∀ p ∈ s, p.Prime :=
      fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_powerset.mp hs hp)).1
    unfold gf
    rw [primeFactors_prod_of_primes hs_pr]
  rw [Finset.sum_congr rfl hterm]
  have hprod : ∏ p ∈ d.primeFactors, (1 + (2 : ℚ) / ((p : ℚ) - 2)) =
      ∑ s ∈ d.primeFactors.powerset, ∏ p ∈ s, ((2 : ℚ) / ((p : ℚ) - 2)) :=
    prod_one_add d.primeFactors (fun p => (2 : ℚ) / ((p : ℚ) - 2))
  rw [← hprod]
  have hd_prod : (d : ℚ) = ∏ p ∈ d.primeFactors, (p : ℚ) := by
    have := Nat.prod_primeFactors_of_squarefree hd
    conv_lhs => rw [← this]
    push_cast
    rfl
  unfold gf hf wf
  rw [div_div_eq_mul_div, hd_prod]
  have hpow : ((2 ^ d.primeFactors.card : ℕ) : ℚ) = ∏ _p ∈ d.primeFactors, (2 : ℚ) := by
    push_cast
    rw [Finset.prod_const]
  rw [hpow, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp3 : 3 ≤ p := prime_ge_three_of_coprime_two h2 hp
  have hpq : (p : ℚ) - 2 ≠ 0 := by
    have : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3
    linarith
  field_simp [hpq]
  ring

private lemma primeFactors_lcm_gcd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors ∧
    (Nat.gcd a b).primeFactors = a.primeFactors ∩ b.primeFactors := by
  constructor
  · ext p
    simp only [Finset.mem_union, Nat.mem_primeFactors, ne_eq, Nat.lcm_eq_zero_iff, ha, hb,
      or_self, not_false_eq_true, and_true]
    constructor
    · rintro ⟨hp, hdvd⟩
      have hmul : p ∣ a * b := hdvd.trans (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))
      rcases hp.dvd_mul.mp hmul with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
      · exact ⟨hp, h.trans (Nat.dvd_lcm_left a b)⟩
      · exact ⟨hp, h.trans (Nat.dvd_lcm_right a b)⟩
  · ext p
    have hg : Nat.gcd a b ≠ 0 := Nat.gcd_ne_zero_left ha
    simp only [Finset.mem_inter, Nat.mem_primeFactors, ne_eq, ha, hb, hg,
      not_false_eq_true, and_true]
    constructor
    · rintro ⟨hp, hdvd⟩
      exact ⟨⟨hp, hdvd.trans (Nat.gcd_dvd_left a b)⟩, ⟨hp, hdvd.trans (Nat.gcd_dvd_right a b)⟩⟩
    · rintro ⟨⟨hp, h1⟩, ⟨_, h2⟩⟩
      exact ⟨hp, Nat.dvd_gcd h1 h2⟩

private lemma hf_lcm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    hf (Nat.lcm a b) = hf a * hf b * (hf (Nat.gcd a b))⁻¹ := by
  obtain ⟨hl, hg⟩ := primeFactors_lcm_gcd ha hb
  have hwf : wf (Nat.lcm a b) * wf (Nat.gcd a b) = wf a * wf b := by
    unfold wf
    rw [hl, hg, ← pow_add, ← pow_add, Finset.card_union_add_card_inter]
  have hlg : Nat.lcm a b * Nat.gcd a b = a * b := Nat.lcm_mul_gcd a b
  have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)
  have hhg_ne : hf (Nat.gcd a b) ≠ 0 := (hf_pos hg_pos).ne'
  have hwf_q : (wf (Nat.lcm a b) : ℚ) * (wf (Nat.gcd a b) : ℚ) = (wf a : ℚ) * (wf b : ℚ) := by
    exact_mod_cast hwf
  have hlg_q : (Nat.lcm a b : ℚ) * (Nat.gcd a b : ℚ) = (a : ℚ) * (b : ℚ) := by
    exact_mod_cast hlg
  have hmul : hf (Nat.lcm a b) * hf (Nat.gcd a b) = hf a * hf b := by
    unfold hf
    rw [div_mul_div_comm, div_mul_div_comm, hwf_q, hlg_q]
  calc
    hf (Nat.lcm a b) = (hf (Nat.lcm a b) * hf (Nat.gcd a b)) * (hf (Nat.gcd a b))⁻¹ := by
      rw [mul_inv_cancel_right₀ hhg_ne]
    _ = hf a * hf b * (hf (Nat.gcd a b))⁻¹ := by rw [hmul]

private lemma gf_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b) :
    gf (a * b) = gf a * gf b := by
  unfold gf
  rw [Nat.primeFactors_mul ha hb]
  refine Finset.prod_union ?_
  rw [Finset.disjoint_left]
  intro p hpa hpb
  have h1 := Nat.mem_primeFactors.mp hpa
  have h2 := Nat.mem_primeFactors.mp hpb
  have hd : p ∣ Nat.gcd a b := Nat.dvd_gcd h1.2.1 h2.2.1
  rw [hcop] at hd
  exact h1.1.not_dvd_one hd

private lemma muf_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b) :
    muf (a * b) = muf a * muf b := by
  unfold muf
  rw [Nat.primeFactors_mul ha hb, Finset.card_union_of_disjoint, pow_add]
  rw [Finset.disjoint_left]
  intro p hpa hpb
  have h1 := Nat.mem_primeFactors.mp hpa
  have h2 := Nat.mem_primeFactors.mp hpb
  have hd : p ∣ Nat.gcd a b := Nat.dvd_gcd h1.2.1 h2.2.1
  rw [hcop] at hd
  exact h1.1.not_dvd_one hd

private lemma wf_lcm_le_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    wf (Nat.lcm a b) ≤ wf a * wf b := by
  obtain ⟨hl, _⟩ := primeFactors_lcm_gcd ha hb
  unfold wf
  rw [hl, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (Finset.card_union_le _ _)

-- ### Part 3: Selberg's Upper Bound Sieve

private lemma selberg_weights (M z : ℕ) (hM2 : 2 ∣ M) (hz : 1 ≤ z) :
    let D := (Finset.Icc 1 z).filter (fun d => Squarefree d ∧ d.Coprime M)
    let G := ∑ r ∈ D, gf r
    0 < G ∧ ∃ lam : ℕ → ℚ,
      lam 1 = 1 ∧
      (∀ d ∈ D, |lam d| ≤ 1) ∧
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * hf (Nat.lcm d₁ d₂) = 1 / G := by
  intro D G
  have h1D : 1 ∈ D := by
    dsimp [D]
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, hz⟩, squarefree_one, Nat.coprime_one_left M⟩
  have hD_info : ∀ d ∈ D, 1 ≤ d ∧ d ≤ z ∧ Squarefree d ∧ d.Coprime M ∧ d.Coprime 2 := by
    intro d hd
    have hmem := Finset.mem_filter.mp hd
    have hIcc := Finset.mem_Icc.mp hmem.1
    exact ⟨hIcc.1, hIcc.2, hmem.2.1, hmem.2.2, hmem.2.2.coprime_dvd_right hM2⟩
  have hD_dvd : ∀ m ∈ D, ∀ d, d ∣ m → d ∈ D := by
    intro m hm d hdm
    obtain ⟨hm1, hmz, hmsq, hmM, _⟩ := hD_info m hm
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdm (by omega)
    have hd_le : d ≤ m := Nat.le_of_dvd (by omega) hdm
    dsimp [D]
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hd_pos, hd_le.trans hmz⟩, hmsq.squarefree_of_dvd hdm, hmM.coprime_dvd_left hdm⟩
  have hG_pos : 0 < G := by
    dsimp [G]
    exact Finset.sum_pos (fun r hr => gf_pos (hD_info r hr).2.2.2.2) ⟨1, h1D⟩
  let y : ℕ → ℚ := fun r => muf r * gf r / G
  let lam : ℕ → ℚ := fun d =>
    (hf d)⁻¹ * ∑ m ∈ D.filter (fun m => d ∣ m), muf (m / d) * y m
  refine ⟨hG_pos, lam, ?_, ?_, ?_⟩
  · -- lam 1 = 1
    dsimp [lam, y]
    have hhf1 : hf 1 = 1 := by
      unfold hf wf
      simp
    have hf1 : D.filter (fun m => 1 ∣ m) = D := by
      ext m
      simp
    rw [hhf1, inv_one, one_mul, hf1]
    have hterm : ∀ m ∈ D, muf (m / 1) * (muf m * gf m / G) = gf m / G := by
      intro m _
      rw [Nat.div_one, mul_div_assoc', ← mul_assoc, muf_sq, one_mul]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    exact div_self hG_pos.ne'
  · -- ∀ d ∈ D, |lam d| ≤ 1
    intro d hd
    obtain ⟨hd1, _, hdsq, hdM, hd2⟩ := hD_info d hd
    have hd_pos : 0 < d := hd1
    let Fm : Finset ℕ := D.filter (fun m => d ∣ m)
    have hlam_eq : lam d = (muf d / G) * ((gf d / hf d) * ∑ m ∈ Fm, gf (m / d)) := by
      dsimp [lam, y, Fm]
      have hterm : ∀ m ∈ D.filter (fun m => d ∣ m),
          muf (m / d) * (muf m * gf m / G) = muf d * gf d / G * gf (m / d) := by
        intro m hm
        have hmD := (Finset.mem_filter.mp hm).1
        have hdm := (Finset.mem_filter.mp hm).2
        obtain ⟨hm1, _, hmsq, _, _⟩ := hD_info m hmD
        have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdm
        have hq_pos : 0 < m / d := by
          refine Nat.pos_of_ne_zero fun h0 => ?_
          rw [h0, mul_zero] at hmul
          omega
        have hcop : d.Coprime (m / d) :=
          sqfree_coprime_of_mul (hmul.symm ▸ hmsq)
        have hmu_m : muf m = muf d * muf (m / d) := by
          conv_lhs => rw [← hmul]
          exact muf_mul_of_coprime hd_pos.ne' hq_pos.ne' hcop
        have hgf_m : gf m = gf d * gf (m / d) := by
          conv_lhs => rw [← hmul]
          exact gf_mul_of_coprime hd_pos.ne' hq_pos.ne' hcop
        rw [hmu_m, hgf_m]
        have hsq1 : muf (m / d) * muf (m / d) = 1 := muf_sq (m / d)
        calc
          muf (m / d) * (muf d * muf (m / d) * (gf d * gf (m / d)) / G)
              = (muf (m / d) * muf (m / d)) * (muf d * gf d / G * gf (m / d)) := by ring
          _ = muf d * gf d / G * gf (m / d) := by rw [hsq1, one_mul]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      ring
    rw [hlam_eq, gf_div_hf_eq_sum_divisors_gf hdsq hd2]
    have hsum_le : (∑ a ∈ d.divisors, gf a) * (∑ m ∈ Fm, gf (m / d)) ≤ G := by
      rw [Finset.sum_mul_sum]
      have hterm2 : ∀ x ∈ d.divisors ×ˢ Fm, gf x.1 * gf (x.2 / d) = gf (x.1 * (x.2 / d)) := by
        intro x hx
        obtain ⟨hxa, hxm⟩ := Finset.mem_product.mp hx
        have ha_dvd : x.1 ∣ d := Nat.dvd_of_mem_divisors hxa
        have ha_pos : 0 < x.1 := Nat.pos_of_dvd_of_pos ha_dvd hd_pos
        have hmD := (Finset.mem_filter.mp hxm).1
        have hdm := (Finset.mem_filter.mp hxm).2
        obtain ⟨hm1, _, hmsq, _, _⟩ := hD_info x.2 hmD
        have hmul : d * (x.2 / d) = x.2 := Nat.mul_div_cancel' hdm
        have hq_pos : 0 < x.2 / d := by
          refine Nat.pos_of_ne_zero fun h0 => ?_
          rw [h0, mul_zero] at hmul
          omega
        have hcop_dm : d.Coprime (x.2 / d) := sqfree_coprime_of_mul (hmul.symm ▸ hmsq)
        have hcop_am : x.1.Coprime (x.2 / d) := hcop_dm.coprime_dvd_left ha_dvd
        exact (gf_mul_of_coprime ha_pos.ne' hq_pos.ne' hcop_am).symm
      rw [← Finset.sum_product']
      rw [Finset.sum_congr rfl hterm2]
      let φ : ℕ × ℕ → ℕ := fun x => x.1 * (x.2 / d)
      have hmaps : ∀ x ∈ d.divisors ×ˢ Fm, φ x ∈ D := by
        intro x hx
        obtain ⟨hxa, hxm⟩ := Finset.mem_product.mp hx
        have ha_dvd : x.1 ∣ d := Nat.dvd_of_mem_divisors hxa
        have hmD := (Finset.mem_filter.mp hxm).1
        have hdm := (Finset.mem_filter.mp hxm).2
        have hdvd_m : φ x ∣ x.2 := by
          dsimp [φ]
          conv_rhs => rw [← Nat.mul_div_cancel' hdm]
          exact mul_dvd_mul_right ha_dvd (x.2 / d)
        exact hD_dvd x.2 hmD (φ x) hdvd_m
      have hinj : Set.InjOn φ ↑(d.divisors ×ˢ Fm) := by
        intro x hx y hy hxy
        obtain ⟨hxa, hxm⟩ := Finset.mem_product.mp hx
        obtain ⟨hya, hym⟩ := Finset.mem_product.mp hy
        have ha_dvd : x.1 ∣ d := Nat.dvd_of_mem_divisors hxa
        have hb_dvd : y.1 ∣ d := Nat.dvd_of_mem_divisors hya
        have hmD := (Finset.mem_filter.mp hxm).1
        have hdm := (Finset.mem_filter.mp hxm).2
        have hmD' := (Finset.mem_filter.mp hym).1
        have hdm' := (Finset.mem_filter.mp hym).2
        have hcop_x : d.Coprime (x.2 / d) :=
          sqfree_coprime_of_mul ((Nat.mul_div_cancel' hdm).symm ▸ (hD_info x.2 hmD).2.2.1)
        have hcop_y : d.Coprime (y.2 / d) :=
          sqfree_coprime_of_mul ((Nat.mul_div_cancel' hdm').symm ▸ (hD_info y.2 hmD').2.2.1)
        have hgcd_x : Nat.gcd (φ x) d = x.1 := by
          dsimp [φ]
          have h1 : Nat.gcd (x.1 * (x.2 / d)) d = Nat.gcd x.1 d :=
            Nat.Coprime.gcd_mul_right_cancel x.1 hcop_x.symm
          rw [h1, Nat.gcd_eq_left ha_dvd]
        have hgcd_y : Nat.gcd (φ y) d = y.1 := by
          dsimp [φ]
          have h1 : Nat.gcd (y.1 * (y.2 / d)) d = Nat.gcd y.1 d :=
            Nat.Coprime.gcd_mul_right_cancel y.1 hcop_y.symm
          rw [h1, Nat.gcd_eq_left hb_dvd]
        have h1eq : x.1 = y.1 := by rw [← hgcd_x, hxy, hgcd_y]
        have ha_pos : 0 < x.1 := Nat.pos_of_dvd_of_pos ha_dvd hd_pos
        have hqeq : x.2 / d = y.2 / d := by
          dsimp [φ] at hxy
          rw [h1eq] at hxy
          exact Nat.eq_of_mul_eq_mul_left (h1eq ▸ ha_pos) hxy
        have h2eq : x.2 = y.2 := by
          rw [← Nat.mul_div_cancel' hdm, ← Nat.mul_div_cancel' hdm', hqeq]
        exact Prod.ext h1eq h2eq
      calc
        ∑ x ∈ d.divisors ×ˢ Fm, gf (φ x)
            = ∑ r ∈ (d.divisors ×ˢ Fm).image φ, gf r :=
          (Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)).symm
        _ ≤ ∑ r ∈ D, gf r := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun r hr _ => le_of_lt (gf_pos (hD_info r hr).2.2.2.2))
          intro r hr
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
          exact hmaps x hx
    have hnonneg : 0 ≤ (∑ a ∈ d.divisors, gf a) * (∑ m ∈ Fm, gf (m / d)) := by
      refine mul_nonneg ?_ ?_
      · exact Finset.sum_nonneg fun a ha =>
          le_of_lt (gf_pos (hd2.coprime_dvd_left (Nat.dvd_of_mem_divisors ha)))
      · refine Finset.sum_nonneg fun m hm => ?_
        have hmD := (Finset.mem_filter.mp hm).1
        have hdm := (Finset.mem_filter.mp hm).2
        have hq_dvd : m / d ∣ m := ⟨d, by rw [mul_comm, Nat.mul_div_cancel' hdm]⟩
        exact le_of_lt (gf_pos ((hD_info m hmD).2.2.2.2.coprime_dvd_left hq_dvd))
    rw [abs_mul, abs_div, abs_muf, abs_of_pos hG_pos, abs_of_nonneg hnonneg, one_div_mul_eq_div]
    exact (div_le_one hG_pos).mpr hsum_le
  · -- Quadratic form Q(lam) = 1 / G
    have hlin : ∀ r ∈ D, ∑ d ∈ D.filter (fun d => r ∣ d), lam d * hf d = y r := by
      intro r hr
      have hterm_d : ∀ d ∈ D.filter (fun d => r ∣ d),
          lam d * hf d = ∑ m ∈ D.filter (fun m => d ∣ m), muf (m / d) * y m := by
        intro d hd
        have hdD := (Finset.mem_filter.mp hd).1
        have hne : hf d ≠ 0 := (hf_pos (hD_info d hdD).1).ne'
        dsimp [lam]
        rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      rw [Finset.sum_congr rfl hterm_d]
      -- Swap sum over d (r ∣ d) and m (d ∣ m)
      have hswap :
          ∑ d ∈ D.filter (fun d => r ∣ d), ∑ m ∈ D.filter (fun m => d ∣ m), muf (m / d) * y m =
          ∑ m ∈ D.filter (fun m => r ∣ m), (∑ a ∈ (m / r).divisors, muf a) * y m := by
        -- Rewrite via sigma/product on D ×ˢ D with indicator
        have hL :
            ∑ d ∈ D.filter (fun d => r ∣ d), ∑ m ∈ D.filter (fun m => d ∣ m), muf (m / d) * y m =
            ∑ d ∈ D, ∑ m ∈ D, if r ∣ d ∧ d ∣ m then muf (m / d) * y m else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun d _ => ?_
          by_cases hrd : r ∣ d
          · rw [if_pos hrd, Finset.sum_filter]
            refine Finset.sum_congr rfl fun m _ => by simp [hrd]
          · rw [if_neg hrd]
            symm
            exact Finset.sum_eq_zero fun m _ => by simp [hrd]
        have hR :
            ∑ m ∈ D.filter (fun m => r ∣ m), (∑ a ∈ (m / r).divisors, muf a) * y m =
            ∑ m ∈ D, ∑ d ∈ D, if r ∣ d ∧ d ∣ m then muf (m / d) * y m else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun m hm => ?_
          by_cases hrm : r ∣ m
          · rw [if_pos hrm, Finset.sum_mul]
            rw [← Finset.sum_filter]
            obtain ⟨hm1, _, _, _, _⟩ := hD_info m hm
            obtain ⟨hr1, _, _, _, _⟩ := hD_info r hr
            have hq_ne : m / r ≠ 0 := by
              have hmul := Nat.mul_div_cancel' hrm
              intro h0; rw [h0, mul_zero] at hmul; omega
            refine Finset.sum_bij (fun a _ => m / a) ?_ ?_ ?_ ?_
            · intro a ha
              have ha_dvd : a ∣ m / r := Nat.dvd_of_mem_divisors ha
              have ha_dvd_m : a ∣ m := dvd_trans ha_dvd ⟨r, by rw [mul_comm, Nat.mul_div_cancel' hrm]⟩
              have hd_dvd_m : m / a ∣ m := Nat.div_dvd_of_dvd ha_dvd_m
              have hr_dvd_d : r ∣ m / a := by
                obtain ⟨c, hc⟩ := ha_dvd
                refine ⟨c, ?_⟩
                have h1 : a * (r * c) = m := by
                  calc
                    a * (r * c) = r * (a * c) := by ring
                    _ = r * (m / r) := by rw [← hc]
                    _ = m := Nat.mul_div_cancel' hrm
                have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ha_dvd_m hm1
                exact Nat.div_eq_of_eq_mul_right ha_pos h1.symm
              exact Finset.mem_filter.mpr ⟨hD_dvd m hm (m / a) hd_dvd_m, hr_dvd_d, hd_dvd_m⟩
            · intro a₁ ha₁ a₂ ha₂ heq
              have h1 : a₁ ∣ m := dvd_trans (Nat.dvd_of_mem_divisors ha₁)
                ⟨r, by rw [mul_comm, Nat.mul_div_cancel' hrm]⟩
              have h2 : a₂ ∣ m := dvd_trans (Nat.dvd_of_mem_divisors ha₂)
                ⟨r, by rw [mul_comm, Nat.mul_div_cancel' hrm]⟩
              have hd_pos : 0 < m / a₁ := by
                have hmul := Nat.mul_div_cancel' h1
                refine Nat.pos_of_ne_zero fun h0 => ?_; rw [h0, mul_zero] at hmul; omega
              have hmul1 : a₁ * (m / a₁) = m := Nat.mul_div_cancel' h1
              have hmul2 : a₂ * (m / a₂) = m := Nat.mul_div_cancel' h2
              rw [heq] at hmul1
              have : a₁ * (m / a₂) = a₂ * (m / a₂) := hmul1.trans hmul2.symm
              exact Nat.eq_of_mul_eq_mul_right (heq ▸ hd_pos) this
            · intro d hd
              have hmem := Finset.mem_filter.mp hd
              have hrd := hmem.2.1
              have hdm := hmem.2.2
              refine ⟨m / d, ?_, ?_⟩
              · rw [Nat.mem_divisors]
                refine ⟨?_, hq_ne⟩
                obtain ⟨c, hc⟩ := hrd
                refine ⟨c, ?_⟩
                have hd_pos : 0 < d := (hD_info d hmem.1).1
                have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdm
                have h1 : r * ((m / d) * c) = m := by
                  calc
                    r * ((m / d) * c) = (r * c) * (m / d) := by ring
                    _ = d * (m / d) := by rw [← hc]
                    _ = m := hmul
                exact Nat.div_eq_of_eq_mul_right hr1 h1.symm
              · exact Nat.div_div_self hdm (by omega)
            · intro a ha
              have ha_dvd : a ∣ m := dvd_trans (Nat.dvd_of_mem_divisors ha)
                ⟨r, by rw [mul_comm, Nat.mul_div_cancel' hrm]⟩
              rw [Nat.div_div_self ha_dvd (by omega)]
          · rw [if_neg hrm]
            symm
            exact Finset.sum_eq_zero fun d _ => by
              rw [if_neg]
              rintro ⟨hrd, hdm⟩
              exact hrm (dvd_trans hrd hdm)
        rw [hL, Finset.sum_comm, ← hR]
      rw [hswap]
      have hterm_m : ∀ m ∈ D.filter (fun m => r ∣ m),
          (∑ a ∈ (m / r).divisors, muf a) * y m = if m = r then y r else 0 := by
        intro m hm
        have hmD := (Finset.mem_filter.mp hm).1
        have hrm := (Finset.mem_filter.mp hm).2
        have hq_dvd : m / r ∣ m := ⟨r, by rw [mul_comm, Nat.mul_div_cancel' hrm]⟩
        have hq_sq : Squarefree (m / r) := (hD_info m hmD).2.2.1.squarefree_of_dvd hq_dvd
        rw [sum_divisors_muf hq_sq]
        have hiff : m / r = 1 ↔ m = r := by
          constructor
          · intro h1
            have := Nat.mul_div_cancel' hrm
            rw [h1, mul_one] at this
            exact this.symm
          · intro h1
            subst h1
            exact Nat.div_self (hD_info m hmD).1
        by_cases hmr : m = r
        · rw [if_pos (hiff.mpr hmr), if_pos hmr, one_mul, hmr]
        · rw [if_neg (mt hiff.mp hmr), if_neg hmr, zero_mul]
      rw [Finset.sum_congr rfl hterm_m, Finset.sum_ite_eq']
      rw [if_pos (Finset.mem_filter.mpr ⟨hr, dvd_rfl⟩)]
    -- Expand Q(lam)
    have hexpand :
        ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * hf (Nat.lcm d₁ d₂) =
        ∑ r ∈ D, (gf r)⁻¹ * (∑ d ∈ D.filter (fun d => r ∣ d), lam d * hf d) ^ 2 := by
      have hstep1 :
          ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * hf (Nat.lcm d₁ d₂) =
          ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ r ∈ D,
            if r ∣ d₁ ∧ r ∣ d₂ then (gf r)⁻¹ * (lam d₁ * hf d₁) * (lam d₂ * hf d₂) else 0 := by
        refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
        obtain ⟨h1p, _, h1sq, _, h12⟩ := hD_info d₁ hd₁
        obtain ⟨h2p, _, _, _, _⟩ := hD_info d₂ hd₂
        rw [hf_lcm (by omega) (by omega)]
        have hgsq : Squarefree (Nat.gcd d₁ d₂) := h1sq.squarefree_of_dvd (Nat.gcd_dvd_left d₁ d₂)
        have hg2 : (Nat.gcd d₁ d₂).Coprime 2 := h12.coprime_dvd_left (Nat.gcd_dvd_left d₁ d₂)
        rw [inv_hf_eq_sum_divisors_inv_gf hgsq hg2, ← mul_assoc, ← mul_assoc, Finset.mul_sum]
        rw [← Finset.sum_filter]
        have hfilt : D.filter (fun r => r ∣ d₁ ∧ r ∣ d₂) = (Nat.gcd d₁ d₂).divisors := by
          ext r
          rw [Finset.mem_filter, Nat.mem_divisors]
          have hg_ne : Nat.gcd d₁ d₂ ≠ 0 := Nat.gcd_ne_zero_left (by omega)
          constructor
          · rintro ⟨_, h1, h2⟩
            exact ⟨Nat.dvd_gcd h1 h2, hg_ne⟩
          · rintro ⟨hrg, _⟩
            have h1 : r ∣ d₁ := hrg.trans (Nat.gcd_dvd_left d₁ d₂)
            have h2 : r ∣ d₂ := hrg.trans (Nat.gcd_dvd_right d₁ d₂)
            exact ⟨hD_dvd d₁ hd₁ r h1, h1, h2⟩
        rw [hfilt]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hstep1]
      trans ∑ r ∈ D, ∑ d₁ ∈ D, ∑ d₂ ∈ D,
          if r ∣ d₁ ∧ r ∣ d₂ then (gf r)⁻¹ * (lam d₁ * hf d₁) * (lam d₂ * hf d₂) else 0
      · trans ∑ d₁ ∈ D, ∑ r ∈ D, ∑ d₂ ∈ D,
            if r ∣ d₁ ∧ r ∣ d₂ then (gf r)⁻¹ * (lam d₁ * hf d₁) * (lam d₂ * hf d₂) else 0
        · exact Finset.sum_congr rfl fun d₁ _ => Finset.sum_comm
        · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        simp_rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun d₁ _ => ?_
        by_cases hr1 : r ∣ d₁
        · rw [if_pos hr1, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d₂ _ => ?_
          by_cases hr2 : r ∣ d₂
          · rw [if_pos hr2, if_pos ⟨hr1, hr2⟩]; ring
          · rw [if_neg hr2, if_neg (by tauto), mul_zero]
        · rw [if_neg hr1, Finset.sum_eq_zero (fun _ _ => by simp [hr1])]
    rw [hexpand]
    have hfin : ∀ r ∈ D,
        (gf r)⁻¹ * (∑ d ∈ D.filter (fun d => r ∣ d), lam d * hf d) ^ 2 = gf r / G ^ 2 := by
      intro r hr
      rw [hlin r hr]
      dsimp [y]
      have hgf_ne : gf r ≠ 0 := (gf_pos (hD_info r hr).2.2.2.2).ne'
      have hmu2 : muf r ^ 2 = 1 := by rw [sq, muf_sq]
      rw [div_pow, mul_pow, hmu2, one_mul]
      field_simp [hgf_ne, hG_pos.ne']
    rw [Finset.sum_congr rfl hfin, ← Finset.sum_div]
    change G / G ^ 2 = 1 / G
    field_simp [hG_pos.ne']

-- ### Part 4: Counting Roots of `n * (u * n + s) ≡ 0 (mod d)` via CRT

private def linPoly (u : ℕ) (s : ℤ) (n : ℕ) : ℤ :=
  (n : ℤ) * ((u : ℤ) * (n : ℤ) + s)

private lemma zmod_root_count_prime {p u : ℕ} {s : ℤ} [NeZero p] (hp : p.Prime)
    (hpu : ¬ p ∣ u) (hps : ¬ (p : ℤ) ∣ s) :
    (Finset.univ.filter fun x : ZMod p => x * ((u : ZMod p) * x + (s : ZMod p)) = 0).card = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hu0 : (u : ZMod p) ≠ 0 := by
    intro h
    exact hpu ((ZMod.natCast_eq_zero_iff u p).mp h)
  have hs0 : (s : ZMod p) ≠ 0 := by
    intro h
    exact hps ((ZMod.intCast_zmod_eq_zero_iff_dvd s p).mp h)
  let r : ZMod p := -((s : ZMod p) * (u : ZMod p)⁻¹)
  have hr0 : r ≠ 0 := by
    dsimp [r]
    simp [hs0, hu0]
  have hset : (Finset.univ.filter fun x : ZMod p =>
      x * ((u : ZMod p) * x + (s : ZMod p)) = 0) = {0, r} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, mul_eq_zero]
    constructor
    · rintro (rfl | h)
      · exact Or.inl rfl
      · right
        have h1 : (u : ZMod p) * x = -(s : ZMod p) := eq_neg_of_add_eq_zero_left h
        have h2 := congrArg (fun t => (u : ZMod p)⁻¹ * t) h1
        simp only [inv_mul_cancel_left₀ hu0] at h2
        dsimp [r]
        rw [h2]
        ring
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · right
        dsimp [r]
        rw [mul_neg, mul_comm (u : ZMod p), mul_assoc, inv_mul_cancel₀ hu0, mul_one, neg_add_cancel]
  rw [hset, Finset.card_pair hr0.symm]

private lemma zmod_filter_card_congr {a b u : ℕ} {s : ℤ} [NeZero a] [NeZero b] (h : a = b) :
    (Finset.univ.filter fun x : ZMod a => x * ((u : ZMod a) * x + (s : ZMod a)) = 0).card =
    (Finset.univ.filter fun x : ZMod b => x * ((u : ZMod b) * x + (s : ZMod b)) = 0).card := by
  subst h
  rfl

private lemma zmod_root_count_sqfree {d u : ℕ} {s : ℤ} [hd0 : NeZero d] (hd : Squarefree d)
    (hdu : d.Coprime u) (hds : ∀ p : ℕ, p.Prime → p ∣ d → ¬ (p : ℤ) ∣ s) :
    (Finset.univ.filter fun x : ZMod d => x * ((u : ZMod d) * x + (s : ZMod d)) = 0).card = wf d := by
  induction hn : d.primeFactors.card generalizing d hd0 with
  | zero =>
    have hd_ne : d ≠ 0 := hd.ne_zero
    have hd1 : d = 1 := by
      by_contra hne
      have hge2 : 2 ≤ d := by omega
      have hm : d.minFac ∈ d.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd d, hd_ne⟩
      have hpos : 0 < d.primeFactors.card := Finset.card_pos.mpr ⟨_, hm⟩
      omega
    subst hd1
    unfold wf
    have hfilt : (Finset.univ.filter fun x : ZMod 1 =>
        x * ((u : ZMod 1) * x + (s : ZMod 1)) = 0) = Finset.univ := by
      rw [Finset.filter_eq_self]
      intro x _
      rw [Subsingleton.elim x 0, zero_mul]
    rw [hfilt, Finset.card_univ, ZMod.card]
    simp
  | succ k ih =>
    have hnonempty : d.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp_mem⟩ := hnonempty
    have hp_info := Nat.mem_primeFactors.mp hp_mem
    have hp : p.Prime := hp_info.1
    have hpd : p ∣ d := hp_info.2.1
    let d' : ℕ := d / p
    have hmul : p * d' = d := Nat.mul_div_cancel' hpd
    have hsq' : Squarefree d' := hd.squarefree_of_dvd ⟨p, by rw [mul_comm, hmul]⟩
    have hd'_ne : d' ≠ 0 := hsq'.ne_zero
    have hcop : p.Coprime d' := sqfree_coprime_of_mul (hmul.symm ▸ hd)
    have hpf_eq : d.primeFactors = insert p d'.primeFactors := by
      rw [← hmul, Nat.primeFactors_mul hp.ne_zero hd'_ne, hp.primeFactors]
      ext q; simp
    have hp_not_d' : p ∉ d'.primeFactors := by
      intro hmem
      have hpd' : p ∣ d' := (Nat.mem_primeFactors.mp hmem).2.1
      have h1 : p ∣ Nat.gcd p d' := Nat.dvd_gcd dvd_rfl hpd'
      rw [hcop] at h1
      exact hp.not_dvd_one h1
    have hk' : d'.primeFactors.card = k := by
      rw [hpf_eq, Finset.card_insert_of_notMem hp_not_d'] at hn
      omega
    have hpu : ¬ p ∣ u := by
      intro hdiv
      have := Nat.dvd_gcd hpd hdiv
      rw [hdu] at this
      exact hp.not_dvd_one this
    have hps : ¬ (p : ℤ) ∣ s := hds p hp hpd
    have hd'u : d'.Coprime u := hdu.coprime_dvd_left ⟨p, by rw [mul_comm, hmul]⟩
    have hd's : ∀ q : ℕ, q.Prime → q ∣ d' → ¬ (q : ℤ) ∣ s :=
      fun q hq hqd' => hds q hq (dvd_trans hqd' ⟨p, by rw [mul_comm, hmul]⟩)
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero d' := ⟨hd'_ne⟩
    have : NeZero (p * d') := ⟨mul_ne_zero hp.ne_zero hd'_ne⟩
    have ih_d' := ih hsq' hd'u hd's hk'
    have hprime_p := zmod_root_count_prime hp hpu hps
    have hcrt_card :
        (Finset.univ.filter fun x : ZMod (p * d') =>
          x * ((u : ZMod (p * d')) * x + (s : ZMod (p * d'))) = 0).card =
        (Finset.univ.filter fun x : ZMod p =>
          x * ((u : ZMod p) * x + (s : ZMod p)) = 0).card *
        (Finset.univ.filter fun x : ZMod d' =>
          x * ((u : ZMod d') * x + (s : ZMod d')) = 0).card := by
      let e := ZMod.chineseRemainder hcop
      have hbij :
          (Finset.univ.filter fun x : ZMod (p * d') =>
            x * ((u : ZMod (p * d')) * x + (s : ZMod (p * d'))) = 0).card =
          ((Finset.univ.filter fun x : ZMod p =>
            x * ((u : ZMod p) * x + (s : ZMod p)) = 0) ×ˢ
           (Finset.univ.filter fun x : ZMod d' =>
            x * ((u : ZMod d') * x + (s : ZMod d')) = 0)).card := by
        refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
        · intro x hx
          have hx0 : x * ((u : ZMod (p * d')) * x + (s : ZMod (p * d'))) = 0 :=
            (Finset.mem_filter.mp hx).2
          have he0 : e (x * ((u : ZMod (p * d')) * x + (s : ZMod (p * d')))) = (0, 0) := by
            rw [hx0, map_zero]; rfl
          have he1 : (e x).1 * ((u : ZMod p) * (e x).1 + (s : ZMod p)) = 0 := by
            have := congrArg Prod.fst he0
            simpa only [map_mul, map_add, map_natCast, map_intCast, Prod.fst_mul, Prod.fst_add,
              Prod.fst_natCast, Prod.fst_intCast] using this
          have he2 : (e x).2 * ((u : ZMod d') * (e x).2 + (s : ZMod d')) = 0 := by
            have := congrArg Prod.snd he0
            simpa only [map_mul, map_add, map_natCast, map_intCast, Prod.snd_mul, Prod.snd_add,
              Prod.snd_natCast, Prod.snd_intCast] using this
          rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
          exact ⟨⟨Finset.mem_univ _, he1⟩, ⟨Finset.mem_univ _, he2⟩⟩
        · intro x _ y _ hxy
          exact e.injective hxy
        · intro y hy
          obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp hy
          refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          apply e.injective
          simp only [map_mul, map_add, map_natCast, map_intCast, map_zero, e.apply_symm_apply]
          exact Prod.ext (Finset.mem_filter.mp hy1).2 (Finset.mem_filter.mp hy2).2
      rw [hbij, Finset.card_product]
    have hwf_eq : wf d = 2 * wf d' := by
      unfold wf
      rw [hpf_eq, Finset.card_insert_of_notMem hp_not_d', pow_succ, mul_comm]
    have hcard_eq := zmod_filter_card_congr (u := u) (s := s) hmul.symm
    rw [hcard_eq, hcrt_card, hprime_p, ih_d', hwf_eq]

private lemma range_root_count_sqfree {d u : ℕ} {s : ℤ} (hd : Squarefree d)
    (hdu : d.Coprime u) (hds : ∀ p : ℕ, p.Prime → p ∣ d → ¬ (p : ℤ) ∣ s) :
    ((Finset.range d).filter fun n => (d : ℤ) ∣ linPoly u s n).card = wf d := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  have : NeZero d := ⟨hd.ne_zero⟩
  rw [← zmod_root_count_sqfree hd hdu hds]
  refine Finset.card_bij (fun n _ => (n : ZMod d)) ?_ ?_ ?_
  · intro n hn
    have hmem := Finset.mem_filter.mp hn
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have h0 : ((linPoly u s n : ℤ) : ZMod d) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr hmem.2
    simpa [linPoly] using h0
  · intro a ha b hb hab
    have ha_lt : a < d := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hb_lt : b < d := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have h1 := congrArg ZMod.val hab
    rw [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at h1
    exact h1
  · intro x hx
    refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt x, ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hx0 := (Finset.mem_filter.mp hx).2
    simpa [linPoly, ZMod.natCast_zmod_val] using hx0

private lemma linPoly_dvd_mod_iff (d u : ℕ) (s : ℤ) (n : ℕ) :
    ((d : ℤ) ∣ linPoly u s n) ↔ ((d : ℤ) ∣ linPoly u s (n % d)) := by
  by_cases hd : d = 0
  · subst hd; simp
  have hmod : ((n % d : ℕ) : ZMod d) = (n : ZMod d) := ZMod.natCast_mod n d
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [linPoly, Int.cast_mul, Int.cast_add, Int.cast_natCast, hmod]

private lemma interval_root_count_err {d u X : ℕ} {s : ℤ} (hd : Squarefree d)
    (hdu : d.Coprime u) (hds : ∀ p : ℕ, p.Prime → p ∣ d → ¬ (p : ℤ) ∣ s) :
    |(((Finset.Icc 1 X).filter fun n => (d : ℤ) ∣ linPoly u s n).card : ℚ) -
      (X : ℚ) * hf d| ≤ (wf d : ℚ) := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  let q : ℕ := X / d
  let r : ℕ := X % d
  have hX : q * d + r = X := by
    have := Nat.div_add_mod X d
    dsimp [q, r]
    linarith
  have hr_lt : r < d := Nat.mod_lt X hd_pos
  -- Each block Icc (k*d + 1) ((k+1)*d) has exact count wf d
  have hblock : ∀ k : ℕ,
      ((Finset.Icc (k * d + 1) ((k + 1) * d)).filter fun n => (d : ℤ) ∣ linPoly u s n).card =
        wf d := by
    intro k
    rw [← range_root_count_sqfree hd hdu hds]
    refine Finset.card_bij (fun n _ => n % d) ?_ ?_ ?_
    · intro n hn
      have hmem := Finset.mem_filter.mp hn
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.mod_lt n hd_pos, (linPoly_dvd_mod_iff d u s n).mp hmem.2⟩
    · intro a ha b hb hab
      have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
      have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
      have ha_div : a / d = if a = (k + 1) * d then k + 1 else k := by
        by_cases h : a = (k + 1) * d
        · rw [if_pos h, h, Nat.mul_div_cancel _ hd_pos]
        · rw [if_neg h]
          have h1 : k * d ≤ a := by omega
          have h2 : a < (k + 1) * d := by omega
          exact le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hd_pos).mpr h2))
            ((Nat.le_div_iff_mul_le hd_pos).mpr h1)
      have hb_div : b / d = if b = (k + 1) * d then k + 1 else k := by
        by_cases h : b = (k + 1) * d
        · rw [if_pos h, h, Nat.mul_div_cancel _ hd_pos]
        · rw [if_neg h]
          have h1 : k * d ≤ b := by omega
          have h2 : b < (k + 1) * d := by omega
          exact le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hd_pos).mpr h2))
            ((Nat.le_div_iff_mul_le hd_pos).mpr h1)
      have ha_eq : a = (k + 1) * d ↔ a % d = 0 := by
        constructor
        · intro h; rw [h, Nat.mul_mod_left]
        · intro h
          have hda := Nat.div_add_mod a d
          rw [h, add_zero] at hda
          by_cases hne : a = (k + 1) * d
          · exact hne
          · rw [if_neg hne] at ha_div
            rw [ha_div, mul_comm] at hda
            omega
      have hb_eq : b = (k + 1) * d ↔ b % d = 0 := by
        constructor
        · intro h; rw [h, Nat.mul_mod_left]
        · intro h
          have hdb := Nat.div_add_mod b d
          rw [h, add_zero] at hdb
          by_cases hne : b = (k + 1) * d
          · exact hne
          · rw [if_neg hne] at hb_div
            rw [hb_div, mul_comm] at hdb
            omega
      have hdiv_eq : a / d = b / d := by
        rw [ha_div, hb_div]
        by_cases h0 : a % d = 0
        · rw [if_pos (ha_eq.mpr h0), if_pos (hb_eq.mpr (hab ▸ h0))]
        · rw [if_neg (mt ha_eq.mp h0), if_neg (mt hb_eq.mp (hab ▸ h0))]
      have ha' := Nat.div_add_mod a d
      have hb' := Nat.div_add_mod b d
      have hmul_eq : d * (a / d) = d * (b / d) := congrArg (d * ·) hdiv_eq
      omega
    · intro x hx
      have hmem := Finset.mem_filter.mp hx
      have hx_lt : x < d := Finset.mem_range.mp hmem.1
      let n : ℕ := if x = 0 then (k + 1) * d else k * d + x
      have hn_mod : n % d = x := by
        dsimp [n]
        split_ifs with h0
        · rw [h0, Nat.mul_mod_left]
        · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hx_lt]
      refine ⟨n, ?_, hn_mod⟩
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨?_, (linPoly_dvd_mod_iff d u s n).mpr (hn_mod.symm ▸ hmem.2)⟩
      dsimp [n]
      split_ifs with h0
      · constructor <;> nlinarith
      · constructor
        · omega
        · nlinarith
  -- Tail block has count ≤ wf d
  have htail :
      ((Finset.Icc (q * d + 1) X).filter fun n => (d : ℤ) ∣ linPoly u s n).card ≤ wf d := by
    rw [← range_root_count_sqfree hd hdu hds]
    refine Finset.card_le_card_of_injOn (fun n => n % d) ?_ ?_
    · intro n hn
      have hmem := Finset.mem_filter.mp hn
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.mod_lt n hd_pos, (linPoly_dvd_mod_iff d u s n).mp hmem.2⟩
    · intro a ha b hb hab
      have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
      have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
      have ha_lt : a < (q + 1) * d := by nlinarith
      have hb_lt : b < (q + 1) * d := by nlinarith
      have ha_div : a / d = q :=
        le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hd_pos).mpr ha_lt))
          ((Nat.le_div_iff_mul_le hd_pos).mpr (by omega))
      have hb_div : b / d = q :=
        le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hd_pos).mpr hb_lt))
          ((Nat.le_div_iff_mul_le hd_pos).mpr (by omega))
      have ha' := Nat.div_add_mod a d
      have hb' := Nat.div_add_mod b d
      have hmul_eq : d * (a / d) = d * (b / d) := by rw [ha_div, hb_div]
      dsimp only at hab
      rw [← ha', ← hb', hmul_eq, hab]
  -- Sum over q blocks + tail
  have hblocks_eq :
      ((Finset.Icc 1 (q * d)).filter fun n => (d : ℤ) ∣ linPoly u s n).card = q * wf d := by
    induction q with
    | zero => simp
    | succ q' ih =>
      have hsplit : Finset.Icc 1 ((q' + 1) * d) =
          Finset.Icc 1 (q' * d) ∪ Finset.Icc (q' * d + 1) ((q' + 1) * d) := by
        ext n
        simp only [Finset.mem_union, Finset.mem_Icc]
        constructor
        · intro ⟨h1, h2⟩
          by_cases hle : n ≤ q' * d
          · exact Or.inl ⟨h1, hle⟩
          · exact Or.inr ⟨by omega, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, h2.trans (Nat.mul_le_mul_right d (Nat.le_succ q'))⟩
          · exact ⟨by omega, h2⟩
      have hdisj : Disjoint (Finset.Icc 1 (q' * d)) (Finset.Icc (q' * d + 1) ((q' + 1) * d)) := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        have := (Finset.mem_Icc.mp h1).2
        have := (Finset.mem_Icc.mp h2).1
        omega
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), ih, hblock q']
      ring
  have hfull_split : Finset.Icc 1 X = Finset.Icc 1 (q * d) ∪ Finset.Icc (q * d + 1) X := by
    ext n
    simp only [Finset.mem_union, Finset.mem_Icc]
    constructor
    · intro ⟨h1, h2⟩
      by_cases hle : n ≤ q * d
      · exact Or.inl ⟨h1, hle⟩
      · exact Or.inr ⟨by omega, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, by omega⟩
      · exact ⟨by omega, h2⟩
  have hdisj_full : Disjoint (Finset.Icc 1 (q * d)) (Finset.Icc (q * d + 1) X) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    have := (Finset.mem_Icc.mp h1).2
    have := (Finset.mem_Icc.mp h2).1
    omega
  have hcard_eq :
      ((Finset.Icc 1 X).filter fun n => (d : ℤ) ∣ linPoly u s n).card =
      q * wf d + ((Finset.Icc (q * d + 1) X).filter fun n => (d : ℤ) ∣ linPoly u s n).card := by
    rw [hfull_split, Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj_full.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), hblocks_eq]
  have hlo : q * wf d ≤ ((Finset.Icc 1 X).filter fun n => (d : ℤ) ∣ linPoly u s n).card := by
    omega
  have hhi : ((Finset.Icc 1 X).filter fun n => (d : ℤ) ∣ linPoly u s n).card ≤ (q + 1) * wf d := by
    rw [hcard_eq]
    nlinarith
  have hlo_q : (q : ℚ) * (wf d : ℚ) ≤
      (((Finset.Icc 1 X).filter fun n => (d : ℤ) ∣ linPoly u s n).card : ℚ) := by
    exact_mod_cast hlo
  have hhi_q : (((Finset.Icc 1 X).filter fun n => (d : ℤ) ∣ linPoly u s n).card : ℚ) ≤
      ((q : ℚ) + 1) * (wf d : ℚ) := by
    exact_mod_cast hhi
  have hX_lo : (q : ℚ) * (d : ℚ) ≤ (X : ℚ) := by exact_mod_cast (show q * d ≤ X by omega)
  have hX_hi : (X : ℚ) ≤ ((q : ℚ) + 1) * (d : ℚ) := by
    have : X ≤ (q + 1) * d := by nlinarith
    exact_mod_cast this
  have hd_q : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd_pos
  have hXh_lo : (q : ℚ) * (wf d : ℚ) ≤ (X : ℚ) * hf d := by
    unfold hf
    rw [mul_div_assoc', le_div_iff₀ hd_q]
    have hwf0 : (0 : ℚ) ≤ (wf d : ℚ) := by positivity
    nlinarith
  have hXh_hi : (X : ℚ) * hf d ≤ ((q : ℚ) + 1) * (wf d : ℚ) := by
    unfold hf
    rw [mul_div_assoc', div_le_iff₀ hd_q]
    have hwf0 : (0 : ℚ) ≤ (wf d : ℚ) := by positivity
    nlinarith
  rw [abs_le]
  constructor <;> linarith

-- ### Part 5: Lower Bound on `G(z)` via Dyadic Harmonic Sum

private lemma harmonic_dyadic_lower (r : ℕ) :
    (r : ℚ) / 2 ≤ ∑ m ∈ Finset.Icc (1 : ℕ) (2 ^ r), (1 : ℚ) / (m : ℚ) := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    have hsplit : Finset.Icc (1 : ℕ) (2 ^ (r + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ r) ∪ Finset.Icc (2 ^ r + 1) (2 ^ (r + 1)) := by
      ext m
      simp only [Finset.mem_union, Finset.mem_Icc]
      have h2 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ, mul_comm]
      have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
      omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ r)) (Finset.Icc (2 ^ r + 1) (2 ^ (r + 1))) := by
      rw [Finset.disjoint_left]
      intro m h1 h2
      have := (Finset.mem_Icc.mp h1).2
      have := (Finset.mem_Icc.mp h2).1
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail : (1 : ℚ) / 2 ≤ ∑ m ∈ Finset.Icc (2 ^ r + 1 : ℕ) (2 ^ (r + 1)), (1 : ℚ) / (m : ℚ) := by
      have hcard : (Finset.Icc (2 ^ r + 1 : ℕ) (2 ^ (r + 1))).card = 2 ^ r := by
        rw [Nat.card_Icc]
        have : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ, mul_comm]
        omega
      calc
        (1 : ℚ) / 2 = ((2 ^ r : ℕ) : ℚ) * ((1 : ℚ) / ((2 ^ (r + 1) : ℕ) : ℚ)) := by
          push_cast; rw [pow_succ]; field_simp
        _ = ∑ _m ∈ Finset.Icc (2 ^ r + 1 : ℕ) (2 ^ (r + 1)),
              (1 : ℚ) / ((2 ^ (r + 1) : ℕ) : ℚ) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ ≤ ∑ m ∈ Finset.Icc (2 ^ r + 1 : ℕ) (2 ^ (r + 1)), (1 : ℚ) / (m : ℚ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hI := Finset.mem_Icc.mp hm
          have hm_pos : (0 : ℚ) < (m : ℚ) := by
            have : 0 < m := by omega
            exact_mod_cast this
          have hm_le : (m : ℚ) ≤ ((2 ^ (r + 1) : ℕ) : ℚ) := by exact_mod_cast hI.2
          exact one_div_le_one_div_of_le hm_pos hm_le
    push_cast
    linarith

private lemma coprime_harmonic_lower {M Y r : ℕ} (hM : 1 ≤ M) (hMY : M * 2 ^ r ≤ Y) :
    (r : ℚ) / (2 * (M : ℚ)) ≤
      ∑ a ∈ (Finset.Icc (1 : ℕ) Y).filter (fun a => a.Coprime M), (1 : ℚ) / (a : ℚ) := by
  let H := (Finset.Icc (1 : ℕ) Y).filter (fun a => a.Coprime M)
  let φ : ℕ → ℕ := fun m => M * (m - 1) + 1
  have hmaps : ∀ m ∈ Finset.Icc (1 : ℕ) (2 ^ r), φ m ∈ H := by
    intro m hm
    have hI := Finset.mem_Icc.mp hm
    dsimp [H, φ]
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · have h1 : M * (m - 1) + 1 ≤ M * m := by
        have : M * m = M * (m - 1) + M := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega]
          ring
        omega
      exact h1.trans ((Nat.mul_le_mul_left M hI.2).trans hMY)
    · rw [Nat.coprime_iff_gcd_eq_one]
      have h1 : Nat.gcd (M * (m - 1) + 1) M ∣ M * (m - 1) + 1 := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd (M * (m - 1) + 1) M ∣ M * (m - 1) :=
        dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
      exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right h2).mp h1)
  have hinj : Set.InjOn φ ↑(Finset.Icc (1 : ℕ) (2 ^ r)) := by
    intro a ha b hb hab
    have ha1 := (Finset.mem_Icc.mp ha).1
    have hb1 := (Finset.mem_Icc.mp hb).1
    dsimp [φ] at hab
    have h1 : M * (a - 1) = M * (b - 1) := by omega
    have h2 : a - 1 = b - 1 := Nat.eq_of_mul_eq_mul_left hM h1
    omega
  have hsum_img :
      (1 / (M : ℚ)) * ∑ m ∈ Finset.Icc (1 : ℕ) (2 ^ r), (1 : ℚ) / (m : ℚ) ≤
        ∑ a ∈ (Finset.Icc (1 : ℕ) (2 ^ r)).image φ, (1 : ℚ) / (a : ℚ) := by
    rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab), Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have hI := Finset.mem_Icc.mp hm
    have hle : φ m ≤ M * m := by
      dsimp [φ]
      have : M * m = M * (m - 1) + M := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega]
        ring
      omega
    have hpos : (0 : ℚ) < (φ m : ℚ) := by
      dsimp [φ]; positivity
    have hle_q : (φ m : ℚ) ≤ (M : ℚ) * (m : ℚ) := by exact_mod_cast hle
    calc
      (1 / (M : ℚ)) * ((1 : ℚ) / (m : ℚ)) = (1 : ℚ) / ((M : ℚ) * (m : ℚ)) := by ring
      _ ≤ (1 : ℚ) / (φ m : ℚ) := one_div_le_one_div_of_le hpos hle_q
  have hsub : (Finset.Icc (1 : ℕ) (2 ^ r)).image φ ⊆ H := by
    intro a ha
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ha
    exact hmaps m hm
  have hle_H :
      ∑ a ∈ (Finset.Icc (1 : ℕ) (2 ^ r)).image φ, (1 : ℚ) / (a : ℚ) ≤
        ∑ a ∈ H, (1 : ℚ) / (a : ℚ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hM_pos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  calc
    (r : ℚ) / (2 * (M : ℚ)) = (1 / (M : ℚ)) * ((r : ℚ) / 2) := by ring
    _ ≤ (1 / (M : ℚ)) * ∑ m ∈ Finset.Icc (1 : ℕ) (2 ^ r), (1 : ℚ) / (m : ℚ) :=
      mul_le_mul_of_nonneg_left (harmonic_dyadic_lower r) (by positivity)
    _ ≤ ∑ a ∈ H, (1 : ℚ) / (a : ℚ) := hsum_img.trans hle_H

private lemma weighted_geom_prime_le {p : ℕ} (hp : 3 ≤ p) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, ((k + 1 : ℕ) : ℚ) / (p : ℚ) ^ k ≤ 2 / ((p : ℚ) - 2) := by
  let r : ℚ := (p : ℚ)⁻¹
  have hp_q : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_lt1 : r < 1 := by
    dsimp [r]
    exact (inv_lt_one₀ (by linarith)).mpr (by linarith)
  have h1mr : 0 < 1 - r := by linarith
  have hid : ∀ N : ℕ, (1 - r) ^ 2 * ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℕ) : ℚ) * r ^ k =
      1 - ((N + 2 : ℕ) : ℚ) * r ^ (N + 1) + ((N + 1 : ℕ) : ℚ) * r ^ (N + 2) := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.sum_range_one, zero_add, pow_zero, mul_one, Nat.cast_one,
        Nat.cast_ofNat, pow_one]
      ring
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have : r ^ (N + 1 + 2) = r ^ (N + 2) * r := pow_succ _ _
      have : r ^ (N + 1 + 1) = r ^ (N + 1) * r := pow_succ _ _
      push_cast
      ring
  have hsum0 : ∑ k ∈ Finset.range (K + 1), ((k + 1 : ℕ) : ℚ) * r ^ k ≤ 1 / (1 - r) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos h1mr), mul_comm]
    rw [hid K]
    have htail : ((K + 1 : ℕ) : ℚ) * r ^ (K + 2) ≤ ((K + 2 : ℕ) : ℚ) * r ^ (K + 1) := by
      have h1 : r ^ (K + 2) = r ^ (K + 1) * r := pow_succ r (K + 1)
      rw [h1]
      have hrp : 0 ≤ r ^ (K + 1) := pow_nonneg hr_pos.le _
      have hK : ((K + 1 : ℕ) : ℚ) ≤ ((K + 2 : ℕ) : ℚ) := by exact_mod_cast Nat.le_succ (K + 1)
      have hmul : ((K + 1 : ℕ) : ℚ) * (r ^ (K + 1) * r) ≤ ((K + 1 : ℕ) : ℚ) * r ^ (K + 1) := by
        have : r ^ (K + 1) * r ≤ r ^ (K + 1) * 1 := mul_le_mul_of_nonneg_left hr_lt1.le hrp
        rw [mul_one] at this
        exact mul_le_mul_of_nonneg_left this (by positivity)
      exact hmul.trans (mul_le_mul_of_nonneg_right hK hrp)
    linarith
  have hsplit : ∑ k ∈ Finset.range (K + 1), ((k + 1 : ℕ) : ℚ) * r ^ k =
      1 + ∑ k ∈ Finset.Icc 1 K, ((k + 1 : ℕ) : ℚ) / (p : ℚ) ^ k := by
    rw [Finset.sum_range_succ']
    simp only [zero_add, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    have hIcc : (Finset.range K).image (· + 1) = Finset.Icc 1 K := by
      ext k
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨a, ha, rfl⟩; omega
      · intro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
    rw [← hIcc, Finset.sum_image (fun _ _ _ _ h => by omega)]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [r]
    rw [div_eq_mul_inv, inv_pow]
  have hbound : 1 / (1 - r) ^ 2 - 1 ≤ 2 / ((p : ℚ) - 2) := by
    dsimp [r]
    have hp0 : (p : ℚ) ≠ 0 := by linarith
    have hpm1 : (p : ℚ) - 1 ≠ 0 := by linarith
    have hpm2 : (p : ℚ) - 2 ≠ 0 := by linarith
    have h1mr_eq : 1 - (p : ℚ)⁻¹ = ((p : ℚ) - 1) / (p : ℚ) := by field_simp [hp0]
    rw [h1mr_eq]
    have hdiff : 2 / ((p : ℚ) - 2) - (1 / (((p : ℚ) - 1) / (p : ℚ)) ^ 2 - 1) =
        (p : ℚ) / (((p : ℚ) - 2) * ((p : ℚ) - 1) ^ 2) := by
      field_simp [hp0, hpm1, hpm2]
      ring
    have hpos : 0 ≤ (p : ℚ) / (((p : ℚ) - 2) * ((p : ℚ) - 1) ^ 2) := by
      have h1 : (0 : ℚ) < (p : ℚ) - 2 := by linarith
      have h2 : (0 : ℚ) < ((p : ℚ) - 1) ^ 2 := by positivity
      exact div_nonneg (by linarith) (mul_pos h1 h2).le
    linarith
  linarith

private lemma sum_biUnion_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℚ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ u.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ u.biUnion t, f b := by
      have h1 := Finset.sum_union_inter (s₁ := t a) (s₂ := u.biUnion t) (f := f)
      have h2 : 0 ≤ ∑ b ∈ t a ∩ u.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith
    linarith

private lemma pairs_fiber_sum_le (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime ∧ 3 ≤ p) :
    ∀ (P : Finset (ℕ × ℕ)),
      (∀ x ∈ P, 0 < x.1 ∧ 0 < x.2 ∧ (x.1 * x.2).primeFactors = F) →
      ∑ x ∈ P, (1 : ℚ) / ((x.1 * x.2 : ℕ) : ℚ) ≤
        ∏ p ∈ F, (2 : ℚ) / ((p : ℚ) - 2) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro P hP
    have hsub : P ⊆ {(1, 1)} := by
      intro x hx
      obtain ⟨h1, h2, hpf⟩ := hP x hx
      rw [Finset.mem_singleton]
      have hmul1 : x.1 * x.2 = 1 := by
        by_contra hne
        have hpos : 0 < x.1 * x.2 := Nat.mul_pos h1 h2
        have hge2 : 2 ≤ x.1 * x.2 := by omega
        have hm : (x.1 * x.2).minFac ∈ (x.1 * x.2).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩
        rw [hpf] at hm
        exact Finset.notMem_empty _ hm
      have hx1 : x.1 = 1 := by nlinarith
      have hx2 : x.2 = 1 := by nlinarith
      exact Prod.ext hx1 hx2
    calc
      ∑ x ∈ P, (1 : ℚ) / ((x.1 * x.2 : ℕ) : ℚ)
          ≤ ∑ x ∈ ({(1, 1)} : Finset (ℕ × ℕ)), (1 : ℚ) / ((x.1 * x.2 : ℕ) : ℚ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
      _ = ∏ p ∈ (∅ : Finset ℕ), (2 : ℚ) / ((p : ℚ) - 2) := by simp
  | @insert p s hps ih =>
    intro P hP
    have hp : p.Prime := (hF p (Finset.mem_insert_self p s)).1
    have hp3 : 3 ≤ p := (hF p (Finset.mem_insert_self p s)).2
    have hsF : ∀ q ∈ s, q.Prime ∧ 3 ≤ q := fun q hq => hF q (Finset.mem_insert_of_mem hq)
    set K : ℕ := P.sup (fun x => (x.1 * x.2).factorization p)
    let splitX : ℕ × ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun x =>
      ((x.1.factorization p, x.2.factorization p),
       (x.1 / p ^ (x.1.factorization p), x.2 / p ^ (x.2.factorization p)))
    let P' : Finset (ℕ × ℕ) := P.image (fun x => (splitX x).2)
    let Eset : Finset (ℕ × ℕ) :=
      (Finset.Icc 1 K).biUnion fun k => (Finset.range (k + 1)).image fun e₁ => (e₁, k - e₁)
    have hP' : ∀ y ∈ P', 0 < y.1 ∧ 0 < y.2 ∧ (y.1 * y.2).primeFactors = s := by
      intro y hy
      obtain ⟨x, hxP, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨h1, h2, hpf⟩ := hP x hxP
      dsimp [splitX]
      have hm1 : p ^ (x.1.factorization p) * (x.1 / p ^ (x.1.factorization p)) = x.1 :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd x.1 p)
      have hm2 : p ^ (x.2.factorization p) * (x.2 / p ^ (x.2.factorization p)) = x.2 :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd x.2 p)
      have hy1 : 0 < x.1 / p ^ (x.1.factorization p) := by
        refine Nat.pos_of_ne_zero fun h0 => ?_; rw [h0, mul_zero] at hm1; omega
      have hy2 : 0 < x.2 / p ^ (x.2.factorization p) := by
        refine Nat.pos_of_ne_zero fun h0 => ?_; rw [h0, mul_zero] at hm2; omega
      have hnd1 : ¬ p ∣ x.1 / p ^ (x.1.factorization p) := by
        intro hdiv
        have hpow : p ^ (x.1.factorization p + 1) ∣ x.1 := by
          rw [pow_succ]
          conv_rhs => rw [← hm1]
          exact mul_dvd_mul_left _ hdiv
        have := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpow
        omega
      have hnd2 : ¬ p ∣ x.2 / p ^ (x.2.factorization p) := by
        intro hdiv
        have hpow : p ^ (x.2.factorization p + 1) ∣ x.2 := by
          rw [pow_succ]
          conv_rhs => rw [← hm2]
          exact mul_dvd_mul_left _ hdiv
        have := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpow
        omega
      refine ⟨hy1, hy2, ?_⟩
      have hprod_eq : p ^ (x.1.factorization p + x.2.factorization p) *
          ((x.1 / p ^ (x.1.factorization p)) * (x.2 / p ^ (x.2.factorization p))) = x.1 * x.2 := by
        rw [pow_add]
        calc
          p ^ x.1.factorization p * p ^ x.2.factorization p *
              (x.1 / p ^ x.1.factorization p * (x.2 / p ^ x.2.factorization p))
              = (p ^ x.1.factorization p * (x.1 / p ^ x.1.factorization p)) *
                (p ^ x.2.factorization p * (x.2 / p ^ x.2.factorization p)) := by ring
          _ = x.1 * x.2 := by rw [hm1, hm2]
      ext q
      constructor
      · intro hq
        have hqi := Nat.mem_primeFactors.mp hq
        have hqdvd : q ∣ x.1 * x.2 :=
          dvd_trans hqi.2.1 ⟨p ^ (x.1.factorization p + x.2.factorization p),
            hprod_eq.symm.trans (mul_comm _ _)⟩
        have hqins : q ∈ insert p s :=
          hpf ▸ Nat.mem_primeFactors.mpr ⟨hqi.1, hqdvd, by positivity⟩
        rcases Finset.mem_insert.mp hqins with rfl | hqs
        · rcases hp.dvd_mul.mp hqi.2.1 with h | h
          · exact absurd h hnd1
          · exact absurd h hnd2
        · exact hqs
      · intro hqs
        have hqins : q ∈ (x.1 * x.2).primeFactors := by
          rw [hpf]; exact Finset.mem_insert_of_mem hqs
        have hqi := Nat.mem_primeFactors.mp hqins
        have hqne : q ≠ p := fun h => hps (h ▸ hqs)
        have hq_ndvd_pow : ¬ q ∣ p ^ (x.1.factorization p + x.2.factorization p) := by
          intro hdiv
          have hqp : q ∣ p := hqi.1.dvd_of_dvd_pow hdiv
          exact hqne ((hp.eq_one_or_self_of_dvd q hqp).resolve_left hqi.1.ne_one)
        rw [← hprod_eq] at hqi
        have hq_dvd_y : q ∣ (x.1 / p ^ x.1.factorization p) * (x.2 / p ^ x.2.factorization p) :=
          (hqi.1.dvd_mul.mp hqi.2.1).resolve_left hq_ndvd_pow
        exact Nat.mem_primeFactors.mpr ⟨hqi.1, hq_dvd_y, by positivity⟩
    have hmaps : ∀ x ∈ P, splitX x ∈ Eset ×ˢ P' := by
      intro x hxP
      obtain ⟨h1, h2, hpf⟩ := hP x hxP
      rw [Finset.mem_product]
      refine ⟨?_, Finset.mem_image.mpr ⟨x, hxP, rfl⟩⟩
      dsimp [Eset, splitX]
      rw [Finset.mem_biUnion]
      have hfac_add : (x.1 * x.2).factorization p = x.1.factorization p + x.2.factorization p := by
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
      have hpos_k : 1 ≤ (x.1 * x.2).factorization p := by
        have hp_in : p ∈ (x.1 * x.2).primeFactors := by rw [hpf]; exact Finset.mem_insert_self p s
        exact hp.factorization_pos_of_dvd (by positivity) (Nat.mem_primeFactors.mp hp_in).2.1
      have hle_K : (x.1 * x.2).factorization p ≤ K :=
        Finset.le_sup (f := fun x => (x.1 * x.2).factorization p) hxP
      refine ⟨(x.1 * x.2).factorization p, Finset.mem_Icc.mpr ⟨hpos_k, hle_K⟩, ?_⟩
      rw [Finset.mem_image]
      refine ⟨x.1.factorization p, Finset.mem_range.mpr (by omega), ?_⟩
      exact Prod.ext rfl (by omega)
    have hinj : Set.InjOn splitX ↑P := by
      intro x _ y _ hxy
      dsimp [splitX] at hxy
      have h1 := congrArg (fun t => t.1.1) hxy
      have h2 := congrArg (fun t => t.1.2) hxy
      have h3 := congrArg (fun t => t.2.1) hxy
      have h4 := congrArg (fun t => t.2.2) hxy
      dsimp only at h1 h2 h3 h4
      have hx1 : x.1 = y.1 := by
        conv_lhs => rw [← Nat.mul_div_cancel' (Nat.ordProj_dvd x.1 p)]
        conv_rhs => rw [← Nat.mul_div_cancel' (Nat.ordProj_dvd y.1 p)]
        rw [h3, h1]
      have hx2 : x.2 = y.2 := by
        conv_lhs => rw [← Nat.mul_div_cancel' (Nat.ordProj_dvd x.2 p)]
        conv_rhs => rw [← Nat.mul_div_cancel' (Nat.ordProj_dvd y.2 p)]
        rw [h4, h2]
      exact Prod.ext hx1 hx2
    have hE_sum : ∑ e ∈ Eset, (1 : ℚ) / ((p : ℚ) ^ (e.1 + e.2)) ≤ (2 : ℚ) / ((p : ℚ) - 2) := by
      have h1 : ∑ e ∈ Eset, (1 : ℚ) / ((p : ℚ) ^ (e.1 + e.2)) ≤
          ∑ k ∈ Finset.Icc 1 K, ∑ e ∈ (Finset.range (k + 1)).image (fun e₁ => (e₁, k - e₁)),
            (1 : ℚ) / ((p : ℚ) ^ (e.1 + e.2)) := by
        dsimp [Eset]
        exact sum_biUnion_le _ _ _ (fun _ => by positivity)
      have h2 : ∀ k ∈ Finset.Icc 1 K,
          ∑ e ∈ (Finset.range (k + 1)).image (fun e₁ => (e₁, k - e₁)),
            (1 : ℚ) / ((p : ℚ) ^ (e.1 + e.2)) = ((k + 1 : ℕ) : ℚ) / (p : ℚ) ^ k := by
        intro k _
        rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1)]
        have hcongr : ∀ e₁ ∈ Finset.range (k + 1),
            (1 : ℚ) / ((p : ℚ) ^ (e₁ + (k - e₁))) = (1 : ℚ) / (p : ℚ) ^ k := by
          intro e₁ he₁
          have := Finset.mem_range.mp he₁
          rw [Nat.add_sub_cancel' (by omega)]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      calc
        ∑ e ∈ Eset, (1 : ℚ) / ((p : ℚ) ^ (e.1 + e.2))
            ≤ ∑ k ∈ Finset.Icc 1 K, ((k + 1 : ℕ) : ℚ) / (p : ℚ) ^ k := by
          rw [← Finset.sum_congr rfl h2]
          exact h1
        _ ≤ 2 / ((p : ℚ) - 2) := weighted_geom_prime_le hp3 K
    have hval : ∀ x ∈ P,
        (1 : ℚ) / ((x.1 * x.2 : ℕ) : ℚ) =
        ((1 : ℚ) / ((p : ℚ) ^ ((splitX x).1.1 + (splitX x).1.2))) *
        ((1 : ℚ) / (((splitX x).2.1 * (splitX x).2.2 : ℕ) : ℚ)) := by
      intro x _
      dsimp [splitX]
      have hm1 := Nat.mul_div_cancel' (Nat.ordProj_dvd x.1 p)
      have hm2 := Nat.mul_div_cancel' (Nat.ordProj_dvd x.2 p)
      have hprod_eq : x.1 * x.2 = p ^ (x.1.factorization p + x.2.factorization p) *
          ((x.1 / p ^ x.1.factorization p) * (x.2 / p ^ x.2.factorization p)) := by
        rw [pow_add]
        calc
          x.1 * x.2 = (p ^ x.1.factorization p * (x.1 / p ^ x.1.factorization p)) *
              (p ^ x.2.factorization p * (x.2 / p ^ x.2.factorization p)) := by rw [hm1, hm2]
          _ = _ := by ring
      rw [hprod_eq]
      push_cast
      ring
    calc
      ∑ x ∈ P, (1 : ℚ) / ((x.1 * x.2 : ℕ) : ℚ)
          = ∑ x ∈ P, ((1 : ℚ) / ((p : ℚ) ^ ((splitX x).1.1 + (splitX x).1.2))) *
              ((1 : ℚ) / (((splitX x).2.1 * (splitX x).2.2 : ℕ) : ℚ)) :=
        Finset.sum_congr rfl hval
      _ = ∑ z ∈ P.image splitX, ((1 : ℚ) / ((p : ℚ) ^ (z.1.1 + z.1.2))) *
              ((1 : ℚ) / ((z.2.1 * z.2.2 : ℕ) : ℚ)) :=
        (Finset.sum_image (f := fun z : (ℕ × ℕ) × (ℕ × ℕ) =>
          ((1 : ℚ) / ((p : ℚ) ^ (z.1.1 + z.1.2))) *
          ((1 : ℚ) / ((z.2.1 * z.2.2 : ℕ) : ℚ)))
          (fun x hx y hy hxy => hinj hx hy hxy)).symm
      _ ≤ ∑ z ∈ Eset ×ˢ P', ((1 : ℚ) / ((p : ℚ) ^ (z.1.1 + z.1.2))) *
              ((1 : ℚ) / ((z.2.1 * z.2.2 : ℕ) : ℚ)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        exact hmaps x hx
      _ = (∑ e ∈ Eset, (1 : ℚ) / ((p : ℚ) ^ (e.1 + e.2))) *
            (∑ y ∈ P', (1 : ℚ) / ((y.1 * y.2 : ℕ) : ℚ)) := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
      _ ≤ ((2 : ℚ) / ((p : ℚ) - 2)) * ∏ q ∈ s, (2 : ℚ) / ((q : ℚ) - 2) := by
        refine mul_le_mul hE_sum (ih hsF P' hP') (Finset.sum_nonneg fun _ _ => by positivity) ?_
        have : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3
        have : (0 : ℚ) < (p : ℚ) - 2 := by linarith
        positivity
      _ = ∏ q ∈ insert p s, (2 : ℚ) / ((q : ℚ) - 2) := by
        rw [Finset.prod_insert hps]

private lemma G_lower_bound {M z Y : ℕ} (hM2 : 2 ∣ M) (hY2 : Y ^ 2 ≤ z) :
    (∑ a ∈ (Finset.Icc 1 Y).filter (fun a => a.Coprime M), (1 : ℚ) / (a : ℚ)) ^ 2 ≤
      ∑ d ∈ (Finset.Icc 1 z).filter (fun d => Squarefree d ∧ d.Coprime M), gf d := by
  classical
  let H := (Finset.Icc 1 Y).filter (fun a => a.Coprime M)
  let D := (Finset.Icc 1 z).filter (fun d => Squarefree d ∧ d.Coprime M)
  let rad : ℕ × ℕ → ℕ := fun x => ∏ p ∈ (x.1 * x.2).primeFactors, p
  have hmaps : ∀ x ∈ H ×ˢ H, rad x ∈ D := by
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hx
    have h1m := Finset.mem_filter.mp h1
    have h2m := Finset.mem_filter.mp h2
    have h1I := Finset.mem_Icc.mp h1m.1
    have h2I := Finset.mem_Icc.mp h2m.1
    have hprod_pos : 0 < x.1 * x.2 := Nat.mul_pos h1I.1 h2I.1
    have hprod_le : x.1 * x.2 ≤ z := by
      have : x.1 * x.2 ≤ Y * Y := Nat.mul_le_mul h1I.2 h2I.2
      nlinarith
    have hrad_dvd : rad x ∣ x.1 * x.2 := Nat.prod_primeFactors_dvd (x.1 * x.2)
    have hrad_pos : 0 < rad x :=
      Finset.prod_pos fun p hp => (Nat.mem_primeFactors.mp hp).1.pos
    have hrad_le : rad x ≤ z := (Nat.le_of_dvd hprod_pos hrad_dvd).trans hprod_le
    have hrad_sq : Squarefree (rad x) := by
      dsimp [rad]
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hdvd
      have hpf : (∏ q ∈ (x.1 * x.2).primeFactors, q).primeFactors = (x.1 * x.2).primeFactors :=
        primeFactors_prod_of_primes fun q hq => (Nat.mem_primeFactors.mp hq).1
      -- Prove directly via prime factorizations
      have hfac : (∏ q ∈ (x.1 * x.2).primeFactors, q).factorization p ≤ 1 := by
        rw [Nat.factorization_prod (fun q hq => (Nat.mem_primeFactors.mp hq).1.ne_zero),
            Finsupp.finsetSum_apply]
        by_cases hmem : p ∈ (x.1 * x.2).primeFactors
        · rw [Finset.sum_eq_single p]
          · rw [hp.factorization_self]
          · intro q hq hqp
            have hq_pr := (Nat.mem_primeFactors.mp hq).1
            rw [hq_pr.factorization, Finsupp.single_eq_of_ne hqp.symm]
          · intro h; exact absurd hmem h
        · rw [Finset.sum_eq_zero]
          · omega
          · intro q hq
            have hq_pr := (Nat.mem_primeFactors.mp hq).1
            have hqp : q ≠ p := fun h => hmem (h ▸ hq)
            rw [hq_pr.factorization, Finsupp.single_eq_of_ne hqp.symm]
      have hge2 : 2 ≤ (∏ q ∈ (x.1 * x.2).primeFactors, q).factorization p := by
        have hsq : p ^ 2 ∣ ∏ q ∈ (x.1 * x.2).primeFactors, q := by simpa [sq] using hdvd
        exact (hp.pow_dvd_iff_le_factorization hrad_pos.ne').mp hsq
      omega
    have hcop : (rad x).Coprime M :=
      (h1m.2.mul_left h2m.2).coprime_dvd_left hrad_dvd
    dsimp [D]
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hrad_pos, hrad_le⟩, hrad_sq, hcop⟩
  calc
    (∑ a ∈ H, (1 : ℚ) / (a : ℚ)) ^ 2
        = ∑ x ∈ H ×ˢ H, (1 : ℚ) / ((x.1 * x.2 : ℕ) : ℚ) := by
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun x _ => ?_
      push_cast
      ring
    _ = ∑ d ∈ D, ∑ x ∈ (H ×ˢ H).filter (fun x => rad x = d),
          (1 : ℚ) / ((x.1 * x.2 : ℕ) : ℚ) :=
      (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ d ∈ D, gf d := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hd_m := Finset.mem_filter.mp hd
      have hd2 : d.Coprime 2 := hd_m.2.2.coprime_dvd_right hM2
      have hF : ∀ p ∈ d.primeFactors, p.Prime ∧ 3 ≤ p := fun p hp =>
        ⟨(Nat.mem_primeFactors.mp hp).1, prime_ge_three_of_coprime_two hd2 hp⟩
      refine pairs_fiber_sum_le d.primeFactors hF _ ?_
      intro x hx
      have hxm := Finset.mem_filter.mp hx
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hxm.1
      have h1pos : 0 < x.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).1
      have h2pos : 0 < x.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1
      refine ⟨h1pos, h2pos, ?_⟩
      have hpf_rad : (rad x).primeFactors = (x.1 * x.2).primeFactors :=
        primeFactors_prod_of_primes fun p hp => (Nat.mem_primeFactors.mp hp).1
      rw [← hpf_rad, hxm.2]

-- ### Part 6: Sieve Application to Linear Prime Pairs and Proof of H3

private lemma sieve_count_bound {u j X z Y r : ℕ} {s : ℤ} {M : ℕ}
    (hM2 : 2 ∣ M) (hMu : u ∣ M) (hMj : j ∣ M) (hM1 : 1 ≤ M) (hs : |s| = (j : ℤ))
    (hz : 1 ≤ z) (hY2 : Y ^ 2 ≤ z) (hMY : M * 2 ^ r ≤ Y) (hr : 1 ≤ r) :
    let S := (Finset.Icc 1 X).filter fun n =>
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ z → ¬ ℓ ∣ M → ¬ (ℓ : ℤ) ∣ linPoly u s n
    (S.card : ℚ) ≤ (X : ℚ) * (4 * (M : ℚ) ^ 2) / ((r : ℚ) ^ 2) + (z : ℚ) ^ 4 := by
  classical
  intro S
  let D := (Finset.Icc 1 z).filter (fun d => Squarefree d ∧ d.Coprime M)
  let G := ∑ d ∈ D, gf d
  obtain ⟨hG_pos, lam, hlam1, hlam_abs, hQ⟩ := selberg_weights M z hM2 hz
  -- For every n ∈ S, ∑ d ∈ D with d ∣ linPoly, lam d = lam 1 = 1
  have hind : ∀ n ∈ S, (1 : ℚ) ≤ (∑ d ∈ D, if (d : ℤ) ∣ linPoly u s n then lam d else 0) ^ 2 := by
    intro n hn
    have hn_prop := (Finset.mem_filter.mp hn).2
    have hsum1 : (∑ d ∈ D, if (d : ℤ) ∣ linPoly u s n then lam d else 0) = 1 := by
      have h1D : 1 ∈ D := by
        dsimp [D]; rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨le_rfl, hz⟩, squarefree_one, Nat.coprime_one_left M⟩
      rw [Finset.sum_eq_single 1]
      · rw [Nat.cast_one, if_pos (one_dvd _), hlam1]
      · intro d hd hd1
        rw [if_neg]
        intro hdiv
        have hd_m := Finset.mem_filter.mp hd
        have hd_I := Finset.mem_Icc.mp hd_m.1
        have hge2 : 2 ≤ d := by omega
        let ℓ := d.minFac
        have hℓp : ℓ.Prime := Nat.minFac_prime (by omega)
        have hℓd : ℓ ∣ d := Nat.minFac_dvd d
        have hℓle : ℓ ≤ z := (Nat.le_of_dvd (by omega) hℓd).trans hd_I.2
        have hℓnM : ¬ ℓ ∣ M := by
          intro hMdiv
          have := Nat.dvd_gcd hℓd hMdiv
          rw [hd_m.2.2] at this
          exact hℓp.not_dvd_one this
        have hℓf : (ℓ : ℤ) ∣ linPoly u s n :=
          dvd_trans (Int.ofNat_dvd.mpr hℓd) hdiv
        exact hn_prop ℓ hℓp hℓle hℓnM hℓf
      · intro h; exact absurd h1D h
    rw [hsum1]
    norm_num
  -- Sum over n ∈ Icc 1 X
  have hS_le : (S.card : ℚ) ≤
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
        (((Finset.Icc 1 X).filter fun n => (Nat.lcm d₁ d₂ : ℤ) ∣ linPoly u s n).card : ℚ) := by
    calc
      (S.card : ℚ) = ∑ _n ∈ S, (1 : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ n ∈ S, (∑ d ∈ D, if (d : ℤ) ∣ linPoly u s n then lam d else 0) ^ 2 :=
        Finset.sum_le_sum fun n hn => hind n hn
      _ ≤ ∑ n ∈ Finset.Icc 1 X, (∑ d ∈ D, if (d : ℤ) ∣ linPoly u s n then lam d else 0) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ = ∑ n ∈ Finset.Icc 1 X, ∑ d₁ ∈ D, ∑ d₂ ∈ D,
            if (Nat.lcm d₁ d₂ : ℤ) ∣ linPoly u s n then lam d₁ * lam d₂ else 0 := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
        have hlcm_iff : ((Nat.lcm d₁ d₂ : ℤ) ∣ linPoly u s n) ↔
            ((d₁ : ℤ) ∣ linPoly u s n ∧ (d₂ : ℤ) ∣ linPoly u s n) := by
          constructor
          · intro h
            exact ⟨dvd_trans (Int.ofNat_dvd.mpr (Nat.dvd_lcm_left d₁ d₂)) h,
                   dvd_trans (Int.ofNat_dvd.mpr (Nat.dvd_lcm_right d₁ d₂)) h⟩
          · rintro ⟨h1, h2⟩
            have h1' : d₁ ∣ (linPoly u s n).natAbs := Int.ofNat_dvd_left.mp h1
            have h2' : d₂ ∣ (linPoly u s n).natAbs := Int.ofNat_dvd_left.mp h2
            exact Int.ofNat_dvd_left.mpr (Nat.lcm_dvd h1' h2')
        by_cases h1 : (d₁ : ℤ) ∣ linPoly u s n <;> by_cases h2 : (d₂ : ℤ) ∣ linPoly u s n
        · rw [if_pos h1, if_pos h2, if_pos (hlcm_iff.mpr ⟨h1, h2⟩)]
        · rw [if_pos h1, if_neg h2, mul_zero, if_neg (mt hlcm_iff.mp (by tauto))]
        · rw [if_neg h1, zero_mul, if_neg (mt hlcm_iff.mp (by tauto))]
        · rw [if_neg h1, zero_mul, if_neg (mt hlcm_iff.mp (by tauto))]
      _ = ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
            (((Finset.Icc 1 X).filter fun n => (Nat.lcm d₁ d₂ : ℤ) ∣ linPoly u s n).card : ℚ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d₂ _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Split main term X * Q(lam) + error
  let cnt : ℕ → ℚ := fun d =>
    (((Finset.Icc 1 X).filter fun n => (d : ℤ) ∣ linPoly u s n).card : ℚ)
  have herr_term : ∀ d₁ ∈ D, ∀ d₂ ∈ D,
      lam d₁ * lam d₂ * cnt (Nat.lcm d₁ d₂) ≤
      (X : ℚ) * (lam d₁ * lam d₂ * hf (Nat.lcm d₁ d₂)) + (wf d₁ : ℚ) * (wf d₂ : ℚ) := by
    intro d₁ hd₁ d₂ hd₂
    have h1m := Finset.mem_filter.mp hd₁
    have h2m := Finset.mem_filter.mp hd₂
    have h1p : 0 < d₁ := (Finset.mem_Icc.mp h1m.1).1
    have h2p : 0 < d₂ := (Finset.mem_Icc.mp h2m.1).1
    have hlcm_sq : Squarefree (Nat.lcm d₁ d₂) := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hdvd
      have hp2 : p ^ 2 ∣ Nat.lcm d₁ d₂ := by simpa [sq] using hdvd
      have hfac := (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero h1p.ne' h2p.ne')).mp hp2
      have hl_fac : (Nat.lcm d₁ d₂).factorization p =
          max (d₁.factorization p) (d₂.factorization p) := by
        rw [Nat.factorization_lcm h1p.ne' h2p.ne', Finsupp.sup_apply]
      rw [hl_fac] at hfac
      have h1f : d₁.factorization p ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have : p * p ∣ d₁ := by
          simpa [sq] using (hp.pow_dvd_iff_le_factorization h1p.ne').mpr hgt
        exact hp.not_isUnit (h1m.2.1 p this)
      have h2f : d₂.factorization p ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have : p * p ∣ d₂ := by
          simpa [sq] using (hp.pow_dvd_iff_le_factorization h2p.ne').mpr hgt
        exact hp.not_isUnit (h2m.2.1 p this)
      omega
    have hlcm_cop : (Nat.lcm d₁ d₂).Coprime M :=
      (h1m.2.2.mul_left h2m.2.2).coprime_dvd_left (Nat.lcm_dvd (dvd_mul_right d₁ d₂) (dvd_mul_left d₂ d₁))
    have hlcm_u : (Nat.lcm d₁ d₂).Coprime u :=
      hlcm_cop.coprime_dvd_right hMu
    have hlcm_s : ∀ p : ℕ, p.Prime → p ∣ Nat.lcm d₁ d₂ → ¬ (p : ℤ) ∣ s := by
      intro p hp hpd hps
      have hpj : p ∣ j := by
        have h1 : p ∣ s.natAbs := Int.ofNat_dvd_left.mp hps
        have h2 : s.natAbs = j := by
          have : (s.natAbs : ℤ) = (j : ℤ) := by rw [← Int.abs_eq_natAbs, hs]
          exact_mod_cast this
        exact h2 ▸ h1
      have hpM : p ∣ M := dvd_trans hpj hMj
      have := Nat.dvd_gcd hpd hpM
      rw [hlcm_cop] at this
      exact hp.not_dvd_one this
    have herr := interval_root_count_err (X := X) hlcm_sq hlcm_u hlcm_s
    have hdiff_le : |lam d₁ * lam d₂ * (cnt (Nat.lcm d₁ d₂) - (X : ℚ) * hf (Nat.lcm d₁ d₂))| ≤
        (wf d₁ : ℚ) * (wf d₂ : ℚ) := by
      rw [abs_mul, abs_mul]
      have hlam_prod : |lam d₁| * |lam d₂| ≤ 1 := by
        calc
          |lam d₁| * |lam d₂| ≤ 1 * 1 :=
            mul_le_mul (hlam_abs d₁ hd₁) (hlam_abs d₂ hd₂) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hwf_le : (wf (Nat.lcm d₁ d₂) : ℚ) ≤ (wf d₁ : ℚ) * (wf d₂ : ℚ) := by
        exact_mod_cast wf_lcm_le_mul h1p.ne' h2p.ne'
      calc
        |lam d₁| * |lam d₂| * |cnt (Nat.lcm d₁ d₂) - (X : ℚ) * hf (Nat.lcm d₁ d₂)|
            ≤ 1 * (wf (Nat.lcm d₁ d₂) : ℚ) :=
          mul_le_mul hlam_prod herr (abs_nonneg _) zero_le_one
        _ = (wf (Nat.lcm d₁ d₂) : ℚ) := one_mul _
        _ ≤ (wf d₁ : ℚ) * (wf d₂ : ℚ) := hwf_le
    have hle1 := (abs_le.mp hdiff_le).2
    linarith
  have hsum_bound : (S.card : ℚ) ≤ (X : ℚ) / G + (∑ d ∈ D, (wf d : ℚ)) ^ 2 := by
    calc
      (S.card : ℚ) ≤ ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * cnt (Nat.lcm d₁ d₂) := hS_le
      _ ≤ ∑ d₁ ∈ D, ∑ d₂ ∈ D,
            ((X : ℚ) * (lam d₁ * lam d₂ * hf (Nat.lcm d₁ d₂)) + (wf d₁ : ℚ) * (wf d₂ : ℚ)) :=
        Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => herr_term d₁ hd₁ d₂ hd₂
      _ = (X : ℚ) * (∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * hf (Nat.lcm d₁ d₂)) +
            (∑ d ∈ D, (wf d : ℚ)) ^ 2 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sq, Finset.sum_mul_sum]
      _ = (X : ℚ) / G + (∑ d ∈ D, (wf d : ℚ)) ^ 2 := by
        rw [hQ, mul_one_div]
  -- Bound (∑ d ∈ D, wf d)^2 ≤ z^4
  have herr_z4 : (∑ d ∈ D, (wf d : ℚ)) ^ 2 ≤ (z : ℚ) ^ 4 := by
    have h1 : ∑ d ∈ D, (wf d : ℚ) ≤ (z : ℚ) ^ 2 := by
      calc
        ∑ d ∈ D, (wf d : ℚ) ≤ ∑ d ∈ D, (z : ℚ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
          have : wf d ≤ z := (wf_le_self hI.1).trans hI.2
          exact_mod_cast this
        _ = (D.card : ℚ) * (z : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (z : ℚ) * (z : ℚ) := by
          have hDc : D.card ≤ z := by
            have hsub : D ⊆ Finset.Icc 1 z := Finset.filter_subset _ _
            exact (Finset.card_le_card hsub).trans (by simp)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hDc) (by positivity)
        _ = (z : ℚ) ^ 2 := by ring
    have hnonneg : 0 ≤ ∑ d ∈ D, (wf d : ℚ) := Finset.sum_nonneg fun _ _ => by positivity
    calc
      (∑ d ∈ D, (wf d : ℚ)) ^ 2 ≤ ((z : ℚ) ^ 2) ^ 2 := pow_le_pow_left₀ hnonneg h1 2
      _ = (z : ℚ) ^ 4 := by ring
  -- Lower bound G ≥ (r / (2 * M))^2
  have hG_lo : ((r : ℚ) / (2 * (M : ℚ))) ^ 2 ≤ G := by
    have h1 := coprime_harmonic_lower hM1 hMY
    have h2 := G_lower_bound hM2 hY2
    have hnonneg : 0 ≤ (r : ℚ) / (2 * (M : ℚ)) := by positivity
    exact (pow_le_pow_left₀ hnonneg h1 2).trans h2
  have hr2_pos : (0 : ℚ) < ((r : ℚ) / (2 * (M : ℚ))) ^ 2 := by
    have hrq : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
    have hMq : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM1
    positivity
  have hXG : (X : ℚ) / G ≤ (X : ℚ) * (4 * (M : ℚ) ^ 2) / ((r : ℚ) ^ 2) := by
    calc
      (X : ℚ) / G ≤ (X : ℚ) / (((r : ℚ) / (2 * (M : ℚ))) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) hr2_pos hG_lo
      _ = (X : ℚ) * (4 * (M : ℚ) ^ 2) / ((r : ℚ) ^ 2) := by
        have hrq : (r : ℚ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
        have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
        field_simp [hrq, hMq]
        ring
  linarith

private lemma linear_prime_pair_count {A u v j T : ℕ} {s : ℤ}
    (hA : 1 ≤ A) (hu1 : 1 ≤ u) (huA : u ≤ A) (hv1 : 1 ≤ v) (hvA : v ≤ A)
    (hj1 : 1 ≤ j) (hjA : j ≤ A) (hs : |s| = (j : ℤ))
    (hL : 20 * (2 * A ^ 3 + 2) + 20 * (625 * (2 * A + 1)) + 1000 ≤ Nat.log 2 T) :
    let P : Finset ℕ := (Finset.Icc 1 (A * T)).filter fun p : ℕ =>
      p.Prime ∧ ∃ q : ℕ, q.Prime ∧ (u : ℤ) * (p : ℤ) + s = (v : ℤ) * (q : ℤ)
    ((Nat.log 2 T + 1 : ℕ) : ℚ) ^ 2 * (P.card : ℚ) ≤
      (10001 * (A : ℚ) ^ 7) * (T : ℚ) := by
  classical
  intro P
  set L : ℕ := Nat.log 2 T
  set z : ℕ := 2 ^ (L / 5)
  set Y : ℕ := 2 ^ (L / 10)
  set r : ℕ := L / 20
  set M : ℕ := 2 * u * v * j
  have hT_pos : 0 < T := by
    by_contra h0
    have hT0 : T = 0 := by omega
    have hL0 : L = 0 := by simp [L, hT0]
    omega
  have h2L_le : 2 ^ L ≤ T := Nat.pow_log_le_self 2 hT_pos.ne'
  have hz1 : 1 ≤ z := Nat.one_le_two_pow
  have hY2 : Y ^ 2 ≤ z := by
    dsimp [Y, z]
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hM_le : M ≤ 2 * A ^ 3 := by
    have h1 : u * v ≤ A * A := Nat.mul_le_mul huA hvA
    have h2 : u * v * j ≤ A * A * A := Nat.mul_le_mul h1 hjA
    have h3 : A * A * A = A ^ 3 := by ring
    have h4 : M = 2 * (u * v * j) := by dsimp [M]; ring
    omega
  have hMY : M * 2 ^ r ≤ Y := by
    have hM_pow : M ≤ 2 ^ (L / 10 - r) := by
      have h1 : L / 10 - r ≥ 2 * A ^ 3 := by dsimp [r]; omega
      exact (hM_le.trans h1).trans (le_of_lt Nat.lt_two_pow_self)
    calc
      M * 2 ^ r ≤ 2 ^ (L / 10 - r) * 2 ^ r := Nat.mul_le_mul_right _ hM_pow
      _ = 2 ^ (L / 10 - r + r) := (pow_add 2 _ _).symm
      _ = Y := by
        dsimp [Y, r]
        congr 1
        omega
  have hr1 : 1 ≤ r := by dsimp [r]; omega
  -- Split P into p ≤ A * z + A and p > A * z + A
  let S := (Finset.Icc 1 (A * T)).filter fun n =>
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ z → ¬ ℓ ∣ M → ¬ (ℓ : ℤ) ∣ linPoly u s n
  have hsub : P ⊆ Finset.Icc 1 (A * z + A) ∪ S := by
    intro p hp
    have hmem := Finset.mem_filter.mp hp
    have hI := Finset.mem_Icc.mp hmem.1
    obtain ⟨hp_pr, q, hq_pr, heq⟩ := hmem.2
    rw [Finset.mem_union]
    by_cases hsmall : p ≤ A * z + A
    · exact Or.inl (Finset.mem_Icc.mpr ⟨hI.1, hsmall⟩)
    · right
      dsimp [S]
      rw [Finset.mem_filter]
      refine ⟨hmem.1, fun ℓ hℓp hℓz hℓM hℓf => ?_⟩
      have hℓ_dvd : (ℓ : ℤ) ∣ (p : ℤ) ∨ (ℓ : ℤ) ∣ (u : ℤ) * (p : ℤ) + s :=
        (Int.prime_iff_natAbs_prime.mpr (by simpa using hℓp)).dvd_or_dvd hℓf
      rcases hℓ_dvd with h1 | h2
      · have hℓp_nat : ℓ ∣ p := Int.ofNat_dvd.mp h1
        have hpeq : p = ℓ := ((hp_pr.eq_one_or_self_of_dvd ℓ hℓp_nat).resolve_left hℓp.ne_one).symm
        have : p ≤ A * z + A := by
          have : z ≤ A * z := by nlinarith
          omega
        exact hsmall this
      · rw [heq] at h2
        have hℓvq : ℓ ∣ v * q := Int.ofNat_dvd.mp (by simpa only [← Nat.cast_mul] using h2)
        rcases hℓp.dvd_mul.mp hℓvq with hℓv | hℓq
        · exact hℓM (dvd_trans hℓv ⟨2 * u * j, by dsimp [M]; ring⟩)
        · have hqeq : q = ℓ := ((hq_pr.eq_one_or_self_of_dvd ℓ hℓq).resolve_left hℓp.ne_one).symm
          have hup : (u : ℤ) * (p : ℤ) ≤ (v : ℤ) * (ℓ : ℤ) + (j : ℤ) := by
            have : -(j : ℤ) ≤ s := by linarith [(abs_le.mp hs.le).1]
            rw [hqeq] at heq
            linarith
          have hup_nat : u * p ≤ v * ℓ + j := by exact_mod_cast hup
          have hp_le : p ≤ A * z + A := by
            have h1 : p ≤ u * p := Nat.le_mul_of_pos_left p hu1
            have h2 : v * ℓ ≤ A * z := Nat.mul_le_mul hvA hℓz
            omega
          exact hsmall hp_le
  have hcard_le : (P.card : ℚ) ≤ (A * z + A : ℕ) + (S.card : ℚ) := by
    have hnat : P.card ≤ (A * z + A) + S.card := by
      calc
        P.card ≤ (Finset.Icc 1 (A * z + A) ∪ S).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (A * z + A)).card + S.card := Finset.card_union_le _ _
        _ = (A * z + A) + S.card := by simp
    exact_mod_cast hnat
  have hM2 : 2 ∣ M := ⟨u * v * j, by dsimp [M]; ring⟩
  have hMu : u ∣ M := ⟨2 * v * j, by dsimp [M]; ring⟩
  have hMj : j ∣ M := ⟨2 * u * v, by dsimp [M]; ring⟩
  have hM1 : 1 ≤ M := by
    have h1 : 1 ≤ u * v := Nat.mul_pos hu1 hv1
    have h2 : 1 ≤ u * v * j := Nat.mul_pos h1 hj1
    have h4 : M = 2 * (u * v * j) := by dsimp [M]; ring
    omega
  have hsieve := sieve_count_bound (X := A * T) hM2 hMu hMj hM1 hs hz1 hY2 hMY hr1
  change (S.card : ℚ) ≤ ((A * T : ℕ) : ℚ) * (4 * (M : ℚ) ^ 2) / ((r : ℚ) ^ 2) + (z : ℚ) ^ 4 at hsieve
  have hL25 : L + 1 ≤ 25 * r := by dsimp [r]; omega
  have hmain_term :
      ((L + 1 : ℕ) : ℚ) ^ 2 * (((A * T : ℕ) : ℚ) * (4 * (M : ℚ) ^ 2) / ((r : ℚ) ^ 2)) ≤
        10000 * (A : ℚ) ^ 7 * (T : ℚ) := by
    have hr_pos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr1
    have hL25_q : ((L + 1 : ℕ) : ℚ) ≤ 25 * (r : ℚ) := by exact_mod_cast hL25
    have hLsq : ((L + 1 : ℕ) : ℚ) ^ 2 ≤ 625 * (r : ℚ) ^ 2 := by
      calc
        ((L + 1 : ℕ) : ℚ) ^ 2 ≤ (25 * (r : ℚ)) ^ 2 := pow_le_pow_left₀ (by positivity) hL25_q 2
        _ = 625 * (r : ℚ) ^ 2 := by ring
    have hMq : (M : ℚ) ≤ 2 * (A : ℚ) ^ 3 := by exact_mod_cast hM_le
    have hMsq : (M : ℚ) ^ 2 ≤ 4 * (A : ℚ) ^ 6 := by
      calc
        (M : ℚ) ^ 2 ≤ (2 * (A : ℚ) ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) hMq 2
        _ = 4 * (A : ℚ) ^ 6 := by ring
    have hdiv : ((L + 1 : ℕ) : ℚ) ^ 2 / (r : ℚ) ^ 2 ≤ 625 := by
      rw [div_le_iff₀ (sq_pos_of_pos hr_pos)]
      exact hLsq
    calc
      ((L + 1 : ℕ) : ℚ) ^ 2 * (((A * T : ℕ) : ℚ) * (4 * (M : ℚ) ^ 2) / ((r : ℚ) ^ 2))
          = (((L + 1 : ℕ) : ℚ) ^ 2 / (r : ℚ) ^ 2) * (4 * (A : ℚ) * (T : ℚ) * (M : ℚ) ^ 2) := by
        push_cast; ring
      _ ≤ 625 * (4 * (A : ℚ) * (T : ℚ) * (4 * (A : ℚ) ^ 6)) := by
        refine mul_le_mul hdiv ?_ (by positivity) (by norm_num)
        exact mul_le_mul_of_nonneg_left hMsq (by positivity)
      _ = 10000 * (A : ℚ) ^ 7 * (T : ℚ) := by ring
  have herr_term :
      ((L + 1 : ℕ) : ℚ) ^ 2 * (((A * z + A : ℕ) : ℚ) + (z : ℚ) ^ 4) ≤
        (A : ℚ) ^ 7 * (T : ℚ) := by
    have hz_small : (L + 1) ^ 2 * (2 * A + 1) ≤ z := by
      have hr4 : r ^ 4 ≤ z := by
        have h1 : r ≤ 2 ^ r := le_of_lt Nat.lt_two_pow_self
        have h2 : r ^ 4 ≤ (2 ^ r) ^ 4 := Nat.pow_le_pow_left h1 4
        have h3 : (2 ^ r) ^ 4 ≤ z := by
          dsimp [z, r]
          rw [← pow_mul]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        exact h2.trans h3
      have h625 : 625 * (2 * A + 1) ≤ r := by dsimp [r]; omega
      have hLsq : (L + 1) ^ 2 ≤ 625 * r ^ 2 := by
        calc
          (L + 1) ^ 2 ≤ (25 * r) ^ 2 := Nat.pow_le_pow_left hL25 2
          _ = 625 * r ^ 2 := by ring
      have hmul : (L + 1) ^ 2 * (2 * A + 1) ≤ r ^ 4 := by
        calc
          (L + 1) ^ 2 * (2 * A + 1) ≤ (625 * r ^ 2) * (2 * A + 1) :=
            Nat.mul_le_mul_right _ hLsq
          _ = (625 * (2 * A + 1)) * r ^ 2 := by ring
          _ ≤ r * r ^ 2 := Nat.mul_le_mul_right _ h625
          _ = r ^ 3 * 1 := by ring
          _ ≤ r ^ 3 * r := Nat.mul_le_mul_left _ hr1
          _ = r ^ 4 := by ring
      exact hmul.trans hr4
    have hz5 : z ^ 5 ≤ T := by
      have h1 : z ^ 5 ≤ 2 ^ L := by
        dsimp [z]
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      exact h1.trans h2L_le
    have hsum_nat : A * z + A + z ^ 4 ≤ (2 * A + 1) * z ^ 4 := by
      have hz_le4 : z ≤ z ^ 4 := by
        calc
          z = z * 1 := (mul_one z).symm
          _ ≤ z * z ^ 3 := Nat.mul_le_mul_left z (Nat.one_le_pow 3 z hz1)
          _ = z ^ 4 := by ring
      have h1_le4 : 1 ≤ z ^ 4 := Nat.one_le_pow 4 z hz1
      nlinarith
    have hprod_nat : (L + 1) ^ 2 * (A * z + A + z ^ 4) ≤ T := by
      calc
        (L + 1) ^ 2 * (A * z + A + z ^ 4)
            ≤ (L + 1) ^ 2 * ((2 * A + 1) * z ^ 4) := Nat.mul_le_mul_left _ hsum_nat
        _ = ((L + 1) ^ 2 * (2 * A + 1)) * z ^ 4 := by ring
        _ ≤ z * z ^ 4 := Nat.mul_le_mul_right _ hz_small
        _ = z ^ 5 := by ring
        _ ≤ T := hz5
    have hA7 : 1 ≤ A ^ 7 := Nat.one_le_pow 7 A hA
    have hprod_A7 : (L + 1) ^ 2 * (A * z + A + z ^ 4) ≤ A ^ 7 * T := by
      calc
        (L + 1) ^ 2 * (A * z + A + z ^ 4) ≤ 1 * T := by simpa using hprod_nat
        _ ≤ A ^ 7 * T := Nat.mul_le_mul_right T hA7
    exact_mod_cast hprod_A7
  calc
    ((L + 1 : ℕ) : ℚ) ^ 2 * (P.card : ℚ)
        ≤ ((L + 1 : ℕ) : ℚ) ^ 2 * (((A * z + A : ℕ) : ℚ) + (S.card : ℚ)) :=
      mul_le_mul_of_nonneg_left hcard_le (by positivity)
    _ ≤ ((L + 1 : ℕ) : ℚ) ^ 2 *
          (((A * z + A : ℕ) : ℚ) +
            (((A * T : ℕ) : ℚ) * (4 * (M : ℚ) ^ 2) / ((r : ℚ) ^ 2) + (z : ℚ) ^ 4)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    _ = ((L + 1 : ℕ) : ℚ) ^ 2 * (((A * T : ℕ) : ℚ) * (4 * (M : ℚ) ^ 2) / ((r : ℚ) ^ 2)) +
          ((L + 1 : ℕ) : ℚ) ^ 2 * (((A * z + A : ℕ) : ℚ) + (z : ℚ) ^ 4) := by ring
    _ ≤ 10000 * (A : ℚ) ^ 7 * (T : ℚ) + (A : ℚ) ^ 7 * (T : ℚ) :=
      add_le_add hmain_term herr_term
    _ = (10001 * (A : ℚ) ^ 7) * (T : ℚ) := by ring

theorem main_proof : OMA.R_oeis_a387231_c2_R3.H3 := by
  classical
  intro A C
  by_cases hA0 : A = 0
  · subst hA0
    refine ⟨0, fun T _ => ⟨∅, by simp, ?_⟩⟩
    intro r p q k u v j _ _ _ _ _ hk0 hkA
    omega
  by_cases hC0 : C = 0
  · subst hC0
    refine ⟨0, fun T _ => ⟨Finset.Icc 0 (A * (A * T) * (A * T)), by simp, ?_⟩⟩
    intro r p q k u v j _ _ _ hrT hpT _ hkA _ _ _ _ _ _ _
    rw [Finset.mem_Icc]
    refine ⟨Nat.zero_le _, ?_⟩
    exact Nat.mul_le_mul (Nat.mul_le_mul hkA hrT) hpT
  have hA : 1 ≤ A := by omega
  have hC : 1 ≤ C := by omega
  let Lmin : ℕ := 400040 * C * A ^ 12 + (20 * (2 * A ^ 3 + 2) + 20 * (625 * (2 * A + 1)) + 1000)
  refine ⟨2 ^ Lmin, ?_⟩
  intro T hT
  set L : ℕ := Nat.log 2 T
  have hL_ge : Lmin ≤ L := Nat.le_log_of_pow_le (by decide : 1 < 2) (le_of_lt hT)
  have hL_sub : 20 * (2 * A ^ 3 + 2) + 20 * (625 * (2 * A + 1)) + 1000 ≤ Nat.log 2 T :=
    (Nat.le_add_left _ _).trans hL_ge
  have hL_dom_nat : 400040 * C * A ^ 12 ≤ L + 1 :=
    ((Nat.le_add_right _ _).trans hL_ge).trans (Nat.le_succ L)
  clear hT hL_ge Lmin
  let Pr : Finset ℕ := (Finset.Icc 1 (A * T)).filter Nat.Prime
  let Ppair : ℕ → ℕ → ℕ → Bool → Finset ℕ := fun u v j sgn =>
    (Finset.Icc 1 (A * T)).filter fun p =>
      p.Prime ∧ ∃ q : ℕ, q.Prime ∧
        (u : ℤ) * (p : ℤ) + (if sgn then (j : ℤ) else -(j : ℤ)) = (v : ℤ) * (q : ℤ)
  let E : Finset ℕ :=
    (Finset.Icc 1 A).biUnion fun k =>
      (Finset.Icc 1 A).biUnion fun u =>
        (Finset.Icc 1 A).biUnion fun v =>
          (Finset.Icc 1 A).biUnion fun j =>
            ({true, false} : Finset Bool).biUnion fun sgn =>
              Pr.biUnion fun r =>
                (Ppair u v j sgn).image fun p => k * r * p
  refine ⟨E, ?_, ?_⟩
  · have hE_card : E.card ≤
        ∑ _k ∈ Finset.Icc 1 A, ∑ u ∈ Finset.Icc 1 A, ∑ v ∈ Finset.Icc 1 A,
          ∑ j ∈ Finset.Icc 1 A, ∑ sgn ∈ ({true, false} : Finset Bool),
            Pr.card * (Ppair u v j sgn).card := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun u _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun v _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun sgn _ => ?_)
      refine Finset.card_biUnion_le.trans ?_
      calc
        ∑ r ∈ Pr, ((Ppair u v j sgn).image fun p => k * r * p).card
            ≤ ∑ _r ∈ Pr, (Ppair u v j sgn).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = Pr.card * (Ppair u v j sgn).card := by rw [Finset.sum_const, smul_eq_mul]
    have hPr_bound : ((L + 1 : ℕ) : ℚ) * (Pr.card : ℚ) ≤ 20 * (A : ℚ) * (T : ℚ) := by
      have hlog_le : L ≤ Nat.log 2 (A * T) :=
        Nat.log_mono_right (Nat.le_mul_of_pos_left T hA)
      have hnat : (L + 1) * Pr.card ≤ 20 * (A * T) := by
        calc
          (L + 1) * Pr.card ≤ (Nat.log 2 (A * T) + 1) * Pr.card :=
            Nat.mul_le_mul_right _ (by omega)
          _ ≤ 20 * (A * T) := chebyshev_upper (A * T)
      have hq : ((L + 1 : ℕ) : ℚ) * (Pr.card : ℚ) ≤ ((20 * (A * T) : ℕ) : ℚ) := by
        exact_mod_cast hnat
      push_cast at hq ⊢
      linarith
    have hpair_bound : ∀ u ∈ Finset.Icc 1 A, ∀ v ∈ Finset.Icc 1 A, ∀ j ∈ Finset.Icc 1 A,
        ∀ sgn ∈ ({true, false} : Finset Bool),
        ((L + 1 : ℕ) : ℚ) ^ 3 * ((Pr.card * (Ppair u v j sgn).card : ℕ) : ℚ) ≤
          (200020 * (A : ℚ) ^ 8) * (T : ℚ) ^ 2 := by
      intro u hu v hv j hj sgn _
      have huI := Finset.mem_Icc.mp hu
      have hvI := Finset.mem_Icc.mp hv
      have hjI := Finset.mem_Icc.mp hj
      have hs_abs : |(if sgn then (j : ℤ) else -(j : ℤ))| = (j : ℤ) := by
        cases sgn <;> simp
      have hp := linear_prime_pair_count hA huI.1 huI.2 hvI.1 hvI.2 hjI.1 hjI.2 hs_abs hL_sub
      change ((L + 1 : ℕ) : ℚ) ^ 2 * ((Ppair u v j sgn).card : ℚ) ≤
          (10001 * (A : ℚ) ^ 7) * (T : ℚ) at hp
      calc
        ((L + 1 : ℕ) : ℚ) ^ 3 * ((Pr.card * (Ppair u v j sgn).card : ℕ) : ℚ)
            = (((L + 1 : ℕ) : ℚ) * (Pr.card : ℚ)) *
              (((L + 1 : ℕ) : ℚ) ^ 2 * ((Ppair u v j sgn).card : ℚ)) := by
          push_cast; ring
        _ ≤ (20 * (A : ℚ) * (T : ℚ)) * ((10001 * (A : ℚ) ^ 7) * (T : ℚ)) :=
          mul_le_mul hPr_bound hp
            (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
            (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        _ = (200020 * (A : ℚ) ^ 8) * (T : ℚ) ^ 2 := by ring
    have hE3 : ((L + 1 : ℕ) : ℚ) ^ 3 * (E.card : ℚ) ≤
        (400040 * (A : ℚ) ^ 12) * (T : ℚ) ^ 2 := by
      have hE_q : (E.card : ℚ) ≤
          ∑ _k ∈ Finset.Icc 1 A, ∑ u ∈ Finset.Icc 1 A, ∑ v ∈ Finset.Icc 1 A,
            ∑ j ∈ Finset.Icc 1 A, ∑ sgn ∈ ({true, false} : Finset Bool),
              ((Pr.card * (Ppair u v j sgn).card : ℕ) : ℚ) := by
        exact_mod_cast hE_card
      calc
        ((L + 1 : ℕ) : ℚ) ^ 3 * (E.card : ℚ)
            ≤ ((L + 1 : ℕ) : ℚ) ^ 3 *
                ∑ _k ∈ Finset.Icc 1 A, ∑ u ∈ Finset.Icc 1 A, ∑ v ∈ Finset.Icc 1 A,
                  ∑ j ∈ Finset.Icc 1 A, ∑ sgn ∈ ({true, false} : Finset Bool),
                    ((Pr.card * (Ppair u v j sgn).card : ℕ) : ℚ) :=
          mul_le_mul_of_nonneg_left hE_q (by positivity)
        _ = ∑ _k ∈ Finset.Icc 1 A, ∑ u ∈ Finset.Icc 1 A, ∑ v ∈ Finset.Icc 1 A,
              ∑ j ∈ Finset.Icc 1 A, ∑ sgn ∈ ({true, false} : Finset Bool),
                ((L + 1 : ℕ) : ℚ) ^ 3 * ((Pr.card * (Ppair u v j sgn).card : ℕ) : ℚ) := by
          simp only [Finset.mul_sum]
        _ ≤ ∑ _k ∈ Finset.Icc 1 A, ∑ _u ∈ Finset.Icc 1 A, ∑ _v ∈ Finset.Icc 1 A,
              ∑ _j ∈ Finset.Icc 1 A, ∑ _sgn ∈ ({true, false} : Finset Bool),
                (200020 * (A : ℚ) ^ 8) * (T : ℚ) ^ 2 := by
          refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun u hu =>
            Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun j hj =>
              Finset.sum_le_sum fun sgn hsgn => hpair_bound u hu v hv j hj sgn hsgn
        _ = (400040 * (A : ℚ) ^ 12) * (T : ℚ) ^ 2 := by
          simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
          have hpair2 : ({true, false} : Finset Bool).card = 2 := by simp
          rw [hpair2]
          push_cast
          ring
    have hL_dom : (400040 * (C : ℚ) * (A : ℚ) ^ 12) ≤ ((L + 1 : ℕ) : ℚ) := by
      exact_mod_cast hL_dom_nat
    have hL1_pos : (0 : ℚ) < ((L + 1 : ℕ) : ℚ) := by positivity
    have hfinal_q : ((C * (L + 1) ^ 2 * E.card : ℕ) : ℚ) ≤ ((T ^ 2 : ℕ) : ℚ) := by
      have hmul : ((L + 1 : ℕ) : ℚ) * ((C * (L + 1) ^ 2 * E.card : ℕ) : ℚ) ≤
          ((L + 1 : ℕ) : ℚ) * ((T ^ 2 : ℕ) : ℚ) := by
        calc
          ((L + 1 : ℕ) : ℚ) * ((C * (L + 1) ^ 2 * E.card : ℕ) : ℚ)
              = (C : ℚ) * (((L + 1 : ℕ) : ℚ) ^ 3 * (E.card : ℚ)) := by push_cast; ring
          _ ≤ (C : ℚ) * ((400040 * (A : ℚ) ^ 12) * (T : ℚ) ^ 2) :=
            mul_le_mul_of_nonneg_left hE3 (by positivity)
          _ = (400040 * (C : ℚ) * (A : ℚ) ^ 12) * (T : ℚ) ^ 2 := by ring
          _ ≤ ((L + 1 : ℕ) : ℚ) * (T : ℚ) ^ 2 :=
            mul_le_mul_of_nonneg_right hL_dom (by positivity)
          _ = ((L + 1 : ℕ) : ℚ) * ((T ^ 2 : ℕ) : ℚ) := by push_cast; ring
      exact le_of_mul_le_mul_left hmul hL1_pos
    exact_mod_cast hfinal_q
  · intro r p q k u v j hr hp hq hrT hpT hk0 hkA hu0 huA hv0 hvA hj0 hjA hrel
    have hk_mem : k ∈ Finset.Icc 1 A := Finset.mem_Icc.mpr ⟨hk0, hkA⟩
    have hu_mem : u ∈ Finset.Icc 1 A := Finset.mem_Icc.mpr ⟨hu0, huA⟩
    have hv_mem : v ∈ Finset.Icc 1 A := Finset.mem_Icc.mpr ⟨hv0, hvA⟩
    have hj_mem : j ∈ Finset.Icc 1 A := Finset.mem_Icc.mpr ⟨hj0, hjA⟩
    have hr_mem : r ∈ Pr := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr.pos, hrT⟩, hr⟩
    rcases hrel with hplus | hminus
    · have hp_mem : p ∈ Ppair u v j true := by
        dsimp [Ppair]
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨hp.pos, hpT⟩, hp, q, hq, ?_⟩
        exact_mod_cast hplus
      dsimp [E]
      exact Finset.mem_biUnion.mpr ⟨k, hk_mem,
        Finset.mem_biUnion.mpr ⟨u, hu_mem,
          Finset.mem_biUnion.mpr ⟨v, hv_mem,
            Finset.mem_biUnion.mpr ⟨j, hj_mem,
              Finset.mem_biUnion.mpr ⟨true, by simp,
                Finset.mem_biUnion.mpr ⟨r, hr_mem,
                  Finset.mem_image.mpr ⟨p, hp_mem, rfl⟩⟩⟩⟩⟩⟩⟩
    · have hp_mem : p ∈ Ppair u v j false := by
        dsimp [Ppair]
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨hp.pos, hpT⟩, hp, q, hq, ?_⟩
        have h1 : (v : ℤ) * (q : ℤ) + (j : ℤ) = (u : ℤ) * (p : ℤ) := by exact_mod_cast hminus
        linarith
      dsimp [E]
      exact Finset.mem_biUnion.mpr ⟨k, hk_mem,
        Finset.mem_biUnion.mpr ⟨u, hu_mem,
          Finset.mem_biUnion.mpr ⟨v, hv_mem,
            Finset.mem_biUnion.mpr ⟨j, hj_mem,
              Finset.mem_biUnion.mpr ⟨false, by simp,
                Finset.mem_biUnion.mpr ⟨r, hr_mem,
                  Finset.mem_image.mpr ⟨p, hp_mem, rfl⟩⟩⟩⟩⟩⟩⟩

end OMA.P_oeis_a387231_c2_R3_H3

/-! ## 2. Reciprocals in a prime interval -/

/-! A quantitative elementary form of divergence of the sum over primes.
The exponent in the upper limit is intentionally coarse. -/
namespace Rise
open Finset Nat

lemma first_prod (n : ℕ) : ∏ i ∈ Icc 1 n, i = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [e, prod_insert (by simp), ih, factorial_succ]

lemma low_val {k p : ℕ} (hp : p.Prime) (hpk : p ≤ k) :
    k ≤ 4 * ((p-1) * k.factorial.factorization p) := by
  have h := (factorization_le_iff_dvd (factorial_ne_zero _) (factorial_ne_zero _)).2
    (factorial_dvd_factorial (mul_div_le k p)) p
  rw [factorization_factorial_mul hp] at h
  have hl : k/p ≤ k.factorial.factorization p := (Nat.le_add_left _ _).trans h
  have hb : p ≤ p * (k/p) := Nat.le_mul_of_pos_right _ (Nat.div_pos hpk hp.pos)
  have hc := mod_lt k hp.pos
  have hd := div_add_mod k p
  have hi := hp.two_le
  calc
    k ≤ 2*p * (k/p) := by rw [mul_assoc]; omega
    _ ≤ 4*(p-1) * k.factorial.factorization p :=
      Nat.mul_le_mul (by omega) hl
    _ = _ := by ring

lemma smooth_prod_dvd {k X : ℕ} {F : Finset ℕ} (hF : F ⊆ smoothNumbersUpTo X k) :
    (∏ i ∈ F, i)^k ∣ k.factorial^(4*X) := by
  have hmem : ∀ n ∈ F, n ≤ X ∧ n ≠ 0 ∧ ∀ p ∈ n.primeFactorsList, p < k := by
    intro n hn
    simpa only [mem_smoothNumbersUpTo, mem_smoothNumbers] using hF hn
  have h0 : ∏ i ∈ F, i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi => (hmem i hi).2.1
  have hd : (∏ i ∈ F, i) ∣ X.factorial := by
    rw [← first_prod]
    refine prod_dvd_prod_of_subset _ _ _ ?_
    intro n hn
    exact mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (hmem n hn).2.1, (hmem n hn).1⟩
  rw [← factorization_le_iff_dvd (pow_ne_zero _ h0) (pow_ne_zero _ (factorial_ne_zero _)),
    factorization_pow, factorization_pow, Finsupp.le_def]
  intro p
  simp only [Finsupp.smul_apply, smul_eq_mul]
  by_cases hdv : p ∣ ∏ i ∈ F, i
  · by_cases hp : p.Prime
    · obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdv
      have hpk := (hmem i hi).2.2 p ((mem_primeFactorsList (hmem i hi).2.1).mpr ⟨hp,hpi⟩)
      have hfac := (factorization_le_iff_dvd h0 (factorial_ne_zero _)).mpr hd p
      have h2 := hp.two_le
      apply Nat.le_of_mul_le_mul_left _ (show 0 < p-1 by omega)
      calc
        _ ≤ (p-1) * (k * X.factorial.factorization p) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hfac)
        _ = k * ((p-1) * X.factorial.factorization p) := by ring
        _ ≤ k * X := by rw [sub_one_mul_factorization_factorial hp]; gcongr; omega
        _ ≤ 4 * ((p-1) * k.factorial.factorization p) * X :=
          Nat.mul_le_mul_right _ (low_val hp hpk.le)
        _ = _ := by ring
    · simp [factorization_eq_zero_of_not_prime _ hp]
  · simp [factorization_eq_zero_of_not_dvd hdv]

lemma smooth_half (k : ℕ) (hk : 2 ≤ k) :
    2 * (smoothNumbersUpTo (k^40) k).card ≤ k^40 := by
  let X := k^40
  let F := smoothNumbersUpTo X k
  let U := F.filter (k^20 ≤ ·)
  have hu : (k^(20*U.card))^k ≤ (k^k)^(4*X) := by
    calc
      _ = (∏ _i ∈ U, k^20)^k := by rw [prod_const, pow_mul]
      _ ≤ (∏ i ∈ U, i)^k := by
        gcongr
        exact (mem_filter.mp ‹_ ∈ U›).2
      _ ≤ k.factorial^(4*X) := le_of_dvd (by positivity) (smooth_prod_dvd (filter_subset _ F))
      _ ≤ _ := Nat.pow_le_pow_left (factorial_le_pow _) _
  rw [← pow_mul, ← pow_mul, mul_comm k (4*X)] at hu
  have hcard := Nat.le_of_mul_le_mul_right ((Nat.pow_le_pow_iff_right hk).mp hu) (by omega : 0 < k)
  have hl : (F.filter (¬ k^20 ≤ ·)).card ≤ k^20 := by
    apply le_trans (b := (range (k^20)).card) _ (card_range _).le
    apply card_le_card
    exact fun i hi => mem_range.mpr (not_le.mp (mem_filter.mp hi).2)
  have hf := Finset.card_filter_add_card_filter_not (s := F) (fun i => k^20 ≤ i)
  have hx : 4*k^20 ≤ X := by
    have he : 4 ≤ k^20 := calc
      _ = 2^2 := by decide
      _ ≤ k^2 := Nat.pow_le_pow_left hk _
      _ ≤ k^20 := Nat.pow_le_pow_right (by omega) (by decide)
    calc
      _ ≤ k^20*k^20 := Nat.mul_le_mul_right _ he
      _ = _ := (pow_add k 20 20).symm
  change 2 * F.card ≤ X
  change U.card + _ = _ at hf
  omega

noncomputable def weight (F : Finset ℕ) : ℝ := ∑ p ∈ F, 1 / (p:ℝ)

lemma weight_nn (F : Finset ℕ) : 0 ≤ weight F := by unfold weight; positivity

lemma weight_mono {F G : Finset ℕ} (h : F ⊆ G) : weight F ≤ weight G :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

lemma prime_weight (k : ℕ) (hk : 2 ≤ k) :
    1/2 ≤ weight (primesBelow (k^40+1) \ primesBelow k) := by
  have h := smooth_half k hk
  have hr : k^40 ≤ 2*(roughNumbersUpTo (k^40) k).card := by
    have := smoothNumbersUpTo_card_add_roughNumbersUpTo_card (k^40) k
    omega
  have hr' : (k:ℝ)^40 ≤ 2*((roughNumbersUpTo (k^40) k).card : ℝ) := by exact_mod_cast hr
  have hub := roughNumbersUpTo_card_le' (k^40) k
  rw [Nat.cast_pow] at hub
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)^40 by positivity)
  unfold weight
  linarith

def window (k R : ℕ) := primesBelow (R+1) \ primesBelow (k+1)

lemma mem_window {k R p : ℕ} : p ∈ window k R ↔ k < p ∧ p ≤ R ∧ p.Prime := by
  simp only [window, mem_sdiff, mem_primesBelow]
  grind

lemma many_primes (h : ℕ) : ∃ d : ℕ, 0 < d ∧ ∀ k : ℕ, 2 ≤ k → (h:ℝ)/2 ≤ weight (window k (k^d)) := by
  induction h with
  | zero => exact ⟨1, by decide, fun k _ => by simpa using weight_nn (window k k)⟩
  | succ n ih =>
    obtain ⟨d,hd,H⟩ := ih
    refine ⟨d*80, by positivity, ?_⟩
    intro k hk
    let r := k^d
    have hr : 2 ≤ r := hk.trans (Nat.le_self_pow hd.ne' _)
    have hv : (r+1)^40 ≤ k^(d*80) := by
      calc
        _ ≤ (r^2)^40 := Nat.pow_le_pow_left (by nlinarith) _
        _ = _ := by rw [← pow_mul, pow_mul k d 80]
    let F := primesBelow ((r+1)^40+1) \ primesBelow (r+1)
    have hdj : Disjoint (window k r) F := by
      rw [disjoint_left]
      exact fun p hp he => (mem_sdiff.mp he).2 (mem_sdiff.mp hp).1
    have hs : window k r ∪ F ⊆ window k (k^(d*80)) := by
      intro p hp
      rw [mem_window]
      rcases mem_union.mp hp with hp|hp
      · obtain ⟨a,b,c⟩ := mem_window.mp hp
        exact ⟨a,b.trans (Nat.pow_le_pow_right (by omega) (by omega : d ≤ d*80)),c⟩
      · obtain ⟨a,b,c⟩ := (mem_window (k:=r) (R:=(r+1)^40)).mp hp
        have hkr : k ≤ r := Nat.le_self_pow hd.ne' _
        exact ⟨by omega,by omega,c⟩
    have hl := weight_mono hs
    have he : weight (window k r ∪ F) = weight (window k r) + weight F := sum_union hdj
    rw [he] at hl
    have hf : 1/2 ≤ weight F := prime_weight (r+1) (by omega)
    push_cast
    linarith [show (n:ℝ)/2 ≤ weight (window k r) from H k hk]
end Rise

/-! ## 3. Finite counts and arithmetic progressions -/

namespace Rise
open Finset
open scoped Classical
noncomputable section
def mass {α : Type} (X : Finset α) : ℝ := X.card
variable {α β : Type}

@[simp] lemma mass_empty : mass (∅ : Finset α) = 0 := by simp [mass]
lemma mass_nn (X : Finset α) : 0 ≤ mass X := Nat.cast_nonneg _
lemma mass_mono {X Y : Finset α} (h : X ⊆ Y) : mass X ≤ mass Y :=
  Nat.cast_le.mpr (card_le_card h)
lemma mass_union [DecidableEq α] {X Y : Finset α} (h : Disjoint X Y) :
    mass (X ∪ Y) = mass X + mass Y := by
  simp [mass, card_union_of_disjoint h]
lemma mass_union_le [DecidableEq α] (X Y : Finset α) : mass (X ∪ Y) ≤ mass X + mass Y := by
  unfold mass
  exact_mod_cast card_union_le X Y
lemma mass_sub [DecidableEq α] {X Y Z : Finset α} (h : X ⊆ Y ∪ Z) :
    mass X ≤ mass Y + mass Z := (mass_mono h).trans (mass_union_le _ _)
lemma mass_image_le [DecidableEq β] (f : α → β) (X : Finset α) : mass (X.image f) ≤ mass X :=
  Nat.cast_le.mpr card_image_le
lemma mass_inj {X : Finset α} {Y : Finset β} {f : α → β}
    (h : ∀ n ∈ X, f n ∈ Y) (hi : Set.InjOn f ↑X) : mass X ≤ mass Y :=
  Nat.cast_le.mpr (card_le_card_of_injOn f h hi)
lemma mass_prod (X : Finset α) (Y : Finset β) : mass (X ×ˢ Y) = mass X * mass Y := by
  simp [mass]
lemma mass_filter_add (X : Finset α) (P : α → Prop) [DecidablePred P] [∀ x, Decidable (¬ P x)] :
    mass (X.filter P) + mass (X.filter fun i => ¬ P i) = mass X := by
  unfold mass
  exact_mod_cast card_filter_add_card_filter_not P
lemma mass_split [DecidableEq β] {X : Finset α} {Y Z : Finset β} {f : α → β}
    (h : ∀ n ∈ X, f n ∈ Y ∨ f n ∈ Z) (hi : Set.InjOn f ↑X) :
    mass X ≤ mass Y + mass Z :=
  (mass_inj (Y := Y ∪ Z) (fun n hn => mem_union.mpr (h n hn)) hi).trans (mass_union_le _ _)
lemma mass_biUnion_le [DecidableEq α] {X : Finset α} {s : Finset β} {f : β → Finset α}
    (h : ∀ x ∈ X, ∃ i ∈ s, x ∈ f i) :
    mass X ≤ ∑ i ∈ s, mass (f i) := by
  have sub : X ⊆ s.biUnion f := fun x hx => mem_biUnion.mpr (h x hx)
  refine (mass_mono sub).trans ?_
  simp only [mass, ← Nat.cast_sum, Nat.cast_le]
  exact card_biUnion_le
lemma mass_cover [DecidableEq α] {X : Finset α} {s : Finset β} {f : β → Finset α} {g : β → ℝ}
    (h : ∀ x ∈ X, ∃ i ∈ s, x ∈ f i)
    (hbound : ∀ i ∈ s, mass (f i) ≤ g i) :
    mass X ≤ ∑ i ∈ s, g i :=
  (mass_biUnion_le h).trans (sum_le_sum hbound)
lemma mass_cover_const [DecidableEq α] {X : Finset α} {s : Finset β} {f : β → Finset α} {C : ℝ}
    (h : ∀ x ∈ X, ∃ i ∈ s, x ∈ f i)
    (hbound : ∀ i ∈ s, mass (f i) ≤ C) :
    mass X ≤ mass s * C := by
  simpa [mass] using mass_cover (g:=fun _ => C) h hbound

def seg (a L : ℕ) := Ico a (a+L)
def prog (a L d v : ℕ) := (seg a L).filter fun n => n ≡ v [MOD d]
@[simp] lemma mem_seg {a L n : ℕ} : n ∈ seg a L ↔ a ≤ n ∧ n < a+L := mem_Ico
@[simp] lemma mem_prog {a L d v n : ℕ} :
    n ∈ prog a L d v ↔ n ∈ seg a L ∧ n ≡ v [MOD d] := mem_filter
@[simp] lemma mass_seg (a L : ℕ) : mass (seg a L) = L := by simp [seg,mass]
@[simp] lemma prog_one (a L v : ℕ) : prog a L 1 v = seg a L := by
  ext n
  simp [Nat.ModEq, Nat.mod_one]
@[simp] lemma mass_Icc_one (n : ℕ) : mass (Icc 1 n) = n := by simp [mass]

lemma prog_est (a L v : ℕ) {d : ℕ} (hd : 0 < d) :
    |mass (prog a L d v) - (L:ℝ)/d| ≤ 1 := by
  have h : |((prog a L d v).card : ℚ) - (L:ℚ)/d| ≤ 1 := by
    have e : ((prog a L d v).card : ℤ) =
        max (⌈(((a+L:ℕ):ℚ) - v) / d⌉ - ⌈((a:ℚ) - v) / d⌉) 0 :=
      Nat.Ico_filter_modEq_card _ _ hd v
    rw [← Int.cast_natCast (R:=ℚ), e, Int.cast_max, Int.cast_sub, Int.cast_zero]
    have eq : (((a+L:ℕ):ℚ) - v)/d = ((a:ℚ)-v)/d + (L:ℚ)/d := by push_cast; ring
    rw [eq]
    generalize (((a:ℚ)-v)/d) = t
    have hpos : 0 ≤ (L:ℚ)/d := by positivity
    rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add]
    constructor
    · exact le_max_of_le_left (by linarith [Int.ceil_lt_add_one t,Int.le_ceil (t+(L:ℚ)/d)])
    · exact max_le (by linarith [Int.ceil_lt_add_one (t+(L:ℚ)/d),Int.le_ceil t]) (by positivity)
  unfold mass
  simpa using (Rat.cast_le (K:=ℝ)).mpr h

lemma prog_lo (a L v : ℕ) {d : ℕ} (hd : 0 < d) :
    (L:ℝ)/d - 1 ≤ mass (prog a L d v) := by linarith [(abs_le.mp (prog_est a L v hd)).1]
lemma prog_hi (a L v : ℕ) {d : ℕ} (hd : 0 < d) :
    mass (prog a L d v) ≤ (L:ℝ)/d + 1 := by linarith [(abs_le.mp (prog_est a L v hd)).2]

lemma crt_iff {d p v b n : ℕ} (hc : d.Coprime p) :
    n ≡ Nat.chineseRemainder hc v b [MOD d*p] ↔
      n ≡ v [MOD d] ∧ n ≡ b [MOD p] := by
  constructor
  · intro h
    exact ⟨(h.of_mul_right _).trans (Nat.chineseRemainder hc v b).prop.1,
           (h.of_mul_left _).trans (Nat.chineseRemainder hc v b).prop.2⟩
  · exact fun h => Nat.chineseRemainder_modEq_unique hc h.1 h.2
end
end Rise

/-! ## 4. A truncated sieve for arbitrary residue classes -/

namespace Rise
open Finset
open scoped Classical
noncomputable section

def PrimeSet (F : Finset ℕ) := ∀ p ∈ F, Nat.Prime p
def independent (d : ℕ) (F : Finset ℕ) := ∀ p ∈ F, Nat.Coprime d p
def pass (b : ℕ → ℕ) (F : Finset ℕ) (n : ℕ) : Prop := ∀ p ∈ F, ¬ n ≡ b p [MOD p]
def sift (a L d v : ℕ) (b : ℕ → ℕ) (F : Finset ℕ) :=
  (prog a L d v).filter (pass b F)
def density (F : Finset ℕ) : ℝ := ∏ p ∈ F, (1 - 1 / (p:ℝ))

lemma density_bounds {F : Finset ℕ} (hp : PrimeSet F) :
    0 ≤ density F ∧ density F ≤ 1 := by
  have h : ∀ p ∈ F, 0 ≤ 1 - 1 / (p:ℝ) := by
    intro p h
    have ha : (1:ℝ) ≤ p := by exact_mod_cast (hp p h).one_lt.le
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) ha |>.trans (by norm_num))
  exact ⟨prod_nonneg h, prod_le_one h fun _ _ => sub_le_self _ (by positivity)⟩

lemma sift_insert (a L d v p : ℕ) (b : ℕ → ℕ) (F : Finset ℕ) (hc : d.Coprime p) :
    mass (sift a L d v b (insert p F)) =
      mass (sift a L d v b F) -
      mass (sift a L (d*p) (Nat.chineseRemainder hc v (b p)) b F) := by
  let U := sift a L d v b F
  have e1 : sift a L d v b (insert p F) = U.filter fun n => ¬ n ≡ b p [MOD p] := by
    ext n
    simp only [U,sift,mem_filter, pass, forall_mem_insert]
    tauto
  have e2 : sift a L (d*p) (Nat.chineseRemainder hc v (b p)) b F =
      U.filter fun n => n ≡ b p [MOD p] := by
    ext n
    simp only [U,sift,mem_filter,mem_prog,crt_iff hc]
    tauto
  rw [e1,e2,eq_sub_iff_add_eq,add_comm]
  exact mass_filter_add _ _

lemma binom_step (m k : ℕ) :
    ((m:ℝ)+1)^(k+1) + ((m:ℝ)+1)^k ≤ ((m:ℝ)+1+1)^(k+1) := by
  have h := pow_add_mul_le_add_pow (a:=(m:ℝ)+1) (b:=1) (by positivity) (by positivity) (k+1)
  simp only [Nat.add_sub_cancel, mul_one, Nat.cast_add, Nat.cast_one] at h
  linarith [show 0 ≤ (k:ℝ)*((m:ℝ)+1)^k by positivity]

lemma fac_step (k : ℕ) {r t w : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hw : 0 ≤ w) :
    r * (w^(k+1)/(k+1).factorial) + (r*t)*(w^k/k.factorial) ≤
      r * ((w+t)^(k+1)/(k+1).factorial) := by
  have h := pow_add_mul_le_add_pow hw (show 0 ≤ 2*w+t by positivity) (k+1)
  simp only [Nat.add_sub_cancel] at h
  calc
    _ = r * ((w^(k+1) + ((k+1:ℕ):ℝ) * w^k * t)/(k+1).factorial) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      have h0 : 0 < (k.factorial:ℝ) := by positivity
      have h1 : 0 < ((k+1:ℕ):ℝ) := by positivity
      field_simp
    _ ≤ _ := by gcongr

/-! The truncation estimate follows by induction directly on the sieve. At depth
zero the trivial count suffices. The excluded residue has one fewer free level.
Thus no hypothesis on the size of the product of all sieving primes is needed. -/
lemma sift_est (a L : ℕ) (b : ℕ → ℕ) {F : Finset ℕ} (hF : PrimeSet F)
    (d v k : ℕ) (hd : 0 < d) (hc : independent d F) :
    |mass (sift a L d v b F) - (L:ℝ)/d * density F| ≤
      (mass F+1)^k + (L:ℝ)/d*(weight F^k/k.factorial) := by
  induction F using Finset.induction_on generalizing d v k with
  | empty =>
    have es : sift a L d v b ∅ = prog a L d v := by ext; simp [sift,pass]
    rw [es]
    simpa [sift,pass,density,weight] using
      (prog_est a L v hd).trans (show (1:ℝ) ≤ 1 + (L:ℝ)/d*(0^k/k.factorial) by
        exact le_add_of_nonneg_right (by positivity))
  | @insert p F hn ih =>
    have hp := hF p (mem_insert_self p F)
    have hF' : PrimeSet F := fun q hq => hF q (mem_insert_of_mem hq)
    have hdp := hc p (mem_insert_self p F)
    have hc' : independent d F := fun q hq => hc q (mem_insert_of_mem hq)
    cases k with
    | zero =>
      have hmod := (mass_mono (filter_subset (pass b (insert p F)) (prog a L d v))).trans
        (prog_hi a L v hd)
      have hpos := mass_nn (sift a L d v b (insert p F))
      have hl := density_bounds hF
      have hh : 0 ≤ (L:ℝ)/d := by positivity
      rw [pow_zero,pow_zero,Nat.factorial_zero,Nat.cast_one, div_one,mul_one,abs_le]
      change mass (sift _ _ _ _ _ _) ≤ _ at hmod
      constructor
      · linarith [mul_le_mul_of_nonneg_left hl.2 hh]
      · linarith [mul_nonneg hh hl.1]
    | succ k =>
      have hcp : independent (d*p) F := by
        intro q hq
        exact Nat.coprime_mul_iff_left.mpr
          ⟨hc' q hq, (Nat.coprime_primes hp (hF' q hq)).mpr (fun e => hn (e ▸ hq))⟩
      have h1 := ih hF' d v (k+1) hd hc'
      have h2 := ih hF' (d*p) (Nat.chineseRemainder hdp v (b p)) k (Nat.mul_pos hd hp.pos) hcp
      have he : density (insert p F) = (1-1/(p:ℝ))*density F := prod_insert hn
      have hw : weight (insert p F) = weight F + 1/(p:ℝ) := by
        unfold weight
        rw [sum_insert hn,add_comm]
      have hm : mass (insert p F) = mass F+1 := by simp [mass,hn]
      have heq : (L:ℝ)/((d*p:ℕ):ℝ) = (L:ℝ)/d * (1/(p:ℝ)) := by push_cast; ring
      rw [heq] at h2
      rw [sift_insert a L d v p b F hdp, he, hw, hm]
      have hb := binom_step F.card k
      have hf := fac_step k (show 0 ≤ (L:ℝ)/d by positivity)
        (show 0 ≤ 1/(p:ℝ) by positivity) (weight_nn F)
      rw [abs_le] at h1 h2 ⊢
      change (mass F+1)^(k+1) + _ ≤ _ at hb
      change _ ≤ (mass F+1+1)^(k+1) at hb
      change (mass F+1)^(k+1) + (mass F+1)^k ≤ _ at hb
      constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,hb,hf]
end
end Rise

/-! ## 5. Uniform bounds for thin subsets -/

namespace Rise
open Finset Filter
open scoped Classical
noncomputable section

lemma reciprocal_le {p : ℕ} (hp : p.Prime) : 1/(p:ℝ) ≤ 1 := by
  have a : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_lt.le
  exact (one_div_le_one_div_of_le (by norm_num) a).trans (by norm_num)

lemma crop {F : Finset ℕ} (hF : PrimeSet F) {u : ℝ} (hu : 0 < u) (hw : u ≤ weight F) :
    ∃ E ⊆ F, u ≤ weight E ∧ weight E ≤ u + 1 := by
  let Q := F.powerset.filter fun E => u ≤ weight E
  have hQ : Q.Nonempty := ⟨F, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl F),hw⟩⟩
  obtain ⟨E,hE,hmin⟩ := exists_min_image Q Finset.card hQ
  obtain ⟨es, he⟩ := mem_filter.mp hE
  have hs := mem_powerset.mp es
  refine ⟨E,hs,he,?_⟩
  have hen : E.Nonempty := by
    by_contra! h
    rw [h] at he
    simp [weight] at he
    linarith
  obtain ⟨p,hp⟩ := hen
  have hsmall : weight (E.erase p) < u := by
    by_contra! h
    exact (card_erase_lt_of_mem hp).not_ge (hmin (E.erase p)
      (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset p E).trans hs),h⟩))
  have heq : weight (E.erase p) + 1/(p:ℝ) = weight E :=
    sum_erase_add E (fun q => 1/(q:ℝ)) hp
  linarith [reciprocal_le (hF p (hs hp))]

lemma density_exp {F : Finset ℕ} (hF : PrimeSet F) :
    density F ≤ (Real.exp (weight F))⁻¹ := by
  rw [← Real.exp_neg,weight,← sum_neg_distrib,Real.exp_sum]
  refine prod_le_prod (fun p hp => sub_nonneg.mpr (reciprocal_le (hF p hp))) ?_
  intro p _
  linarith [Real.add_one_le_exp (-(1/(p:ℝ)))]

lemma density_inv {F : Finset ℕ} (hF : PrimeSet F) :
    density F ≤ 1/(weight F + 1) := by
  rw [one_div]
  exact (density_exp hF).trans (one_div_le_one_div_of_le
    (show 0 < weight F + 1 by linarith [weight_nn F]) (Real.add_one_le_exp _) |>.trans
      (by simp [one_div]) |>.trans' (by simp [one_div]))

lemma density_small {F : Finset ℕ} (hF : PrimeSet F) (hw : 5 ≤ weight F) :
    density F ≤ 1/100 := by
  have e : 100 ≤ Real.exp (weight F) := by
    calc
      100 ≤ (2.7 : ℝ)^5 := by norm_num
      _ ≤ Real.exp 1 ^ 5 := by gcongr; linarith [Real.exp_one_gt_d9]
      _ = Real.exp ((5:ℕ)*1) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by simpa using hw)
  exact (density_exp hF).trans (by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) e)

lemma density_gain {F : Finset ℕ} (hF : PrimeSet F) (hw : weight F ≤ 6) :
    weight F ≤ 7*(1-density F) := by
  have h := density_inv hF
  have h0 := weight_nn F
  have ht : density F * (weight F+1) ≤ 1 := (le_div_iff₀ (by linarith : 0 < weight F+1)).mp h
  nlinarith [(density_bounds hF).2]

lemma window_primes (S R : ℕ) : PrimeSet (window S R) :=
  fun _p hp => (mem_window.mp hp).2.2

lemma bound_mass {F : Finset ℕ} {R : ℕ} (hF : PrimeSet F) (h : ∀ p ∈ F, p ≤ R) :
    mass F ≤ R := by
  rw [← mass_Icc_one]
  apply mass_mono
  exact fun p hp => mem_Icc.mpr ⟨(hF p hp).pos,h p hp⟩

def blind (a L d v S R r j : ℕ) :=
    (prog a L d v).filter fun n => ∀ p ∈ window S R, p ≠ r → ¬ r*n ≡ j [MOD p]

lemma shift_residue {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (hne : p ≠ r) (j : ℕ) :
    ∃ b : ℕ, ∀ n : ℕ, n ≡ b [MOD p] → r*n ≡ j [MOD p] := by
  have hc := (Nat.coprime_primes hr hp).mpr (Ne.symm hne)
  obtain ⟨k,_,hk⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc hp.one_lt
  have h1 : r*k ≡ 1 [MOD p] := hk.trans (Nat.mod_eq_of_lt hp.one_lt).symm
  refine ⟨k*j,fun n hn => (hn.mul_left r).trans ?_⟩
  simpa [Nat.mul_assoc] using h1.mul_right j

lemma blind_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ H k : ℕ, 0 < k ∧ ∀ a L d v S R r j : ℕ, 0 < d → d ∣ r → r.Prime →
      (H:ℝ) ≤ weight (window S R) →
      mass (blind a L d v S R r j) ≤ δ*((L:ℝ)/d) + ((R:ℝ)+1)^k := by
  obtain ⟨h,hh⟩ := exists_nat_gt (2/δ)
  have hh0 : 0 < (h:ℝ) := lt_trans (by positivity : (0:ℝ) < 2/δ) hh
  obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop 0).and
    ((FloorSemiring.tendsto_pow_div_factorial_atTop ((h:ℝ)+1)).eventually_lt_const
      (show 0 < δ/2 by positivity))).exists
  change ((h:ℝ)+1)^k/k.factorial < δ/2 at hk'
  refine ⟨h+1,k,hk,?_⟩
  intro a L d v S R r j hd hdr hr hw
  let Q := window S R
  have hQ : PrimeSet Q := window_primes _ _
  have hE : PrimeSet (Q.erase r) := fun p hp => hQ p (mem_of_mem_erase hp)
  have hwe : (h:ℝ) ≤ weight (Q.erase r) := by
    push_cast at hw
    by_cases hrQ : r ∈ Q
    · have he : weight (Q.erase r) + 1/(r:ℝ) = weight Q :=
        sum_erase_add Q (fun p => 1/(p:ℝ)) hrQ
      change _ ≤ weight Q at hw
      linarith [reciprocal_le hr]
    · rw [erase_eq_of_notMem hrQ]
      change _ ≤ weight Q at hw
      linarith
  obtain ⟨F,hs,hl,hu⟩ := crop hE hh0 hwe
  have hF : PrimeSet F := fun p hp => hE p (hs hp)
  have hc : independent d F := fun p hp => Nat.Coprime.of_dvd_left hdr
    ((Nat.coprime_primes hr (hF p hp)).mpr (mem_erase.mp (hs hp)).1.symm)
  have hf : ∀ p ∈ F, ∃ b : ℕ, ∀ n : ℕ, n ≡ b [MOD p] → r*n ≡ j [MOD p] :=
    fun p hp => shift_residue hr (hF p hp) (mem_erase.mp (hs hp)).1 j
  choose! b hb using hf
  have hsub : blind a L d v S R r j ⊆ sift a L d v b F := by
    intro n hn
    obtain ⟨hnv,hsn⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hnv, ?_⟩
    intro p hp he
    obtain ⟨h1,h2⟩ := mem_erase.mp (hs hp)
    exact hsn p h2 h1 (hb p hp n he)
  have ds : density F ≤ δ/2 := by
    have ht : 2 < (h:ℝ) * δ := (div_lt_iff₀ hδ).mp hh
    refine (density_inv hF).trans ?_
    apply (div_le_iff₀ (show 0 < weight F+1 by linarith)).mpr
    nlinarith
  have ts : weight F^k/k.factorial ≤ δ/2 := by
    apply le_trans _ hk'.le
    have := weight_nn F
    gcongr
  have hm : mass F ≤ R := bound_mass hF fun p hp =>
    (mem_window.mp (mem_of_mem_erase (hs hp))).2.1
  have hsieve := (abs_le.mp (sift_est a L b hF d v k hd hc)).2
  have em : (mass F+1)^k ≤ ((R:ℝ)+1)^k := by have := mass_nn F; gcongr
  have hl0 : 0 ≤ (L:ℝ)/d := by positivity
  apply (mass_mono hsub).trans
  linarith [mul_le_mul_of_nonneg_left ds hl0,mul_le_mul_of_nonneg_left ts hl0]

lemma blind_fixed (δ : ℝ) (hδ : 0 < δ) (S : ℕ) (hs : 2 ≤ S) :
    ∃ R C : ℕ, S ≤ R ∧ ∀ a L d v r j : ℕ, 0 < d → d ∣ r → r.Prime →
      mass (blind a L d v S R r j) ≤ δ*((L:ℝ)/d) + C := by
  obtain ⟨H,k,_,hb⟩ := blind_bound δ hδ
  obtain ⟨w,hw,hwt⟩ := many_primes (2*H)
  have hz : (H:ℝ) ≤ weight (window S (S^w)) := by
    have := hwt S hs
    push_cast at this
    linarith
  refine ⟨S^w, (S^w+1)^k, Nat.le_self_pow hw.ne' _,?_⟩
  intro a L d v r j hd hdr hr
  simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_one] using hb a L d v S (S^w) r j hd hdr hr hz
end
end Rise

/-! ## 6. The fraction of a block covered by a prime set -/

namespace Rise
open Finset
open scoped Classical
noncomputable section

def hit (F : Finset ℕ) (n : ℕ) := ∃ p ∈ F, p ∣ n
def covered (a L d v : ℕ) (F : Finset ℕ) := (prog a L d v).filter (hit F)

lemma hit_mono {E F : Finset ℕ} (h : E ⊆ F) {n : ℕ} (hn : hit E n) : hit F n := by
  obtain ⟨p,hp,hd⟩ := hn
  exact ⟨p,h hp,hd⟩

lemma split_covered (a L d v : ℕ) (F : Finset ℕ) :
    mass (covered a L d v F) + mass (sift a L d v (fun _ => 0) F) =
      mass (prog a L d v) := by
  have e : sift a L d v (fun _ => 0) F = (prog a L d v).filter fun n => ¬ hit F n := by
    ext n
    simp only [sift,mem_filter,pass,hit, Nat.modEq_zero_iff_dvd,not_exists,not_and]
  rw [e]
  exact mass_filter_add _ _

lemma order_small {F : Finset ℕ} {R : ℕ} (hF : PrimeSet F) (h : ∀ p ∈ F, p ≤ R)
    (hne : F.Nonempty) : 1 ≤ ((R:ℝ)+1) * weight F := by
  obtain ⟨p,hp⟩ := hne
  have he : weight {p} ≤ weight F := weight_mono (singleton_subset_iff.mpr hp)
  simp only [weight,sum_singleton] at he
  have h1 : 0 < (p:ℝ) := by exact_mod_cast (hF p hp).pos
  have hr : (p:ℝ) ≤ R := by exact_mod_cast h p hp
  calc
    _ = (p:ℝ) * (1/p) := by field_simp
    _ ≤ _ := by gcongr
                · linarith
                · exact he

lemma order_fact {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 6) :
    w^60 / (60 : ℕ).factorial ≤ w / 10000 := by
  have hs : (6:ℝ)^59 / (60:ℕ).factorial ≤ 1/10000 := by
    have he : 10000 * 6^59 ≤ (60:ℕ).factorial := by decide
    have he' : (10000:ℝ)*6^59 ≤ ((60:ℕ).factorial:ℝ) := by exact_mod_cast he
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  calc
    _ = w * (w^59 / (60:ℕ).factorial) := by ring
    _ ≤ w * (6^59 / (60:ℕ).factorial) := by gcongr
    _ ≤ w * (1/10000) := mul_le_mul_of_nonneg_left hs hw
    _ = _ := by ring

lemma cover_est {F : Finset ℕ} {R L d : ℕ} (a v : ℕ) (hF : PrimeSet F)
    (h : ∀ p ∈ F, p ≤ R) (hd : 0 < d) (hc : independent d F)
    (hw : weight F ≤ 6) (hs : 10000*((R:ℝ)+1)^61 ≤ (L:ℝ)/d) :
    |mass (covered a L d v F) - (L:ℝ)/d * (1-density F)| ≤
       (L:ℝ)/d * weight F / 1000 := by
  by_cases hne : F.Nonempty
  · let U := (L:ℝ)/d
    have h0 : 0 ≤ U := by unfold U; positivity
    have hb : (mass F+1)^60 ≤ U*weight F/10000 := by
      have hmm := bound_mass hF h
      have hw0 := weight_nn F
      calc
        _ ≤ ((R:ℝ)+1)^60 := by have := mass_nn F; gcongr
        _ = ((R:ℝ)+1)^60*1 := (mul_one _).symm
        _ ≤ ((R:ℝ)+1)^60 * (((R:ℝ)+1) * weight F) := by
          exact mul_le_mul_of_nonneg_left (order_small hF h hne) (by positivity)
        _ = ((R:ℝ)+1)^61 * weight F := by rw [← mul_assoc,← pow_succ]
        _ ≤ U*weight F/10000 := by
          change 10000*_ ≤ U at hs
          linarith [mul_le_mul_of_nonneg_right hs hw0]
    have ho : 1 ≤ (mass F+1)^60 := one_le_pow₀ (by linarith [mass_nn F])
    have ht := mul_le_mul_of_nonneg_left (order_fact (weight_nn F) hw) h0
    have ha := sift_est a L (fun _ => 0) hF d v 60 hd hc
    have hp := prog_est a L v hd
    have he := split_covered a L d v F
    rw [abs_le] at ha hp ⊢
    dsimp [U] at *
    constructor <;> linarith only [ht,hb,ho,ha.1,ha.2,hp.1,hp.2,he]
  · rw [not_nonempty_iff_eq_empty.mp hne]
    have e : covered a L d v ∅ = ∅ := by ext; simp [covered,hit]
    simp [e,weight,density]

lemma select_cover {F : Finset ℕ} {R L d : ℕ} (a : ℕ) (hF : PrimeSet F)
    (h : ∀ p ∈ F, p ≤ R) (hd : 0 < d) (hc : independent d F)
    (hs : 10000*((R:ℝ)+1)^61 ≤ (L:ℝ)/d) :
    ∃ G ⊆ F, weight G ≤ 6 ∧
      mass (covered a L d 0 F) ≤ 1.02 * ((L:ℝ)/d * (1-density G)) := by
  have h0 : 0 ≤ (L:ℝ)/d := by positivity
  by_cases hw : weight F ≤ 6
  · refine ⟨F, Subset.refl _,hw,?_⟩
    have hh := (abs_le.mp (cover_est a 0 hF h hd hc hw hs)).2
    have ht := mul_le_mul_of_nonneg_left (density_gain hF hw) h0
    linarith [mul_nonneg h0 (weight_nn F)]
  · obtain ⟨G,hG,hl,hu⟩ := crop hF (by norm_num : (0:ℝ)<5) (by linarith)
    have hg : PrimeSet G := fun p hp => hF p (hG hp)
    have hsm := density_small hg hl
    have hlarge : 1 ≤ ((R:ℝ)+1)^61 := one_le_pow₀ (by simp)
    refine ⟨G,hG,by linarith,?_⟩
    have hsub : mass (covered a L d 0 F) ≤ mass (prog a L d 0) :=
      mass_mono (filter_subset _ _)
    linarith [prog_hi a L 0 hd, mul_le_mul_of_nonneg_left hsm h0]

lemma gain_cover {F : Finset ℕ} {R L d : ℕ} (a v : ℕ) (hF : PrimeSet F)
    (h : ∀ p ∈ F, p ≤ R) (hd : 0 < d) (hc : independent d F)
    (hw : weight F ≤ 6) (hs : 10000*((R:ℝ)+1)^61 ≤ (L:ℝ)/d) :
    0.99 * ((L:ℝ)/d * (1-density F)) ≤ mass (covered a L d v F) := by
  have h0 : 0 ≤ (L:ℝ)/d := by positivity
  have hh := (abs_le.mp (cover_est a v hF h hd hc hw hs)).1
  have ht := mul_le_mul_of_nonneg_left (density_gain hF hw) h0
  linarith [mul_nonneg h0 (weight_nn F)]
end
end Rise

/-! ## 7. Two unit classes and small primes -/

namespace Rise
open Finset
open scoped Classical
noncomputable section

def Full (m n : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → p ∣ n
def Two (m n : ℕ) := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ ¬ p ∣ m ∧ ¬ q ∣ m ∧ p*q ∣ n
def extPrime (m : ℕ) (Z : ℝ) (p : ℕ) := p.Prime ∧ ¬ p ∣ m ∧ (p:ℝ) ≤ Z
def small (m : ℕ) (Z : ℝ) (n : ℕ) := ∃ r, extPrime m Z r ∧ r ∣ n
def shared (m : ℕ) (Z : ℝ) (n y : ℕ) := ∃ r, extPrime m Z r ∧ r ∣ n ∧ r ∣ y
def rad (m : ℕ) := ∏ p ∈ m.primeFactors, p
def cap (m L : ℕ) : ℝ := (L:ℝ)/rad m
def active (m : ℕ) (Z : ℝ) (Y : Finset ℕ) := (Icc 1 ⌊Z⌋₊).filter fun p =>
  extPrime m Z p ∧ ∃ y ∈ Y, p ∣ y
def tests (m b L : ℕ) (Z : ℝ) (Y : Finset ℕ) (g : ℕ → Prop) :=
  (seg b L).filter fun t => m.Coprime t ∧ g t ∧ ∃ y ∈ Y, shared m Z t y
def reject (b L r : ℕ) (g : ℕ → Prop) := (prog b L r 0).filter fun n => ¬ g n
def row (b L r : ℕ) := prog b L r 0

lemma mem_row {b L r n : ℕ} : n ∈ row b L r ↔ n ∈ seg b L ∧ r ∣ n := by
  rw [row,mem_prog,Nat.modEq_zero_iff_dvd]

lemma rad_le {m : ℕ} (hm : 1 < m) : rad m ≤ m :=
  Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)

lemma rad_dvd_of_full {m n : ℕ} (h : Full m n) : rad m ∣ n :=
  Finset.prod_primes_dvd _ (fun _ hp => (Nat.mem_primeFactors.mp hp).1.prime)
    fun p hp => h p (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1

lemma prime_rad {m p : ℕ} (hm : 1 < m) (hp : p.Prime) (hpm : p ∣ m) : p ∣ rad m :=
  Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp,hpm,by omega⟩)

lemma rad_large {m : ℕ} (hm : 1 < m) (ho : m.Coprime 2) : 2 < rad m := by
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.prime_two.coprime_iff_not_dvd.mp ho.symm) hpm
  have h0 : 0 < rad m := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd m) (by omega)
  exact (show 2 < p by have := hp.two_le; omega).trans_le
    (Nat.le_of_dvd h0 (prime_rad hm hp hpm))

lemma cop_rad {m n v : ℕ} (hm : 1 < m) (hv : m.Coprime v)
    (he : n ≡ v [MOD rad m]) : m.Coprime n := by
  by_contra hn
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show m.gcd n ≠ 1 from hn)
  have hpm := hd.trans (Nat.gcd_dvd_left _ _)
  have hpn := hd.trans (Nat.gcd_dvd_right _ _)
  exact (hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hpm hv))
    ((he.dvd_iff (prime_rad hm hp hpm)).mp hpn)

lemma cap_nn (m L : ℕ) : 0 ≤ cap m L := by unfold cap; positivity

lemma mem_active {m p : ℕ} {Z : ℝ} {Y : Finset ℕ} :
    p ∈ active m Z Y ↔ extPrime m Z p ∧ ∃ y ∈ Y, p ∣ y := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  exact mem_Icc.mpr ⟨h.1.1.pos, Nat.le_floor h.1.2.2⟩

lemma act_prime {m : ℕ} {Z : ℝ} {Y : Finset ℕ} {F : Finset ℕ} (hs : F ⊆ active m Z Y) :
    PrimeSet F := fun _ hp => (mem_active.mp (hs hp)).1.1

lemma act_coprime {m : ℕ} {Z : ℝ} {Y : Finset ℕ} {F : Finset ℕ} (hs : F ⊆ active m Z Y) :
    independent (rad m) F := by
  intro p hp
  have h := (mem_active.mp (hs hp)).1
  exact Nat.Coprime.of_dvd_left (Nat.prod_primeFactors_dvd m)
    (h.1.coprime_iff_not_dvd.mpr h.2.1).symm

structure Block (m a b L R : ℕ) (Z : ℝ) (Y : Finset ℕ) (g : ℕ → Prop) : Prop where
  hm : 1 < m
  odd : m.Coprime 2
  inside : Y ⊆ seg a L
  full : ∀ y ∈ Y, Full m y
  source : ∀ y ∈ Y, small m Z y
  long : 10000*((R:ℝ)+1)^61 ≤ cap m L
  wide : 10*Z ≤ cap m L
  charge : ∀ p, extPrime m Z p → mass (reject b L p g) ≤
      cap m L/1000 * (1/(p:ℝ))

namespace Block
variable {m a b L R : ℕ} {Z : ℝ} {Y : Finset ℕ} {g : ℕ → Prop}
    (h : Block m a b L R Z Y g)
include h
lemma dr : 0 < rad m := Nat.zero_lt_of_lt (rad_large h.hm h.odd)
lemma greater : 2 < rad m := rad_large h.hm h.odd

lemma filter_tests {F : Finset ℕ} (hs : F ⊆ active m Z Y) {n : ℕ} {v : ℕ}
    (hv : m.Coprime v) (hn : n ∈ covered b L (rad m) v F) (hg : g n) :
    n ∈ tests m b L Z Y g := by
  obtain ⟨hn',p,hp,hpn⟩ := mem_filter.mp hn
  obtain ⟨hseg,he⟩ := mem_prog.mp hn'
  obtain ⟨hext,y,hy,hpy⟩ := mem_active.mp (hs hp)
  exact mem_filter.mpr ⟨hseg,cop_rad h.hm hv he,hg,y,hy,p,hext,hpn,hpy⟩

lemma filter_loss {F : Finset ℕ} (hs : F ⊆ active m Z Y) {U : Finset ℕ}
    (hu : ∀ n ∈ U, n ∈ seg b L ∧ hit F n) :
    mass (U.filter fun n => ¬g n) ≤ cap m L/1000 * weight F := by
  rw [weight,mul_sum]
  refine mass_cover (f:=fun p => reject b L p g) ?_ ?_
  · intro n hn
    obtain ⟨hu',hg⟩ := mem_filter.mp hn
    obtain ⟨hsn,p,hp,hd⟩ := hu n hu'
    exact ⟨p,hp,mem_filter.mpr ⟨mem_row.mpr ⟨hsn,hd⟩,hg⟩⟩
  · exact fun p hp => h.charge p (mem_active.mp (hs hp)).1

lemma small_rows {F : Finset ℕ} (hs : F ⊆ active m Z Y) (hr : ∀ p ∈ F, p ≤ R) :
    1.9 * mass (Y.filter (hit F)) ≤ mass (tests m b L Z Y g) := by
  have hsub : Y.filter (hit F) ⊆ covered a L (rad m) 0 F := by
    intro y hy
    obtain ⟨hy,hit⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_row.mpr ⟨h.inside hy,rad_dvd_of_full (h.full y hy)⟩,hit⟩
  obtain ⟨G,hG,hg,hub⟩ := select_cover a (act_prime hs) hr h.dr (act_coprime hs) h.long
  have ha := hG.trans hs
  let U := fun v => covered b L (rad m) v G
  have hl : ∀ v, 0.99 * (cap m L * (1-density G)) ≤ mass (U v) :=
    fun v => gain_cover b v (act_prime ha) (fun p hp => hr p (hG hp)) h.dr
      (act_coprime ha) hg h.long
  have hdj : Disjoint (U 1) (U 2) := by
    rw [disjoint_left]
    intro n h1 h2
    have e1 := (mem_prog.mp (mem_filter.mp h1).1).2
    have e2 := (mem_prog.mp (mem_filter.mp h2).1).2
    exact (by decide : (1:ℕ) ≠ 2) ((e1.symm.trans e2).eq_of_lt_of_lt
      (lt_trans (by decide) h.greater) h.greater)
  have hpos : (U 1 ∪ U 2).filter g ⊆ tests m b L Z Y g := by
    intro n hn
    obtain ⟨hn,hg'⟩ := mem_filter.mp hn
    rcases mem_union.mp hn with hn|hn
    · exact h.filter_tests ha (Nat.coprime_one_right _) hn hg'
    · exact h.filter_tests ha h.odd hn hg'
  have hm := h.filter_loss ha (U:=U 1 ∪ U 2) (by
    intro n hn
    rcases mem_union.mp hn with hn|hn <;>
      exact ⟨(mem_prog.mp (mem_filter.mp hn).1).1,(mem_filter.mp hn).2⟩)
  have ht := mass_filter_add (U 1 ∪ U 2) g
  rw [mass_union hdj] at ht
  have hv := mul_le_mul_of_nonneg_left (density_gain (act_prime ha) hg) (cap_nn m L)
  change _ ≤ 1.02 * (cap m L * (1-density G)) at hub
  have hn := mul_nonneg (cap_nn m L) (weight_nn G)
  linarith only [hl 1,hl 2,mass_mono hsub,hub,mass_mono hpos,hm,ht,hv,hn]
end Block
end
end Rise

/-! ## 8. Large primes and the block comparison -/

namespace Rise
open Finset
open scoped Classical
noncomputable section

/-- A transposed incidence count, with a real-valued uniform bound. -/
lemma incidence {α β : Type} (X : Finset α) (F : Finset β)
    (p : β → α → Prop) [∀ y, DecidablePred (p y)]
    [∀ x, DecidablePred fun y => p y x] :
    ∑ y ∈ F, mass (X.filter (p y)) =
      ∑ x ∈ X, mass (F.filter fun y => p y x) := by
  simp only [mass,card_filter, Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  exact sum_comm

lemma few_large {n R K : ℕ} {F : Finset ℕ} (hF : PrimeSet F) (hR : ∀ p ∈ F, R < p)
    (hn : 0 < n) (h : n < (R+1)^K) :
    mass (F.filter fun p => p ∣ n) ≤ K := by
  let G := F.filter fun p => p ∣ n
  have hd : ∏ p ∈ G, p ∣ n := Finset.prod_primes_dvd _
    (fun p hp => (hF p (mem_filter.mp hp).1).prime) fun p hp => (mem_filter.mp hp).2
  have he : (R+1)^G.card ≤ n := by
    calc
      _ = ∏ _p ∈ G, (R+1) := (prod_const _).symm
      _ ≤ ∏ p ∈ G, p := by
        refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
        intro p hp
        exact hR p (mem_filter.mp hp).1
      _ ≤ _ := Nat.le_of_dvd hn hd
  apply Nat.cast_le.mpr
  by_contra! hg
  exact h.not_ge ((Nat.pow_le_pow_right (by omega : 0 < R+1) hg.le).trans he)

def rough (m a L R p : ℕ) := (row a L p).filter fun n =>
  ∀ q : ℕ, q.Prime → ¬ q ∣ m → q ≤ R → ¬ q ∣ n

def thinRows (m K L R : ℕ) (Z : ℝ) := ∀ a p, extPrime m Z p → R < p →
    100 * (K:ℝ) * mass (rough m a L R p) ≤ cap m L/(p:ℝ)

lemma rough_blind {m a L R p D : ℕ} (hm : 1 < m) (hd : D ≤ R) :
    rough m a L R p ⊆ blind a L p 0 m D p 0 := by
  intro n hn
  obtain ⟨hn,he⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hn,?_⟩
  intro q hq hne h
  obtain ⟨hl,hu,hq⟩ := mem_window.mp hq
  have hqm : ¬q ∣ m := fun h => hl.not_ge (Nat.le_of_dvd (by omega) h)
  have hqpn := Nat.modEq_zero_iff_dvd.mp h
  by_cases hqp : q ∣ p
  · exact (he q hq hqm (hu.trans hd)) (hqp.trans (mem_row.mp hn).2)
  · exact (he q hq hqm (hu.trans hd)) ((hq.dvd_mul.mp hqpn).resolve_left hqp)

lemma thin_eventual {m K : ℕ} (hm : 1 < m) (hK : 0 < K) :
    ∃ D : ℕ, 10 ≤ D ∧ ∀ L R : ℕ, ∀ Z : ℝ, D ≤ R → (D:ℝ)*Z ≤ cap m L →
      thinRows m K L R Z := by
  have hm0 : 0 < m := by omega
  let δ : ℝ := 1/(200*K*m)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨R₀,C,_,hc⟩ := blind_fixed δ hδ m hm
  let D := 10 + R₀ + 200*K*C
  refine ⟨D,by unfold D; omega,?_⟩
  intro L R Z hr hz a p hp hpR
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.1.pos
  have hl := (mass_mono (rough_blind (a:=a) (L:=L) (p:=p) hm
     (show R₀ ≤ R by unfold D at hr; omega))).trans (hc a L p 0 p 0 hp.1.pos (dvd_refl _) hp.1)
  have hc' : 200 * (K:ℝ) * C ≤ cap m L / p := by
    rw [le_div_iff₀ hp0]
    apply le_trans _ hz
    have hd : 200 * (K:ℝ) * C ≤ D := by exact_mod_cast (show 200*K*C ≤ D by unfold D; omega)
    exact mul_le_mul hd hp.2.2 hp0.le (by positivity)
  have hrad : 0 < rad m := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd m) hm0
  have ha : 200 * (K:ℝ) * (δ*((L:ℝ)/p)) ≤ cap m L / p := by
    calc
      _ = (L:ℝ)/m/p := by unfold δ; field_simp
      _ ≤ _ := by
        unfold cap
        have : (rad m:ℝ) ≤ m := by exact_mod_cast rad_le hm
        gcongr
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) K)]

namespace Block
variable {m a b L R : ℕ} {Z : ℝ} {Y : Finset ℕ} {g : ℕ → Prop} (h : Block m a b L R Z Y g)
include h
lemma test_row {p : ℕ} (hp : p ∈ active m Z Y) :
    cap m L / p ≤ 2 * mass ((tests m b L Z Y g).filter fun n => p ∣ n) := by
  obtain ⟨he,y,hy,hpy⟩ := mem_active.mp hp
  have hc := act_coprime (Subset.refl (active m Z Y)) p hp
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast he.1.pos
  let v : ℕ := Nat.chineseRemainder hc 1 0
  let U := prog b L (rad m*p) v
  have hsub : U ⊆ ((tests m b L Z Y g).filter fun n => p ∣ n) ∪ reject b L p g := by
    intro n hn
    obtain ⟨hs,heq⟩ := mem_prog.mp hn
    obtain ⟨hm,hp'⟩ := (crt_iff hc).mp heq
    have hn' := Nat.modEq_zero_iff_dvd.mp hp'
    by_cases hg : g n
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hs,cop_rad h.hm
        (Nat.coprime_one_right _) hm,hg,y,hy,p,he,hn',hpy⟩,hn'⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_row.mpr ⟨hs,hn'⟩,hg⟩)
  have hhi := mass_sub hsub
  have hl : cap m L / p - 1 ≤ mass U := by
    simpa only [cap,div_div_eq_mul_div,Nat.cast_mul,div_div] using
      prog_lo b L v (Nat.mul_pos h.dr he.1.pos)
  have hwide : 10 ≤ cap m L / p :=
    (le_div_iff₀ hp0).mpr (by linarith [he.2.2,h.wide])
  have heq : cap m L/1000 * (1/(p:ℝ)) = (cap m L / p) / 1000 := by ring
  linarith only [hhi,hl,hwide,h.charge p he,heq]

lemma large_rows {K : ℕ} (hK : 0 < K) (ht : thinRows m K L R Z)
    (hb : ∀ n ∈ tests m b L Z Y g, 0 < n ∧ n < (R+1)^K)
    (hR : (R:ℝ) ≤ Z) :
    50 * mass (Y.filter fun n => ¬hit ((active m Z Y).filter (· ≤ R)) n) ≤
      mass (tests m b L Z Y g) := by
  let F := (active m Z Y).filter (R < ·)
  let G := (active m Z Y).filter (· ≤ R)
  let X := tests m b L Z Y g
  have hsum : mass (Y.filter fun n => ¬hit G n) ≤ ∑ p ∈ F, mass (rough m a L R p) := by
    refine mass_biUnion_le ?_
    intro n hn
    obtain ⟨hy,hn⟩ := mem_filter.mp hn
    obtain ⟨p,hp,hd⟩ := h.source n hy
    have ha : p ∈ active m Z Y := mem_active.mpr ⟨hp,n,hy,hd⟩
    have hl : R < p := lt_of_not_ge fun e => hn ⟨p,mem_filter.mpr ⟨ha,e⟩,hd⟩
    refine ⟨p,mem_filter.mpr ⟨ha,hl⟩,mem_filter.mpr ⟨mem_row.mpr ⟨h.inside hy,hd⟩,?_⟩⟩
    intro q hq hqm hu hdq
    have hz : (q:ℝ) ≤ Z := (Nat.cast_le.mpr hu).trans hR
    exact hn ⟨q,mem_filter.mpr ⟨mem_active.mpr ⟨⟨hq,hqm,hz⟩,n,hy,hdq⟩,hu⟩,hdq⟩
  have hrow : 100*(K:ℝ) * mass (Y.filter fun n => ¬hit G n) ≤
      2 * ∑ p ∈ F, mass (X.filter fun n => p ∣ n) := by
    refine (mul_le_mul_of_nonneg_left hsum (by positivity : (0:ℝ) ≤ 100*K)).trans ?_
    rw [mul_sum,mul_sum]
    refine sum_le_sum ?_
    intro p hp
    obtain ⟨ha,hp⟩ := mem_filter.mp hp
    exact (ht a p (mem_active.mp ha).1 hp).trans (h.test_row ha)
  have hmulti : ∑ p ∈ F, mass (X.filter fun n => p ∣ n) ≤ (K:ℝ)*mass X := by
    rw [incidence X F (fun p n => p ∣ n)]
    calc
      _ ≤ ∑ _n ∈ X, (K:ℝ) := by
        refine sum_le_sum fun n hn => ?_
        exact few_large (act_prime (filter_subset _ _)) (fun p hp => (mem_filter.mp hp).2)
          (hb n hn).1 (hb n hn).2
      _ = _ := by simp [mass,mul_comm]
  apply le_of_mul_le_mul_left _ (show 0 < (K:ℝ) by positivity)
  change _ * (50 * mass (Y.filter fun n => ¬hit G n)) ≤ _ * mass X
  linarith only [hrow,hmulti]

lemma comparison {K : ℕ} (hK : 0 < K) (ht : thinRows m K L R Z)
    (hb : ∀ n ∈ tests m b L Z Y g, 0 < n ∧ n < (R+1)^K)
    (hR : (R:ℝ) ≤ Z) :
    1.8 * mass Y ≤ mass (tests m b L Z Y g) := by
  let F := (active m Z Y).filter (· ≤ R)
  have h1 := h.small_rows (F:=F) (filter_subset _ _) (fun p hp => (mem_filter.mp hp).2)
  have h2 := h.large_rows hK ht hb hR
  have h3 := mass_filter_add Y (hit F)
  linarith only [h1,h2,h3,mass_nn (tests m b L Z Y g)]
end Block
end
end Rise

/-! ## 9. A slowly growing lower cutoff -/

namespace Rise
open Finset Filter
open scoped Classical
noncomputable section

def size (T : ℕ) := 16*T^2
def ell (T : ℕ) := Nat.log 2 T + 1
def W (T : ℕ) := ell T ^ 3
def S (T : ℕ) := W T ^ 4
def scale (T : ℕ) : ℝ := ((Nat.log 2 T : ℝ)+1)^2/(T:ℝ)^2

lemma size_cast (T : ℕ) : (size T:ℝ) = 16*(T:ℝ)^2 := by simp [size]
lemma ell_cast (T : ℕ) : (ell T:ℝ) = (Nat.log 2 T:ℝ) + 1 := by simp [ell]
lemma scale_eq (T : ℕ) : scale T = (ell T:ℝ)^2/(T:ℝ)^2 := by rw [ell_cast,scale]
lemma scale_nn (T : ℕ) : 0 ≤ scale T := by unfold scale; positivity
lemma ell_pos (T : ℕ) : 0 < ell T := Nat.succ_pos _
lemma W_pos (T : ℕ) : 0 < W T := pow_pos (ell_pos T) _
lemma S_pos (T : ℕ) : 0 < S T := pow_pos (W_pos T) _

lemma ell_tendsto : Tendsto ell atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop (2^n)] with T hT
  exact le_trans (Nat.le_log_of_pow_le (by decide : 1 < 2) hT) (Nat.le_succ _)

lemma ell_real : Tendsto (fun T => (ell T : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp ell_tendsto

lemma polylog (k : ℕ) : ∀ᶠ T : ℕ in atTop, ell T ^ k ≤ T := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ)<2)).comp ell_tendsto
  filter_upwards [eventually_gt_atTop 0, h.eventually_lt_const
      (show (0:ℝ)<1/2 by norm_num)] with T ht he
  change (ell T:ℝ)^k/2^ell T < 1/2 at he
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)] at he
  have hi : ell T^k * 2 < 1 * 2^ell T := by exact_mod_cast he
  rw [ell,pow_succ 2,one_mul] at hi
  exact (Nat.lt_of_mul_lt_mul_right hi).le.trans (Nat.pow_log_le_self 2 ht.ne')

lemma lower_S : ∀ᶠ T : ℕ in atTop, 2 ≤ S T := by
  filter_upwards [ell_tendsto.eventually (eventually_ge_atTop 2)] with T h
  exact (h.trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)).trans
    (Nat.le_self_pow (by decide : 4 ≠ 0) _)

lemma pow_S (d : ℕ) : ∀ᶠ T : ℕ in atTop, S T ^ d ≤ T := by
  simpa only [S,W,← pow_mul] using polylog (3*4*d)

def order (k : ℕ) := 2*(k+64)+1
def overlap (k : ℕ) := 2*order k+4

lemma order_pos (k : ℕ) : 0 < order k := by unfold order; omega
lemma overlap_pos (k : ℕ) : 0 < overlap k := by unfold overlap; omega

lemma root_bound {k R T : ℕ} (h : T < (R+1)^order k) (hr : 2 ≤ R) :
    size T < (R+1)^overlap k := by
  have h0 : 16 ≤ (R+1)^4 :=
    le_trans (by decide : 16 ≤ 2^4) (Nat.pow_le_pow_left (by omega) _)
  calc
    _ < 16*((R+1)^order k)^2 := Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left h (by decide)) (by decide)
    _ ≤ (R+1)^4 * ((R+1)^order k)^2 := Nat.mul_le_mul_right _ h0
    _ = _ := by rw [←pow_mul,←pow_add,overlap]; congr 1; omega

lemma root_small {k R T n : ℕ} {c : ℝ} (hc : 0 < c) (hr : 2 ≤ R)
    (hd : 10000 ≤ c * (R:ℝ)) (ht : R^order k ≤ T) (hn : n ≤ k+64) :
    10000*((R:ℝ)+1)^n ≤ c*T := by
  have he : R*(R+1)^n ≤ T := by
    calc
      _ ≤ R*(R^2)^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)
      _ = R^(2*n+1) := by rw [← pow_mul, pow_succ,mul_comm]
      _ ≤ R^order k := Nat.pow_le_pow_right (by omega) (by unfold order; omega)
      _ ≤ T := ht
  calc
    _ ≤ c * R * ((R:ℝ)+1)^n := mul_le_mul_of_nonneg_right hd (by positivity)
    _ = c * ((R:ℝ)*((R:ℝ)+1)^n) := mul_assoc _ _ _
    _ ≤ c*T := mul_le_mul_of_nonneg_left (by exact_mod_cast he) hc.le

structure Thresholds (T k H D R : ℕ) (c : ℝ) : Prop where
  above : D ≤ R
  medium : S T ≤ R
  many : (H:ℝ) ≤ weight (window (S T) R)
  bound : (R:ℝ) ≤ c*T
  count : 10000*((R:ℝ)+1)^61 ≤ c*T
  loss : 10000*((R:ℝ)+1)^(k+1) ≤ c*T
  high : size T < (R+1)^overlap k

lemma thresholds (k H D : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ T : ℕ in atTop, ∃ R, Thresholds T k H D R c := by
  obtain ⟨d,hd,hwt⟩ := many_primes (2*H)
  obtain ⟨V,hV⟩ := exists_nat_gt (10000/c)
  let B := 2+D+V
  have he := (order_pos k).ne'
  filter_upwards [eventually_ge_atTop (B^order k),lower_S,pow_S (d*order k)] with T hT hs hpow
  let R := Nat.nthRoot (order k) T
  have hr : R^order k ≤ T := Nat.pow_nthRoot_le_iff.mpr (Or.inl he)
  have hu : T < (R+1)^order k := Nat.lt_pow_nthRoot_add_one he T
  have hb : B ≤ R := by
    by_contra! h
    exact hu.not_ge ((Nat.pow_le_pow_left h _).trans hT)
  rw [pow_mul] at hpow
  have hl : S T ^ d ≤ R := by
    by_contra! h
    exact hu.not_ge ((Nat.pow_le_pow_left h _).trans hpow)
  have hsr : S T ≤ R := (Nat.le_self_pow hd.ne' _).trans hl
  have h2 : 2 ≤ R := hs.trans hsr
  have hd' : 10000 ≤ c * (R:ℝ) := by
    rw [mul_comm,← div_le_iff₀ hc]
    exact hV.le.trans (Nat.cast_le.mpr (by unfold B at hb; omega))
  have hsm := fun {n : ℕ} => root_small (n:=n) hc h2 hd' hr
  refine ⟨R,by unfold B at hb; omega,hsr,?_,?_,hsm (by omega),hsm (by omega),root_bound hu h2⟩
  · have hm := hwt (S T) hs
    push_cast at hm
    apply le_trans _ (weight_mono (F:=window (S T) (S T^d)) (G:=window (S T) R) ?_)
    · linarith
    · intro p hp
      obtain ⟨a,b,e⟩ := mem_window.mp hp
      exact mem_window.mpr ⟨a,b.trans hl,e⟩
  · have h := hsm (n:=1) (by omega)
    rw [pow_one] at h
    linarith [Nat.cast_nonneg (α:=ℝ) R]
end
end Rise

/-! ## 10. An extra prime factor at small cost -/

namespace Rise
open Finset Filter
open scoped Classical
noncomputable section

def Medium (T : ℕ) (Z : ℝ) (n : ℕ) :=
  ∃ p : ℕ, p.Prime ∧ S T < p ∧ (p:ℝ) ≤ Z ∧ p ∣ n
def keep (T : ℕ) (Z : ℝ) (bad : ℕ → Prop) (n : ℕ) := Medium T Z n ∧ ¬ bad n
def affordable (m L : ℕ) (Z : ℝ) (bad : ℕ → Prop) :=
  ∀ b p : ℕ, extPrime m Z p →
    mass ((row b L p).filter bad) ≤ cap m L / 2000 * (1/(p:ℝ))

lemma lost_blind {T R b L p : ℕ} {Z : ℝ} (hp : p.Prime) (hr : (R:ℝ) ≤ Z) :
    reject b L p (Medium T Z) ⊆ blind b L p 0 (S T) R p 0 := by
  intro n hn
  obtain ⟨hs,hno⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hs,?_⟩
  intro q hq he h
  obtain ⟨hl,hu,hq⟩ := mem_window.mp hq
  have hnd := hq.coprime_iff_not_dvd.mp ((Nat.coprime_primes hq hp).mpr he)
  exact hno ⟨q,hq,hl,(Nat.cast_le.mpr hu).trans hr,
    (hq.dvd_mul.mp (Nat.modEq_zero_iff_dvd.mp h)).resolve_left hnd⟩

def testCost (m : ℕ) : ℝ := 1/(10000*m)
def budget (m H k : ℕ) := ∀ a L d v S R r j : ℕ, 0 < d → d ∣ r → r.Prime →
      (H:ℝ) ≤ weight (window S R) →
      mass (blind a L d v S R r j) ≤ testCost m*((L:ℝ)/d) + ((R:ℝ)+1)^k

lemma testCost_bound {m : ℕ} (hm : 1 < m) (p L : ℕ) :
    testCost m * ((L:ℝ)/p) ≤ cap m L / 10000 * (1/(p:ℝ)) := by
  have hr : 0 < rad m := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd m) (by omega)
  have hle : (rad m:ℝ) ≤ m := by exact_mod_cast rad_le hm
  calc
    _ = (L:ℝ)/m/10000 * (1/(p:ℝ)) := by unfold testCost; ring
    _ ≤ _ := by unfold cap; gcongr

lemma guard_cost {m T L R H k b p D : ℕ} {c Z : ℝ} {bad : ℕ → Prop}
    (hm : 1 < m) (hb : budget m H k) (h : Thresholds T k H D R c)
    (hc : c*T ≤ cap m L) (hz : c*T ≤ Z) (he : affordable m L Z bad)
    (hp : extPrime m Z p) :
    mass (reject b L p (keep T Z bad)) ≤ cap m L/1000 * (1/(p:ℝ)) := by
  have hpf : 0 < (p:ℝ) := by exact_mod_cast hp.1.pos
  have hr := h.bound.trans hz
  have hsub : reject b L p (keep T Z bad) ⊆
      reject b L p (Medium T Z) ∪ (row b L p).filter bad := by
    intro n hn
    obtain ⟨hs,hn⟩ := mem_filter.mp hn
    by_cases hbad : bad n
    · exact mem_union_right _ (mem_filter.mpr ⟨hs,hbad⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hs,fun ha => hn ⟨ha,hbad⟩⟩)
  have hmed : mass (reject b L p (Medium T Z)) ≤ cap m L / 2000 * (1/(p:ℝ)) := by
    by_cases hpr : p ≤ R
    · have hu := (mass_mono (lost_blind (b:=b) (L:=L) (T:=T) hp.1 hr)).trans
        (hb b L p 0 (S T) R p 0 hp.1.pos (dvd_refl _) hp.1 h.many)
      have ht : ((R:ℝ)+1)^k ≤ cap m L / 10000 * (1/(p:ℝ)) := by
        rw [← div_eq_mul_one_div,le_div_iff₀ hpf,le_div_iff₀ (by norm_num : (0:ℝ)<10000)]
        have hpr' : (p:ℝ) ≤ (R:ℝ)+1 := (Nat.cast_le.mpr hpr).trans (by simp)
        calc
          _ ≤ ((R:ℝ)+1)^k * ((R:ℝ)+1) * 10000 := by gcongr
          _ = 10000 * ((R:ℝ)+1)^(k+1) := by rw [pow_succ,mul_comm]
          _ ≤ _ := h.loss.trans hc
      linarith only [hu,ht,testCost_bound hm p L,show 0 ≤ ((R:ℝ)+1)^k by positivity]
    · have e : reject b L p (Medium T Z) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro n hn
        obtain ⟨hs,hn⟩ := mem_filter.mp hn
        exact hn ⟨p,hp.1,lt_of_le_of_lt h.medium (lt_of_not_ge hpr),hp.2.2,(mem_row.mp hs).2⟩
      rw [e,mass_empty]
      have := cap_nn m L
      positivity
  linarith only [mass_sub hsub,hmed,he b p hp]

lemma all_blocks (m : ℕ) (hm : 1 < m) (ho : m.Coprime 2) :
    ∃ D : ℕ, 10 ≤ D ∧ ∀ c : ℝ, 0 < c → ∀ᶠ T : ℕ in atTop,
    ∀ a b L : ℕ, ∀ Z : ℝ, ∀ Y : Finset ℕ, ∀ bad : ℕ → Prop,
    c*T ≤ cap m L → c*T ≤ Z → (D:ℝ)*Z ≤ cap m L →
    affordable m L Z bad → Y ⊆ seg a L → (∀ y ∈ Y, Full m y) →
    (∀ y ∈ Y, small m Z y) →
    (∀ n ∈ tests m b L Z Y (keep T Z bad), 0 < n ∧ n ≤ size T) →
    1.8 * mass Y ≤ mass (tests m b L Z Y (keep T Z bad)) := by
  obtain ⟨H,k,_,hb⟩ := blind_bound (testCost m) (by unfold testCost; positivity)
  obtain ⟨D,hD,hd⟩ := thin_eventual hm (overlap_pos k)
  refine ⟨D,hD,?_⟩
  intro c hc
  filter_upwards [thresholds k H D hc] with T ht
  obtain ⟨R,h⟩ := ht
  intro a b L Z Y bad hcap hz hdz ha hseg hf he hp
  have hz0 : 0 ≤ Z := le_trans (by positivity) hz
  have hwide : 10 * Z ≤ cap m L := by
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hD : (10:ℝ) ≤ D) hz0).trans hdz
  have bl : Block m a b L R Z Y (keep T Z bad) :=
    ⟨hm,ho,hseg,hf,he,h.count.trans hcap,hwide,fun _ hr => guard_cost hm hb h hcap hz ha hr⟩
  apply bl.comparison (overlap_pos k) (hd L R Z h.above hdz) _ (h.bound.trans hz)
  exact fun n hn => ⟨(hp n hn).1,lt_of_le_of_lt (hp n hn).2 h.high⟩
end
end Rise

/-! ## 11. Bounds on pairs and shifted pairs -/

namespace Rise
open Finset Filter
open scoped Classical
noncomputable section

def Pairs (A T : ℕ) (E : Finset ℕ) : Prop :=
  ∀ r p q k u v j : ℕ, r.Prime → p.Prime → q.Prime → r ≤ A*T → p ≤ A*T →
    0<k → k≤A → 0<u → u≤A → 0<v → v≤A → 0<j → j≤A →
    (u*p+j=v*q ∨ v*q+j=u*p) → k*r*p ∈ E

lemma Pairs.shrink {A B T : ℕ} {E : Finset ℕ} (h : Pairs B T E) (hAB : A ≤ B) :
    Pairs A T E := by
  intro r p q k u v j hr hp hq hrT hpT hk hkA hu huA hv hvA hj hjA he
  exact h r p q k u v j hr hp hq (hrT.trans (Nat.mul_le_mul_right T hAB))
    (hpT.trans (Nat.mul_le_mul_right T hAB)) hk (hkA.trans hAB)
    hu (huA.trans hAB) hv (hvA.trans hAB) hj (hjA.trans hAB) he

lemma obtain_pairs (A : ℕ) {ε : ℝ} (he : 0 < ε) : ∀ᶠ T : ℕ in atTop,
    ∃ E : Finset ℕ, scale T * mass E ≤ ε ∧ Pairs A T E := by
  obtain ⟨C,hC⟩ := exists_nat_gt (1/ε)
  have hC0 : 0 < (C:ℝ) := lt_trans (by positivity : (0:ℝ)<1/ε) hC
  obtain ⟨B,h⟩ := OMA.P_oeis_a387231_c2_R3_H3.main_proof A C
  filter_upwards [eventually_gt_atTop B] with T hT
  obtain ⟨E,hE,hp⟩ := h T hT
  refine ⟨E,?_,hp⟩
  have h0 : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hs : (C:ℝ)*(ell T:ℝ)^2*mass E ≤ (T:ℝ)^2 := by unfold ell mass; exact_mod_cast hE
  rw [scale_eq,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hC0
  have hh : 1 < (C:ℝ)*ε := (div_lt_iff₀ he).mp hC
  linarith [mul_le_mul_of_nonneg_right hh.le (sq_nonneg (T:ℝ))]

def primes (T A : ℕ) := (Icc 1 (A*T)).filter Nat.Prime
def pool (T A : ℕ) : Finset ℕ := ((Icc 1 A) ×ˢ (primes T A ×ˢ primes T A)).image
    fun e => e.1 * e.2.1 * e.2.2
def poolBound (A : ℕ) : ℝ := A * (20*(A:ℝ))^2

lemma in_pool {T A k p q : ℕ} (hk : 0 < k) (hk' : k ≤ A) (hp : p.Prime) (hq : q.Prime)
    (hp' : p ≤ A*T) (hq' : q ≤ A*T) : k*p*q ∈ pool T A := by
  have h1 : p ∈ primes T A := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,hp'⟩,hp⟩
  have h2 : q ∈ primes T A := mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.pos,hq'⟩,hq⟩
  exact mem_image.mpr ⟨(k,p,q),mem_product.mpr ⟨mem_Icc.mpr ⟨hk,hk'⟩,
    mem_product.mpr ⟨h1,h2⟩⟩,rfl⟩

lemma mass_pool {T A : ℕ} (hT : 0 < T) (hA : 0 < A) :
    scale T * mass (pool T A) ≤ poolBound A := by
  have h1 : ell T * (primes T A).card ≤ 20*(A*T) := by
    have ht := Nat.log_mono_right (Nat.le_mul_of_pos_left T hA) (b:=2)
    exact (Nat.mul_le_mul_right _ (Nat.succ_le_succ ht)).trans
      (OMA.P_oeis_a387231_c2_R3_H3.chebyshev_upper _)
  have h2 : (ell T:ℝ)*mass (primes T A) ≤ 20*((A:ℝ)*T) := by unfold mass; exact_mod_cast h1
  have hp : mass (pool T A) ≤ (A:ℝ) * (mass (primes T A) * mass (primes T A)) := by
    unfold pool
    apply (mass_image_le _ _).trans
    rw [mass_prod,mass_prod,mass_Icc_one]
  apply (mul_le_mul_of_nonneg_left hp (scale_nn T)).trans
  rw [scale_eq,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ = (A:ℝ)*((ell T:ℝ)*mass (primes T A))^2 := by ring
    _ ≤ (A:ℝ)*(20*((A:ℝ)*T))^2 := by have := mass_nn (primes T A); gcongr
    _ = _ := by unfold poolBound; ring
end
end Rise

/-! ## 12. Excluding small shifts -/

namespace Rise
open Finset Filter
open scoped Classical
noncomputable section

def Shift (T A : ℕ) (Z : ℝ) (n : ℕ) := ∃ u v k j : ℕ,
  u.Prime ∧ v.Prime ∧ Z < u ∧ Z < v ∧ u ≤ A*T ∧ v ≤ A*T ∧
  0 < k ∧ k ≤ A ∧ 0 < j ∧ j ≤ A ∧ n = u*(k*v+j)

def room (A : ℕ) := A*A+A
def rate (A : ℕ) : ℝ := 1/(4000*(A:ℝ)*(A+1)*room A*A)

structure ShiftSetup (A D G : ℕ) : Prop where
  hA : 2 ≤ A
  lo : A ≤ G
  sieve : ∀ p j N : ℕ, p.Prime → G < N →
    mass (blind 1 N 1 0 A D p j) ≤ 2 * rate A * N

lemma setup_shift (A : ℕ) (hA : 2 ≤ A) :
    ∃ D G, ShiftSetup A D G := by
  have hp : 0 < rate A := by unfold rate room; positivity
  obtain ⟨D,C,_,h⟩ := blind_fixed (rate A) hp A hA
  obtain ⟨G,hG⟩ := exists_nat_gt ((C:ℝ)/rate A)
  refine ⟨D,A+G,hA,by omega,?_⟩
  intro p j N hpr hN
  have hC : (C:ℝ) ≤ rate A * N := by
    rw [mul_comm,← div_le_iff₀ hp]
    exact hG.le.trans (Nat.cast_le.mpr (by omega))
  have he := h 1 N 1 0 p j (by decide) (one_dvd _) hpr
  rw [Nat.cast_one,div_one] at he
  linarith

def offsets (T A D G p j : ℕ) (Z : ℝ) :=
  (blind 1 (room A*T/p) 1 0 A D p j).filter fun h => G < h ∧ Z < (p:ℝ)*h

lemma offset_bound {T A D G p j : ℕ} {Z : ℝ} (h : ShiftSetup A D G) (hp : p.Prime) :
    mass (offsets T A D G p j Z) ≤ 2 * rate A * (room A * (T:ℝ) / p) := by
  have hA := h.hA
  have hr : 0 < rate A := by unfold rate room; positivity
  by_cases hN : G < room A*T/p
  · apply (mass_mono (filter_subset _ _)).trans
    refine (h.sieve p j _ hp hN).trans ?_
    have hd : ((room A*T/p:ℕ):ℝ) ≤ (room A:ℝ)*T/p := by
      rw [le_div_iff₀ (show (0:ℝ)<p by exact_mod_cast hp.pos)]
      exact_mod_cast Nat.div_mul_le_self (room A*T) p
    gcongr
  · have e : offsets T A D G p j Z = ∅ := by
      apply eq_empty_of_forall_notMem
      intro n hn
      obtain ⟨hn,hn',_⟩ := mem_filter.mp hn
      have hl := (mem_seg.mp (mem_prog.mp (mem_filter.mp hn).1).1).2
      omega
    rw [e,mass_empty]
    positivity

lemma offset_mem {T A D G p j h k v : ℕ} {Z : ℝ} (_hA : 2 ≤ A) (hT : 0 < T) (hD : (D:ℝ) ≤ Z)
    (hv : v.Prime) (hvZ : Z < v) (hvT : v ≤ A*T) (hk : 0 < k) (hkA : k ≤ A)
    (hj : j ≤ A) (hp : p.Prime) (hG : G < h) (he : k*v+j = p*h) :
    h ∈ offsets T A D G p j Z := by
  have hvh : v ≤ p*h := by rw [← he]; exact (Nat.le_mul_of_pos_left v hk).trans (Nat.le_add_right _ _)
  have hph : p*h ≤ room A*T := by
    rw [← he,room]
    calc
      _ ≤ A*(A*T) + A*T := Nat.add_le_add (Nat.mul_le_mul hkA hvT) (hj.trans (Nat.le_mul_of_pos_right _ hT))
      _ = _ := by ring
  have hh := (Nat.le_div_iff_mul_le hp.pos).mpr ((Nat.mul_comm h p).le.trans hph)
  have hz : Z < (p:ℝ)*h := hvZ.trans_le (by exact_mod_cast hvh)
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,?_⟩,hG,hz⟩
  · rw [prog_one,mem_seg]
    omega
  · intro q hq _ heq
    obtain ⟨hl,hu,hq⟩ := mem_window.mp hq
    have he' : k*v + j ≡ 0+j [MOD q] := by rw [zero_add,he]; exact heq
    have hd := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' j he')
    rcases hq.dvd_mul.mp hd with hqk|hqv
    · exact hl.not_ge ((Nat.le_of_dvd hk hqk).trans hkA)
    · have hvq : q < v := Nat.cast_lt.mp ((Nat.cast_le.mpr hu).trans_lt (hD.trans_lt hvZ))
      exact (hq.coprime_iff_not_dvd.mp ((Nat.coprime_primes hq hv).mpr hvq.ne)) hqv

lemma shift_hit {m T A D G n p : ℕ} {Z : ℝ} {E : Finset ℕ}
    (hS : ShiftSetup A D G) (hT : 0 < T) (hD : (D:ℝ) ≤ Z) (hA : Z ≤ (A:ℝ)*T)
    (hp : extPrime m Z p) (hd : p ∣ n) (hE : Pairs G T E)
    (hn : Shift T A Z n) (hne : n ∉ E) :
    ∃ j ∈ Icc 1 A, ∃ h ∈ offsets T A D G p j Z, p*h ∣ n := by
  obtain ⟨u,v,k,j,hu,hv,huz,hvz,hut,hvt,hk,hkA,hj,hjA,rfl⟩ := hn
  have hpU : p < u := Nat.cast_lt.mp (hp.2.2.trans_lt huz)
  have hnp := hp.1.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp.1 hu).mpr hpU.ne)
  obtain ⟨s,he⟩ := (hp.1.dvd_mul.mp hd).resolve_left hnp
  have hs : G < s := by
    by_contra! hs
    have hs0 : 0 < s := Nat.pos_of_mul_pos_left (show 0 < p*s by rw [← he]; omega)
    have hpT : p ≤ A*T := by exact_mod_cast hp.2.2.trans hA
    have hg := hS.lo
    have ha := hE u p v s s k j hu hp.1 hv
      (hut.trans (Nat.mul_le_mul_right _ hg)) (hpT.trans (Nat.mul_le_mul_right _ hg))
      hs0 hs hs0 hs hk (hkA.trans hg) hj (hjA.trans hg) (Or.inr (he.trans (Nat.mul_comm _ _)))
    apply hne
    rw [he,show u*(p*s)=s*u*p by ring]
    exact ha
  exact ⟨j,mem_Icc.mpr ⟨hj,hjA⟩,s,
    offset_mem hS.hA hT hD hv hvz hvt hk hkA hjA hp.1 hs he,
    by rw [he]; exact dvd_mul_left _ _⟩

lemma shifted_local {m T A D G L : ℕ} {Z : ℝ} {E : Finset ℕ}
    (hS : ShiftSetup A D G) (hT : 0 < T) (hD : (D:ℝ) ≤ Z) (hA : Z ≤ (A:ℝ)*T)
    (hL : (L:ℝ) ≤ A*Z) (hc : (T:ℝ) ≤ A*cap m L) (hE : Pairs G T E) :
    affordable m L Z (fun n => Shift T A Z n ∧ n ∉ E) := by
  intro b p hp
  have h0 := hS.hA
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.1.pos
  let X := fun j => (offsets T A D G p j Z).biUnion fun h => row b L (p*h)
  have hX : ∀ j, mass (X j) ≤ 2*rate A * (room A * (T:ℝ)/p) * (A+1) := by
    intro j
    apply le_trans _ (mul_le_mul_of_nonneg_right (offset_bound (j:=j) (T:=T) (Z:=Z) hS hp.1)
      (by positivity : (0:ℝ) ≤ A+1))
    refine mass_cover_const (f:=fun h => row b L (p*h)) (fun _ hn => mem_biUnion.mp hn) ?_
    intro h hh
    obtain ⟨_,hG,hz⟩ := mem_filter.mp hh
    have hh0 : 0 < h := by omega
    have ht : (L:ℝ) / ((p*h:ℕ):ℝ) ≤ A := by
      rw [Nat.cast_mul,div_le_iff₀ (by positivity)]
      exact hL.trans (mul_le_mul_of_nonneg_left hz.le (by positivity))
    exact (prog_hi b L 0 (Nat.mul_pos hp.1.pos hh0)).trans (add_le_add_left ht 1)
  apply le_trans (b:=mass (Icc 1 A) * (2*rate A * (room A * (T:ℝ)/p) * (A+1)))
  · refine mass_cover_const (f:=X) ?_ (fun j _ => hX j)
    intro n hn
    obtain ⟨hn,hs,he⟩ := (@mem_filter ℕ _ (fun _ => Classical.propDecidable _) _ _).mp hn
    obtain ⟨ht,hd⟩ := mem_row.mp hn
    obtain ⟨j,hj,s,hs',hdiv⟩ := shift_hit hS hT hD hA hp hd hE hs he
    exact ⟨j,hj,mem_biUnion.mpr ⟨s,hs',mem_row.mpr ⟨ht,hdiv⟩⟩⟩
  · rw [mass_Icc_one]
    have hroom : 0 < (room A:ℝ) := by unfold room; positivity
    calc
      _ = ((T:ℝ)/A)/2000 * (1/(p:ℝ)) := by unfold rate; field_simp; ring
      _ ≤ _ := by
        have hlt : (T:ℝ)/A ≤ cap m L :=
          (div_le_iff₀ (by positivity : (0:ℝ)<A)).mpr (by rwa [mul_comm])
        gcongr
end
end Rise

/-! ## 13. Disjoint pairs of intervals -/

namespace Rise
open Finset Filter
open scoped Classical
noncomputable section

def gap (X : ℝ) (y n : ℕ) :=
   (y:ℝ) + 0.9996*X ≤ n ∧ (n:ℝ) ≤ y + 0.9998*X
def length (X : ℝ) := ⌊X/100000⌋₊
def origin (i L : ℕ) := (i+99970)*L
def part (Y : Finset ℕ) (i L : ℕ) := Y.filter fun y => y ∈ seg (i*L) L

lemma seg_iff {L i y : ℕ} (h : 0 < L) : y ∈ seg (i*L) L ↔ y/L = i := by
  rw [mem_seg,← Nat.succ_mul]
  refine ⟨fun a => Nat.div_eq_of_lt_le a.1 a.2,fun a => ?_⟩
  exact ⟨(Nat.le_div_iff_mul_le h).mp a.ge,(Nat.div_lt_iff_lt_mul h).mp (by omega)⟩

lemma between {X : ℝ} {i y t : ℕ} (hX : 10^10 ≤ X)
    (hy : y ∈ seg (i*length X) (length X))
    (ht : t ∈ seg (origin i (length X)) (length X)) : gap X y t := by
  obtain ⟨hl,hu⟩ := mem_seg.mp hy
  obtain ⟨htl,htu⟩ := mem_seg.mp ht
  unfold origin at htl htu
  rw [Nat.add_mul] at htl htu
  have hh : y+99969*length X ≤ t := by omega
  have hd : t ≤ y+99971*length X := by omega
  have h1 : (y:ℝ)+99969*length X ≤ t := by exact_mod_cast hh
  have h2 : (t:ℝ) ≤ y+99971*length X := by exact_mod_cast hd
  have h3 : (length X:ℝ) ≤ X/100000 := Nat.floor_le (by linarith)
  have h4 : X/100000 < (length X:ℝ)+1 := Nat.lt_floor_add_one _
  constructor <;> linarith

def candidates (m T A : ℕ) (X Z : ℝ) (Y : Finset ℕ) :=
   (Icc 1 (size T)).filter fun t => m.Coprime t ∧ Medium T Z t ∧ ¬ Shift T A Z t ∧
       ∃ y ∈ Y, shared m Z t y ∧ gap X y t

def prepared (m T : ℕ) (X Z : ℝ) (Y : Finset ℕ) :=
    ∀ y ∈ Y, 0 < y ∧ (y:ℝ)+X ≤ size T ∧ Full m y ∧ small m Z y

def windowTests (m T A i : ℕ) (X Z : ℝ) (Y E : Finset ℕ) :=
   tests m (origin i (length X)) (length X) Z (part Y i (length X))
     (keep T Z fun n => Shift T A Z n ∧ n ∉ E)

lemma test_window {m T A i t : ℕ} {X Z : ℝ} {Y E : Finset ℕ} (hx : 10^10 ≤ X)
    (hy : prepared m T X Z Y) (ht : t ∈ windowTests m T A i X Z Y E) :
    (0 < t ∧ t ≤ size T) ∧ t ∈ candidates m T A X Z Y ∪ E := by
  obtain ⟨htb,hc,⟨hm,hk⟩,y,hyp,hsh⟩ := mem_filter.mp ht
  obtain ⟨hyY,hys⟩ := mem_filter.mp hyp
  have hg := between hx hys htb
  obtain ⟨hy0,hy1,_⟩ := hy y hyY
  have h1 : 0 < t := Nat.cast_pos.mp (show (0:ℝ)<t by linarith [hg.1,Nat.cast_nonneg (α:=ℝ) y])
  have h2 : t ≤ size T := Nat.cast_le.mp (show (t:ℝ) ≤ size T by linarith [hg.2])
  refine ⟨⟨h1,h2⟩,?_⟩
  by_cases hE : t ∈ E
  · exact mem_union_right _ hE
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,h2⟩,hc,hm,
      fun hs => hk ⟨hs,hE⟩,y,hyY,hsh,hg⟩)

lemma mass_recombine {s : Finset ℕ} {X : Finset ℕ} {f : ℕ → Finset ℕ}
    (h : ∀ i ∈ s, f i ⊆ X) (hd : (↑s : Set ℕ).PairwiseDisjoint f) :
    ∑ i ∈ s, mass (f i) ≤ mass X := by
  have he := mass_mono (biUnion_subset.mpr h)
  simpa only [mass,card_biUnion hd,Nat.cast_sum] using he

lemma block_sum {m T A : ℕ} {X Z : ℝ} {Y E : Finset ℕ} (hx : 10^10 ≤ X)
    (hy : prepared m T X Z Y)
    (h : ∀ i, 1.8 * mass (part Y i (length X)) ≤ mass (windowTests m T A i X Z Y E)) :
    1.8 * mass Y ≤ mass (candidates m T A X Z Y) + mass E := by
  have hL : 0 < length X := Nat.floor_pos.mpr (by linarith)
  let I := Y.image fun y => y/length X
  let U := fun i => windowTests m T A i X Z Y E
  have hd : (↑I : Set ℕ).PairwiseDisjoint U := by
    intro i _ j _ hij
    rw [Function.onFun,disjoint_left]
    intro t hi hj
    have hi' : t/length X = i+99970 := (seg_iff hL).mp (mem_filter.mp hi).1
    have hj' : t/length X = j+99970 := (seg_iff hL).mp (mem_filter.mp hj).1
    omega
  have hc : mass Y ≤ ∑ i ∈ I, mass (part Y i (length X)) := by
    apply mass_biUnion_le
    intro y hy
    exact ⟨_,mem_image_of_mem (fun y => y/length X) hy,mem_filter.mpr ⟨hy,(seg_iff hL).mpr rfl⟩⟩
  apply (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 1.8)).trans
  rw [mul_sum]
  exact (sum_le_sum (fun i _ => h i)).trans
    ((mass_recombine (f:=U) (fun _ _ _ ht => (test_window hx hy ht).2) hd).trans
      (mass_union_le _ _))

def comparisonAt (m T L : ℕ) (Z : ℝ) :=
    ∀ a b : ℕ, ∀ Y : Finset ℕ, ∀ bad : ℕ → Prop,
    affordable m L Z bad → Y ⊆ seg a L → (∀ y ∈ Y, Full m y) →
    (∀ y ∈ Y, small m Z y) →
    (∀ n ∈ tests m b L Z Y (keep T Z bad), 0 < n ∧ n ≤ size T) →
    1.8 * mass Y ≤ mass (tests m b L Z Y (keep T Z bad))

lemma candidate_count {m T A D G : ℕ} {X Z : ℝ} {Y E : Finset ℕ}
    (h : comparisonAt m T (length X) Z)
    (hS : ShiftSetup A D G) (hT : 0 < T) (hD : (D:ℝ) ≤ Z) (hA : Z ≤ (A:ℝ)*T)
    (hL : (length X:ℝ) ≤ A*Z) (hc : (T:ℝ) ≤ A*cap m (length X)) (hE : Pairs G T E)
    (hx : 10^10 ≤ X) (hy : prepared m T X Z Y) :
    1.8 * mass Y ≤ mass (candidates m T A X Z Y) + mass E := by
  refine block_sum hx hy ?_
  intro i
  apply h (i*length X) _ _ _ (shifted_local hS hT hD hA hL hc hE)
  · exact fun _ hy => (mem_filter.mp hy).2
  · exact fun y h => (hy y (mem_filter.mp h).1).2.2.1
  · exact fun y h => (hy y (mem_filter.mp h).1).2.2.2
  · exact fun t ht => (test_window (i:=i) hx hy ht).1

end
end Rise

/-! ## 14. Lower bound for the number of candidates -/

namespace Rise
open Finset Filter
open scoped Classical
noncomputable section

lemma tend_mul {x : ℝ} (hx : 0 < x) :
    Tendsto (fun T : ℕ => x*T) atTop atTop :=
  tendsto_natCast_atTop_atTop.const_mul_atTop hx

lemma large_mul {x : ℝ} (hx : 0 < x) (B : ℝ) :
    ∀ᶠ T : ℕ in atTop, B ≤ x * T := (tend_mul hx).eventually (eventually_ge_atTop B)

lemma cap_lower {m T : ℕ} {x : ℝ} (hm : 1 < m) (hx : 10^10 ≤ x*T) :
    x/(200000*m)*T ≤ cap m (length (x*T)) := by
  have hm0 : 0 < m := by omega
  have hr : 0 < rad m := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd m) hm0
  have hrad : (rad m:ℝ) ≤ m := by exact_mod_cast rad_le hm
  have hl : x*T/100000 < (length (x*T):ℝ)+1 := Nat.lt_floor_add_one _
  calc
    _ = (x*T/200000)/(m:ℝ) := by ring
    _ ≤ (length (x*T):ℝ)/m := div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := by unfold cap; gcongr

lemma eventual_compare (m : ℕ) (hm : 1 < m) (ho : m.Coprime 2) :
    ∃ D : ℕ, 10 ≤ D ∧ ∀ x z : ℝ, 0 < x → 0 < z → 200000*(m:ℝ)*D*z ≤ x →
    ∀ᶠ T : ℕ in atTop, comparisonAt m T (length (x*T)) (z*T) := by
  obtain ⟨D,hD,h⟩ := all_blocks m hm ho
  refine ⟨D,hD,?_⟩
  intro x z hx hz hxz
  have hh : (D:ℝ)*z ≤ x/(200000*m) :=
    (le_div_iff₀ (by positivity : (0:ℝ)<200000*m)).mpr (by linarith)
  filter_upwards [large_mul hx (10^10),h z hz] with T hT ht
  have hc : (D:ℝ)*(z*T) ≤ cap m (length (x*T)) := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans (cap_lower hm hT)
  have hc' : z*T ≤ cap m (length (x*T)) :=
    (le_mul_of_one_le_left (by positivity) (show (1:ℝ) ≤ D by exact_mod_cast
      (show 1 ≤ D by omega))).trans hc
  exact fun a b Y bad => ht a b _ _ Y bad hc' le_rfl hc

def lower (m A : ℕ) (x z : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop, ∀ Y : Finset ℕ, prepared m T (x*T) (z*T) Y →
    1.8 * (scale T * mass Y) ≤ scale T * mass (candidates m T A (x*T) (z*T) Y) + ε

lemma count_lower (m : ℕ) (hm : 1 < m) (ho : m.Coprime 2) :
    ∃ D : ℕ, 10 ≤ D ∧ ∀ x z : ℝ, 0 < x → 0 < z → 200000*(m:ℝ)*D*z ≤ x →
    ∃ N : ℕ, ∀ A : ℕ, N ≤ A → lower m A x z := by
  obtain ⟨D,hD,h⟩ := eventual_compare m hm ho
  refine ⟨D,hD,?_⟩
  intro x z hx hz hxz
  obtain ⟨N,hn⟩ := exists_nat_gt (max z (max (x/z) (200000*m/x)))
  refine ⟨N+2,?_⟩
  intro A ha ε he
  have hA : 2 ≤ A := by omega
  have hn' := hn.le.trans (Nat.cast_le.mpr (show N ≤ A by omega))
  obtain ⟨hzA,hn'⟩ := max_le_iff.mp hn'
  obtain ⟨hxA,hmA⟩ := max_le_iff.mp hn'
  have hr := (div_le_iff₀ hz).mp hxA
  have h1 : 1 ≤ (A:ℝ)*(x/(200000*m)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    simpa only [one_mul] using (div_le_iff₀ hx).mp hmA
  obtain ⟨J,G,hS⟩ := setup_shift A hA
  filter_upwards [h x z hx hz hxz, obtain_pairs G he, large_mul hx (10^10),
    large_mul hz J, eventually_gt_atTop 0] with T hc hp hX hZ ht
  obtain ⟨E,hE,he'⟩ := hp
  have hL : (length (x*T):ℝ) ≤ A * (z*T) := by
    have hlen : (length (x*T):ℝ) ≤ x*T/100000 := Nat.floor_le (by positivity)
    linarith [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) T)]
  have hcap : (T:ℝ) ≤ A * cap m (length (x*T)) := by
    calc
      _ ≤ (A:ℝ)*(x/(200000*m))*T := le_mul_of_one_le_left (by positivity) h1
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (cap_lower hm hX) (by positivity)
  intro Y hy
  have hu := candidate_count hc hS ht hZ (mul_le_mul_of_nonneg_right hzA (by positivity))
    hL hcap he' hX hy
  linarith only [mul_le_mul_of_nonneg_left hu (scale_nn T),hE]
end
end Rise

/-! ## 15. Products with just one external prime -/

namespace Rise
open Finset Filter
open scoped Classical
noncomputable section

def simple (m T : ℕ) := (Icc 1 (size T)).filter fun n =>
  ¬ Two m n ∧ ∃ p : ℕ, p.Prime ∧ ¬ p ∣ m ∧ p ∣ n ∧ p*S T ≤ size T
def smoothList (m T : ℕ) := Nat.smoothNumbersUpTo (m*W T^2) (m+1)
def smoothConst (m : ℕ) := 2^((m+1).primesBelow.card) * m

lemma smooth_piece {k m A : ℕ} (hA : 0 < A) (hk : A < k)
    (hf : ∀ p : ℕ, p.Prime → p ∣ k → p ≤ m) :
    ∃ d ∈ Nat.smoothNumbersUpTo (m*A) (m+1), A < d ∧ d ∣ k := by
  have hx : ∃ d : ℕ, A < d ∧ d ∣ k := ⟨k,hk,dvd_refl _⟩
  let d := Nat.find hx
  obtain ⟨had,hd⟩ := (show A < d ∧ d ∣ k from Nat.find_spec hx)
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
  have hq : d/p ≤ A := by
    by_contra! h
    exact Nat.find_min hx (Nat.div_lt_self (show 0 < d by omega) hp.one_lt)
      ⟨h,(Nat.div_dvd_of_dvd hpd).trans hd⟩
  have ht : d ≤ m*A := by
    calc
      _ = p*(d/p) := (Nat.mul_div_cancel' hpd).symm
      _ ≤ _ := Nat.mul_le_mul (hf p hp (hpd.trans hd)) hq
  refine ⟨d,Nat.mem_smoothNumbersUpTo.mpr ⟨ht,Nat.mem_smoothNumbers.mpr ⟨by omega,?_⟩⟩,had,hd⟩
  intro q hq
  obtain ⟨hp',hd'⟩ := (Nat.mem_primeFactorsList (show d ≠ 0 by omega)).mp hq
  exact Nat.lt_succ_of_le (hf q hp' (hd'.trans hd))

lemma smooth_count {m T : ℕ} (_hm : 1 < m) :
    (smoothList m T).card ≤ smoothConst m * W T := by
  have hs : (m*W T^2).sqrt ≤ m * W T := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    apply (Nat.sqrt_le' _).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
  refine (Nat.smoothNumbersUpTo_card_le _ _).trans ?_
  rw [smoothConst,mul_assoc]
  exact Nat.mul_le_mul_left _ hs

lemma smooth_repr {m T n : ℕ} (hm : 1 < m) (hn : n ∈ simple m T) :
    ∃ d ∈ smoothList m T, n ∈ (Icc 1 (size T / W T^2)).image (d * ·) := by
  obtain ⟨hs,hno,p,hp,hpm,hpn,hps⟩ := mem_filter.mp hn
  obtain ⟨hl,hu⟩ := mem_Icc.mp hs
  obtain ⟨k,hk⟩ := hpn
  have hf : ∀ q : ℕ, q.Prime → q ∣ k → q ≤ m := by
    intro q hq hd
    have hqm : q ∣ m := by
      by_contra h
      exact hno ⟨p,q,hp,hq,hpm,h,by rw [hk]; exact Nat.mul_dvd_mul_left _ hd⟩
    exact Nat.le_of_dvd (by omega) hqm
  have hw : 0 < W T ^ 2 := pow_pos (W_pos T) _
  by_cases hsmall : k ≤ W T^2
  · have hn' : n*W T^2 ≤ size T := by
      calc
        _ = p*k*W T^2 := by rw [hk]
        _ ≤ p*W T^2*W T^2 := by gcongr
        _ = p*S T := by unfold S; ring
        _ ≤ _ := hps
    have hd : 1 ∈ smoothList m T := by
      apply Nat.mem_smoothNumbersUpTo.mpr
      exact ⟨Nat.mul_pos (by omega) hw, Nat.mem_smoothNumbers.mpr ⟨by decide,by simp⟩⟩
    exact ⟨1,hd,mem_image.mpr ⟨n,mem_Icc.mpr ⟨hl,(Nat.le_div_iff_mul_le hw).mpr hn'⟩,one_mul _⟩⟩
  · obtain ⟨d,hd,hg,hdv⟩ := smooth_piece hw (lt_of_not_ge hsmall) hf
    have hdn : d ∣ n := by rw [hk]; exact dvd_mul_of_dvd_right hdv _
    obtain ⟨e,he⟩ := hdn
    have he0 : 0 < e := Nat.pos_of_mul_pos_left (show 0 < d*e by omega)
    have he' : e*W T^2 ≤ size T := by
      calc
        _ ≤ e*d := Nat.mul_le_mul_left _ hg.le
        _ = n := (Nat.mul_comm _ _).trans he.symm
        _ ≤ _ := hu
    exact ⟨d,hd,mem_image.mpr ⟨e,mem_Icc.mpr ⟨he0,(Nat.le_div_iff_mul_le hw).mpr he'⟩,he.symm⟩⟩

lemma mass_simple {m T : ℕ} (hm : 1 < m) :
    (W T:ℝ) * mass (simple m T) ≤ smoothConst m * (size T:ℝ) := by
  have hc : mass (simple m T) ≤ mass (smoothList m T) * ((size T / W T^2:ℕ):ℝ) := by
    refine mass_cover_const (f:=fun d => (Icc 1 (size T / W T^2)).image (d * ·))
      (fun _ hn => smooth_repr hm hn) (fun d _ => ?_)
    exact (mass_image_le (d * ·) _).trans (mass_Icc_one _).le
  have hc' : (simple m T).card ≤ smoothConst m * W T * (size T / W T^2) := by
    unfold mass at hc
    exact (show (simple m T).card ≤ (smoothList m T).card * (size T / W T^2)
      by exact_mod_cast hc).trans (Nat.mul_le_mul_right _ (smooth_count hm))
  have ht : W T * (simple m T).card ≤ smoothConst m * size T := by
    calc
      _ ≤ W T * (smoothConst m * W T * (size T / W T^2)) := Nat.mul_le_mul_left _ hc'
      _ = smoothConst m * (W T^2 * (size T / W T^2)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  unfold mass
  exact_mod_cast ht

lemma simple_small {m : ℕ} (hm : 1 < m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, scale T * mass (simple m T) ≤ ε := by
  filter_upwards [ell_real.eventually (eventually_ge_atTop (16*(smoothConst m:ℝ)/ε)),
    eventually_gt_atTop 0] with T hT ht
  have he := (div_le_iff₀ hε).mp hT
  have hp : 0 < (ell T:ℝ) := Nat.cast_pos.mpr (ell_pos T)
  have h := mass_simple (T:=T) hm
  rw [size_cast,W,Nat.cast_pow] at h
  rw [scale_eq,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hp
  linarith only [h,mul_le_mul_of_nonneg_right he (sq_nonneg (T:ℝ))]
end
end Rise

/-! ## 16. The greedy sequence and delayed values -/

namespace Rise
open Finset Filter OMA.S_oeis_a387231_c2 OMA.R_oeis_a387231_c2_R3
open scoped Classical
noncomputable section

def Cut (m B : ℕ) := ∀ i : ℕ, B < a i →
      3 ≤ i ∧ (a (i-1) < a i ↔ m.Coprime (a i)) ∧
      (a i < a (i+1) ↔ m.Coprime (a (i+1))) ∧
      (a (i-1-1) < a (i-1) ↔ m.Coprime (a (i-1)))
def Top (i : ℕ) := 3 ≤ i ∧ a (i-1) < a (i-2) ∧ a (i-1) < a i
def Fresh (i y : ℕ) := ∀ j : ℕ, 1 ≤ j → j ≤ i → a j ≠ y
def Late (T : ℕ) (X : ℝ) (y : ℕ) :=
    (y:ℝ) + X ≤ 16*(T:ℝ)^2 ∧
    ∃ i : ℕ, 3 ≤ i ∧ a (i-1) < a (i-2) ∧ a (i-1) < a i ∧
          (y:ℝ) + X ≤ a i ∧ Fresh i y
def P (m T : ℕ) (X : ℝ) :=
    (Icc 1 (16*T^2)).filter fun y => Late T X y ∧
      (¬ Full m y ∨ (¬ Two m y ∧ ∃ r : ℕ, r.Prime ∧ ¬ r ∣ m ∧ r ∣ y ∧ r ≤ 2*T))
def D (m T : ℕ) (X Z : ℝ) :=
    (Icc 1 (16*T^2)).filter fun y => Late T X y ∧ Full m y ∧ Two m y ∧
      ∃ r : ℕ, r.Prime ∧ ¬ r ∣ m ∧ r ∣ y ∧ (r:ℝ) ≤ Z
def U (X : ℝ) := 1/10000 * X
def V (X : ℝ) := 1999/2000 * X
def Near (i : ℕ) (X : ℝ) := ∃ k, k ≤ i ∧ Top k ∧ (a i:ℝ) ≤ a k + 0.00005*X
def succVal (n : ℕ) := a (Function.invFun a n + 1)
def prevVal (n : ℕ) := a (Function.invFun a n - 1)

@[simp] lemma succ_a (i : ℕ) : succVal (a i) = a (i+1) := by
  rw [succVal, Function.leftInverse_invFun a_injective i]
@[simp] lemma prev_a (i : ℕ) : prevVal (a i) = a (i-1) := by
  rw [prevVal, Function.leftInverse_invFun a_injective i]

lemma fresh_prev {i j : ℕ} (h : j < i) : Fresh j (a i) := by
  intro k _ hkj he
  have := a_injective he
  omega
lemma Fresh.early {i j y : ℕ} (h : Fresh i y) (hj : j ≤ i) : Fresh j y :=
  fun k hk hkj => h k hk (hkj.trans hj)
lemma seen {y i : ℕ} (h : ¬ Fresh i y) : ∃ j, 1 ≤ j ∧ j ≤ i ∧ a j = y := by
  unfold Fresh at h
  push Not at h
  exact h

lemma d_ready (m T : ℕ) (X Z : ℝ) : prepared m T X Z (D m T X Z) := by
  intro y hy
  obtain ⟨hi,hl,hf,_,r,hr,hm,hd,hz⟩ := mem_filter.mp hy
  exact ⟨(mem_Icc.mp hi).1,(size_cast T).symm ▸ hl.1,hf,r,⟨hr,hm,hz⟩,hd⟩

lemma make_late {T i y : ℕ} {X : ℝ} (h : (y:ℝ)+X ≤ size T) (hi : Top i)
    (ha : (y:ℝ)+X ≤ a i) (hf : Fresh i y) : Late T X y :=
  ⟨by rwa [size_cast] at h,i,hi.1,hi.2.1,hi.2.2,ha,hf⟩

lemma cop_not_full {m n : ℕ} (hm : 1 < m) (hn : m.Coprime n) : ¬Full m n := by
  intro h
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  exact (hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hd hn)) (h _ hp hd)

lemma p_cop {m T n : ℕ} {X : ℝ} (hm : 1 < m) (h : m.Coprime n)
    (hi : 0 < n) (hl : Late T X n) (hX : 0 ≤ X) : n ∈ P m T X := by
  have hu : (n:ℝ) ≤ 16*(T:ℝ)^2 := by linarith [hl.1]
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hi,by exact_mod_cast hu⟩,hl,Or.inl (cop_not_full hm h)⟩

lemma late_succ {T i : ℕ} {X : ℝ} (hX : 0 < X) (hn : Near i X)
    (hb : a i ≤ size T) (hg : (a (i+1):ℝ) + 0.9996*X ≤ a i) :
    Late T (V X) (a (i+1)) := by
  obtain ⟨k,hk,ht,hl⟩ := hn
  have h' : (a i:ℝ) ≤ size T := by exact_mod_cast hb
  exact make_late (by unfold V; linarith) ht (by unfold V; linarith) (fresh_prev (by omega))

lemma p_mono {m T : ℕ} {x y : ℝ} (h : x ≤ y) : P m T y ⊆ P m T x := by
  intro n hn
  obtain ⟨hi,⟨hu,i,h1,h2,h3,ha,hf⟩,he⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hi,⟨by linarith,i,h1,h2,h3,by linarith,hf⟩,he⟩

def prior (X : Finset ℕ) := X.image succVal
def earlier (X : Finset ℕ) := X.image prevVal

lemma into_prior {i : ℕ} {X : Finset ℕ} (hi : 1 ≤ i) (h : a (i-1) ∈ X) :
    a i ∈ prior X := by
  exact mem_image.mpr ⟨a (i-1),h,by rw [succ_a,Nat.sub_add_cancel hi]⟩

lemma into_earlier {i : ℕ} {X : Finset ℕ} (h : a (i+1) ∈ X) : a i ∈ earlier X :=
  mem_image.mpr ⟨a (i+1),h,by rw [prev_a,Nat.add_sub_cancel]⟩

lemma prior_mass (X : Finset ℕ) : mass (prior X) ≤ mass X := mass_image_le _ _
lemma earlier_mass (X : Finset ℕ) : mass (earlier X) ≤ mass X := mass_image_le _ _

-- The full-multiple argument here is adapted from the parent reduction, R3.recent.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0bf3dce4f1bc6c9fbb17597edcb6bcc5bad6967b/reductions/oeis-a387231-c2.R3.lean#L796-L830
lemma lift_rise {m B i p : ℕ} (hm : 1 < m) (cut : Cut m B)
    (hi : 3 ≤ i) (hl : B+m*p < a i)
    (up : a (i-1-1)<a (i-1)) (hp : p.Prime) (pd : p ∣ a (i-1)) :
    ∃ k, k < i ∧ Top k ∧ a i ≤ a k + m*p := by
  let f := m*p*((a i-1)/(m*p))
  have mp : 0< m*p := Nat.mul_pos (by omega) hp.pos
  have lo : a i≤f+m*p := by
    have d := Nat.div_add_mod (a i-1) (m*p)
    have e := Nat.mod_lt (a i-1) mp
    unfold f
    omega
  have lt : f<a i := by
    have d : f≤a i-1 := Nat.mul_div_le _ _
    omega
  have prev : ∃ j, 1≤j ∧ j< i ∧ a j=f := by
    by_contra! no
    have h := greedy (show 2≤ i-1 by omega) (show 0<f by omega)
      (fun j hj hji => no j hj (by omega))
      (Or.inl ⟨up,sharing_dvd hp.one_lt
        (show p∣f from dvd_mul_of_dvd_left (dvd_mul_left _ _) _) pd (a_pos (by omega))⟩)
    rw [show i-1+1=i by omega] at h
    omega
  obtain ⟨j,_,ji,ej⟩ := prev
  have hb : B<a j := by omega
  have md : m∣a j := by rw [ej]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  obtain ⟨l,v⟩ := turn hm cut hb md
  have jj := (cut j hb).1
  have jne : j ≠ i-1 := by rintro rfl; omega
  refine ⟨j+1,by omega,⟨by omega,?_,?_⟩,by omega⟩
  · simpa only [Nat.add_sub_cancel,show j+1-2=j-1 by omega] using l
  · simpa only [Nat.add_sub_cancel] using v
end
end Rise

/-! ## 17. Uniform geometric bounds -/

namespace Rise
open Finset Filter OMA.S_oeis_a387231_c2 OMA.R_oeis_a387231_c2_R3
open scoped Classical
noncomputable section

structure Regime (m B T C : ℕ) (X Z : ℝ) : Prop where
  hm : 1 < m
  cut : Cut m B
  tpos : 0 < T
  cpos : 2 ≤ C
  s2 : 2 ≤ S T
  xp : 0 < X
  zp : 0 < Z
  bz : (B:ℝ) < Z
  mz : 2*(m:ℝ) < Z
  narrow : (m:ℝ)*Z ≤ 0.00005*X
  cubic : (size T:ℝ) < Z^3
  xz : X ≤ (C:ℝ)*Z
  zc : Z ≤ (C:ℝ)*T
  sizeZ : (size T:ℝ) ≤ (C:ℝ)*T*Z
  sizeZZ : (size T:ℝ) ≤ (C:ℝ)*Z^2
  short : C*T*S T ≤ size T

lemma regime_eventually {m B : ℕ} {x z : ℝ} (hm : 1 < m) (cut : Cut m B)
    (hx : 0 < x) (hz : 0 < z) (hxz : (m:ℝ)*z ≤ 0.00005*x) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ᶠ T : ℕ in atTop, Regime m B T C (x*T) (z*T) := by
  obtain ⟨C,hC⟩ := exists_nat_gt (max 2 (max (x/z) (max z (max (16/z) (16/z^2)))))
  simp only [max_lt_iff] at hC
  obtain ⟨hc,h1,h2,h3,h4⟩ := hC
  have hc' : 2 ≤ C := by exact_mod_cast hc.le
  have h1' := (div_lt_iff₀ hz).mp h1
  have h3' := (div_lt_iff₀ hz).mp h3
  have h4' := (div_lt_iff₀ (by positivity : 0 < z^2)).mp h4
  refine ⟨C,hc',?_⟩
  filter_upwards [eventually_gt_atTop 0, lower_S,
    (tend_mul hz).eventually (eventually_gt_atTop (B:ℝ)),
    (tend_mul hz).eventually (eventually_gt_atTop (2*(m:ℝ))),
    (tend_mul (show 0 < z^3 by positivity)).eventually (eventually_gt_atTop 16),
    ell_tendsto.eventually (eventually_ge_atTop C),pow_S 2] with T ht hs hb hmz hcu hell hS
  have ht' : 0 < (T:ℝ) := by positivity
  refine ⟨hm, cut, ht, hc', hs, by positivity, by positivity, hb, hmz, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hxz ht'.le]
  · rw [size_cast]
    linarith only [mul_lt_mul_of_pos_right hcu (sq_pos_of_pos ht')]
  · linarith only [mul_le_mul_of_nonneg_right h1'.le ht'.le]
  · gcongr
  · rw [size_cast]
    linarith only [mul_le_mul_of_nonneg_right h3'.le (sq_nonneg (T:ℝ))]
  · rw [size_cast]
    linarith only [mul_le_mul_of_nonneg_right h4'.le (sq_nonneg (T:ℝ))]
  · have hsc : C ≤ S T := (hell.trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)).trans
      (Nat.le_self_pow (by decide : 4 ≠ 0) _)
    calc
      _ ≤ S T * T * S T := by gcongr
      _ = S T^2*T := by ring
      _ ≤ T*T := Nat.mul_le_mul_right _ hS
      _ ≤ _ := by unfold size; nlinarith

namespace Regime
variable {m B T C : ℕ} {X Z : ℝ} (h : Regime m B T C X Z)
include h

lemma z_small : Z ≤ 0.00005*X := by
  have hm : (1:ℝ) ≤ m := by exact_mod_cast h.hm.le
  exact (le_mul_of_one_le_left h.zp.le hm).trans h.narrow

lemma cap_prime {p q : ℕ} (hq : Z < q) (hb : p*q ≤ size T) : p ≤ C*T := by
  have hu : (p:ℝ)*q ≤ size T := by exact_mod_cast hb
  have h1 : (p:ℝ)*Z ≤ (C:ℝ)*T*Z :=
    (mul_le_mul_of_nonneg_left hq.le (by positivity)).trans (hu.trans h.sizeZ)
  exact_mod_cast le_of_mul_le_mul_right h1 h.zp

lemma cap_coef {p q k : ℕ} (hp : Z < p) (hq : Z < q) (hb : k*p*q ≤ size T) : k ≤ C := by
  have hu : (k:ℝ)*p*q ≤ size T := by exact_mod_cast hb
  have hh : (k:ℝ)*Z^2 ≤ (C:ℝ)*Z^2 := by
    refine le_trans ?_ (hu.trans h.sizeZZ)
    rw [sq,←mul_assoc]
    have := h.zp
    gcongr
  exact_mod_cast le_of_mul_le_mul_right hh (sq_pos_of_pos h.zp)

lemma no_three {p q r : ℕ} (hp : Z < p) (hq : Z < q) (hr : Z < r)
    (hb : p*q*r ≤ size T) : False := by
  have hl : Z^3 ≤ (p:ℝ)*q*r := by
    rw [pow_succ,sq]
    have := h.zp
    gcongr
  exact h.cubic.not_ge (hl.trans (by exact_mod_cast hb))

lemma not_m {p : ℕ} (hp : Z < p) : ¬ p ∣ m := by
  intro hd
  have hl : (p:ℝ) ≤ m := by exact_mod_cast Nat.le_of_dvd (by have := h.hm; omega) hd
  linarith [h.mz,Nat.cast_nonneg (α:=ℝ) m]

lemma abv {t : ℕ} (ht : 0.9996*X ≤ t) : B < t := by
  exact Nat.cast_lt.mp (show (B:ℝ)<t by linarith [h.bz,h.z_small,h.xp])

lemma near_small {i p : ℕ} (hi : 3 ≤ i) (ht : 0.9996*X ≤ a i) (up : a (i-1-1) < a (i-1))
    (hp : p.Prime) (hd : p ∣ a (i-1)) (hs : (p:ℝ) ≤ Z) : Near i X := by
  have hmp := (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg m)).trans h.narrow
  have hl : B+m*p < a i := by
    have he : (B:ℝ)+m*p < a i := by linarith [h.bz,h.z_small,h.xp]
    exact_mod_cast he
  obtain ⟨k,hk,hk',he⟩ := lift_rise h.hm h.cut hi hl up hp hd
  have hu : (a i:ℝ) ≤ a k + m*p := by exact_mod_cast he
  exact ⟨k,hk.le,hk',by linarith⟩

lemma near_self {i : ℕ} (hi : 3 ≤ i) (up : a (i-1) < a i) (hd : a (i-1) < a (i-1-1)) :
    Near i X :=
  ⟨i,le_rfl,⟨hi,by rwa [show i-2=i-1-1 by omega],up⟩,by linarith [h.xp]⟩

lemma prime_medium {p n : ℕ} (hp : p.Prime) (hd : p ∣ n) (hb : n ≤ size T)
    (he : Medium T Z n) (hn : 0 < n) : p*S T ≤ size T := by
  obtain ⟨q,hq,hqs,hqZ,hqd⟩ := he
  by_cases eq : p=q
  · subst p
    have hq' : q ≤ C*T := by exact_mod_cast hqZ.trans h.zc
    exact (Nat.mul_le_mul_right _ hq').trans h.short
  · have hmul := ((Nat.coprime_primes hp hq).mpr eq).mul_dvd_of_dvd_of_dvd hd hqd
    exact (Nat.mul_le_mul_left p hqs.le).trans ((Nat.le_of_dvd hn hmul).trans hb)
end Regime
end
end Rise

/-! ## 18. Classification of delayed successors -/

namespace Rise
open Finset Filter OMA.S_oeis_a387231_c2 OMA.R_oeis_a387231_c2_R3
open scoped Classical
noncomputable section

def light (m T : ℕ) (X Z : ℝ) :=
  P m T (V X) ∪ D m T (V X) Z ∪ simple m T

structure Product (T C : ℕ) (Z : ℝ) (w k p q : ℕ) : Prop where
  prime1 : p.Prime
  prime2 : q.Prime
  left : Z < p
  right : Z < q
  cleft : p ≤ C*T
  cright : q ≤ C*T
  pos : 0 < k
  bound : k ≤ C
  eq : w = k*p*q

lemma Product.mem {T C w k p q : ℕ} {Z : ℝ} (h : Product T C Z w k p q) :
    w ∈ pool T C := by
  rw [h.eq]
  exact in_pool h.pos h.bound h.prime1 h.prime2 h.cleft h.cright

lemma mass_light (m T : ℕ) (X Z : ℝ) :
    mass (light m T X Z) ≤ mass (P m T (V X)) + mass (D m T (V X) Z) + mass (simple m T) :=
  (mass_union_le _ _).trans (add_le_add_left (mass_union_le _ _) _)

lemma second_factor {m p w : ℕ} (hp : p.Prime) (hd : p ∣ w) (ht : Two m w) :
    ∃ q : ℕ, q.Prime ∧ ¬ q ∣ m ∧ p*q ∣ w := by
  obtain ⟨r,s,hr,hs,rm,sm,h⟩ := ht
  by_cases he : p=r
  · exact ⟨s,hs,sm,by rwa [he]⟩
  · exact ⟨r,hr,rm,((Nat.coprime_primes hp hr).mpr he).mul_dvd_of_dvd_of_dvd
      hd ((dvd_mul_right _ _).trans h)⟩

lemma Late.bound {T n : ℕ} {X : ℝ} (h : Late T X n) (hx : 0 ≤ X) : n ≤ size T := by
  have h' : (n:ℝ) ≤ size T := by rw [size_cast]; linarith [h.1]
  exact_mod_cast h'

lemma rise_prime {i : ℕ} (hi : 2 ≤ i) (hu : a (i-1) < a i) :
    ∃ p, Nat.Prime p ∧ p ∣ a (i+1) ∧ p ∣ a i := by
  rcases leave hi with h|h
  · exact common_prime h.2
  · exact (hu.not_ge h.1.le).elim

lemma entering_prime {i : ℕ} (hi : 3 ≤ i) (hu : a (i-1-1)<a (i-1)) :
    ∃ p, Nat.Prime p ∧ p ∣ a i ∧ p ∣ a (i-1) := by
  simpa only [show i-1+1=i by omega] using rise_prime (show 2 ≤ i-1 by omega) hu

lemma rise_greedy {i p y : ℕ} (hi : 2 ≤ i) (hu : a (i-1) < a i)
    (hp : p.Prime) (hd : p ∣ a i) (hpy : p ∣ y) (hy : 0 < y)
    (hf : Fresh (i+1) y) : a (i+1) < y := by
  have h := greedy hi hy (hf.early (Nat.le_succ _))
    (Or.inl ⟨hu, sharing_dvd hp.one_lt hpy hd (a_pos (by omega))⟩)
  exact lt_of_le_of_ne h (hf _ (by omega) le_rfl)

lemma cop_external {p m t : ℕ} (h : m.Coprime t) (hp : p.Prime) (hd : p ∣ t) :
    ¬ p ∣ m := hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hd h.symm)

lemma get_shift {p k q n : ℕ} (_hp : p.Prime) (hd : p ∣ n) (hl : k*p*q < n) :
    ∃ j : ℕ, 0 < j ∧ n = p*(k*q+j) := by
  obtain ⟨r,hr⟩ := hd
  have h : k*q < r := by
    have : p*(k*q) < p*r := by rw [←hr,show p*(k*q)=k*p*q by ring]; exact hl
    exact Nat.lt_of_mul_lt_mul_left this
  exact ⟨r-k*q,by omega,by rw [Nat.add_sub_of_le h.le];exact hr⟩

namespace Regime
variable {m B T C : ℕ} {X Z : ℝ} (h : Regime m B T C X Z)
include h

lemma classify {w p : ℕ} (hw : 0 < w) (hl : Late T (V X) w)
    (hp : p.Prime) (hpm : ¬p ∣ m) (hd : p ∣ w) (hs : p*S T ≤ size T) :
    w ∈ light m T X Z ∨ (Full m w ∧ ∃ k q, Product T C Z w k p q) := by
  have hu := hl.bound (by unfold V; linarith [h.xp])
  have hi := mem_Icc.mpr ⟨hw,hu⟩
  by_cases hf : Full m w
  · by_cases ht : Two m w
    · by_cases hsm : small m Z w
      · obtain ⟨r,⟨hr,hm,hz⟩,hrw⟩ := hsm
        exact Or.inl (mem_union_left _ (mem_union_right _
          (mem_filter.mpr ⟨hi,hl,hf,ht,r,hr,hm,hrw,hz⟩)))
      · obtain ⟨q,hq,hqm,hdv⟩ := second_factor hp hd ht
        have hq' : q ∣ w := (dvd_mul_left _ _).trans hdv
        have hpz : Z < p := lt_of_not_ge fun e => hsm ⟨p,⟨hp,hpm,e⟩,hd⟩
        have hqz : Z < q := lt_of_not_ge fun e => hsm ⟨q,⟨hq,hqm,e⟩,hq'⟩
        have hb := (Nat.le_of_dvd hw hdv).trans hu
        obtain ⟨k,hk⟩ := hdv
        have hk' : w = k*p*q := hk.trans (by ring)
        have hk0 : 0 < k := Nat.pos_of_mul_pos_left (by rwa [← hk] : 0 < p*q*k)
        exact Or.inr ⟨hf,k,q,hp,hq,hpz,hqz,h.cap_prime hqz hb,
          h.cap_prime hpz (by rwa [mul_comm]),hk0,
          h.cap_coef hpz hqz (by rwa [←hk']),hk'⟩
    · exact Or.inl (mem_union_right _ (mem_filter.mpr ⟨hi,ht,p,hp,hpm,hd,hs⟩))
  · exact Or.inl (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,hl,Or.inl hf⟩)))

lemma prev_bounded {p q : ℕ} (_hp : p.Prime) (hpz : Z < p) (hqz : Z < q)
    (hq : ∀ r : ℕ, r.Prime → r ∣ q → Z < r) (hb : p*q ≤ size T) :
    q.Prime := by
  have hl : 2 ≤ q := by
    have h' : (2:ℝ) < q := lt_trans (by linarith [h.mz,show (1:ℝ) < m by exact_mod_cast h.hm] :
        (2:ℝ) < Z) hqz
    exact_mod_cast h'.le
  by_contra hn
  obtain ⟨r,hr,hr1,hrq⟩ := (Nat.not_prime_iff_exists_dvd_ne hl).mp hn
  obtain ⟨s,hs⟩ := hr
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs; omega
  obtain ⟨r',hr',hrd⟩ := Nat.exists_prime_and_dvd hr1
  obtain ⟨s',hs',hsd⟩ := Nat.exists_prime_and_dvd hs1
  have hrz := hq r' hr' (hrd.trans (by rw [hs];exact dvd_mul_right _ _))
  have hsz := hq s' hs' (hsd.trans (by rw [hs];exact dvd_mul_left _ _))
  have hdiv : r'*s' ∣ q := by rw [hs]; exact Nat.mul_dvd_mul hrd hsd
  exact h.no_three hpz hrz hsz (by
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left p (Nat.le_of_dvd (by omega) hdiv)).trans hb)

end Regime
end
end Rise

/-! ## 19. Predecessors of a candidate -/

namespace Rise
open Finset Filter OMA.S_oeis_a387231_c2 OMA.R_oeis_a387231_c2_R3
open scoped Classical
noncomputable section

lemma avoid_shift {T C A p q k j t : ℕ} {Z : ℝ} (ha : C ≤ A) (hn : ¬ Shift T A Z t)
    (hp : p.Prime) (hq : q.Prime) (hpz : Z < p) (hqz : Z < q)
    (hc : p ≤ C*T) (hd : q ≤ C*T) (hk : 0 < k) (hk' : k ≤ C)
    (hj : 0 < j) (he : t = p*(k*q+j)) : A < j := by
  by_contra! hh
  exact hn ⟨p,q,k,j,hp,hq,hpz,hqz,hc.trans (Nat.mul_le_mul_right _ ha),
    hd.trans (Nat.mul_le_mul_right _ ha),hk,hk'.trans ha,hj,hh,he⟩

namespace Regime
variable {m B T C : ℕ} {X Z : ℝ} (h : Regime m B T C X Z)
include h

lemma no_prime_before {i : ℕ} (hi : 3 ≤ i) (hup : a (i-1-1) < a (i-1))
    (hmed : Medium T Z (a i)) (hlarge : ∀ p : ℕ, p.Prime → p ∣ a (i-1) → Z < p) :
    ¬ (a (i-1)).Prime := by
  intro hp
  have hz := hlarge _ hp (dvd_refl _)
  have hb : B < a (i-1) := Nat.cast_lt.mp (h.bz.trans hz)
  have hh : 2*m < a (i-1) := by exact_mod_cast h.mz.trans hz
  have he := prime_spike h.hm h.cut (show 2 ≤ i-1 by omega) hb hh hp hup
  rw [show i-1+1=i by omega] at he
  obtain ⟨q,hq,hl,hu,hd⟩ := hmed
  rw [he] at hd
  rcases hq.dvd_mul.mp hd with h2|hv
  · have := Nat.le_of_dvd (by decide : (0:ℕ)<2) h2
    have := h.s2
    omega
  · have heq := (Nat.dvd_prime hp).mp hv |>.resolve_left hq.ne_one
    exact hz.not_ge (heq ▸ hu)

lemma earlier_pair {i p : ℕ} (hi : 3 ≤ i) (hup : a (i-1-1) < a (i-1))
    (hmed : Medium T Z (a i)) (hlarge : ∀ p : ℕ, p.Prime → p ∣ a (i-1) → Z < p)
    (hb : a (i-1) ≤ size T) (hp : p.Prime) (hd : p ∣ a (i-1)) :
    ∃ q : ℕ, q.Prime ∧ Z < q ∧ a (i-1) = p*q := by
  have hnp := h.no_prime_before hi hup hmed hlarge
  have hpz := hlarge p hp hd
  obtain ⟨q,hq⟩ := hd
  have hq1 : q ≠ 1 := by rintro rfl; rw [mul_one] at hq; exact hnp (hq.symm ▸ hp)
  obtain ⟨r,hr,hrq⟩ := Nat.exists_prime_and_dvd hq1
  have hq' : ∀ r : ℕ, r.Prime → r ∣ q → Z < r := by
    intro r hr hrd
    exact hlarge r hr (by rw [hq]; exact dvd_mul_of_dvd_right hrd _)
  have hq0 := Nat.pos_of_mul_pos_left (show 0 < p*q by rw [←hq];exact a_pos (by omega))
  have hqz := (hq' _ hr hrq).trans_le (Nat.cast_le.mpr (Nat.le_of_dvd hq0 hrq))
  exact ⟨q,h.prev_bounded hp hpz hqz hq' (by rw [←hq]; exact hb),hqz,hq⟩

lemma previous_delayed {i p : ℕ} (hi : 3 ≤ i) (hup : a (i-1-1)<a (i-1))
    (hc : m.Coprime (a (i-1))) (hp : p.Prime) (hd : p ∣ a (i-1)) (hpz : Z < p)
    (ht : a i ≤ size T)
    (hgap : (a (i-1):ℝ)+m*p+X ≤ a i) : a (i-1) ∈ P m T (V X) := by
  have hl : B+m*p < a i := by
    have hp' : (p:ℝ) ≤ a (i-1) := Nat.cast_le.mpr (Nat.le_of_dvd (a_pos (by omega)) hd)
    have hu : (B:ℝ)+m*p < a i := by linarith [h.bz,h.xp]
    exact_mod_cast hu
  obtain ⟨k,hk,hk',he⟩ := lift_rise h.hm h.cut hi hl hup hp hd
  have he' : (a i:ℝ) ≤ a k + m*p := by exact_mod_cast he
  have hhigh : (a (i-1):ℝ)+X ≤ a k := by linarith
  have hs : k ≠ i-1 := by
    intro hh
    rw [hh] at hhigh
    linarith [h.xp]
  have hc' : (a i:ℝ) ≤ size T := Nat.cast_le.mpr ht
  have hl' : Late T (V X) (a (i-1)) :=
    make_late (by unfold V; linarith [h.xp,show (0:ℝ) ≤ m*p by positivity]) hk'
      (by unfold V; linarith [h.xp]) (fresh_prev (by omega))
  exact p_cop h.hm hc (a_pos (by omega)) hl' (by unfold V; linarith [h.xp])

lemma before {i A : ℕ} (hA : C+m ≤ A) (ht : 0.9996*X ≤ a i)
    (hb : a i ≤ size T) (hc : m.Coprime (a i)) (hm : Medium T Z (a i))
    (hn : ¬ Shift T A Z (a i)) : a (i-1) ∈ P m T (V X) ∨ Near i X := by
  obtain ⟨hi,hu,_,hpred⟩ := h.cut i (h.abv ht)
  have up := hu.mpr hc
  rcases arrive (show 2 ≤ i-1 by omega) with hpr|hpr
  · by_cases hs : ∃ p : ℕ, p.Prime ∧ p ∣ a (i-1) ∧ (p:ℝ) ≤ Z
    · obtain ⟨p,hp,hd,hz⟩ := hs
      exact Or.inr (h.near_small hi ht hpr hp hd hz)
    · push Not at hs
      obtain ⟨p,hp,hpt,hpd⟩ := entering_prime hi hpr
      have hpz := hs p hp hpd
      have hprev := up.le.trans hb
      obtain ⟨q,hq,hqz,he⟩ := h.earlier_pair hi hpr hm hs hprev hp hpd
      obtain ⟨j,hj,hej⟩ := get_shift (q:=q) (k:=1) hp hpt (by rw [one_mul,←he]; exact up)
      have hpq : p*q ≤ size T := he.symm.le.trans hprev
      have hjA := avoid_shift (by omega : C ≤ A) hn hp hq hpz hqz
        (h.cap_prime hqz hpq) (h.cap_prime hpz (by rwa [mul_comm]))
        (by decide : 0 < 1) (by have := h.cpos; omega) hj hej
      have he' : a i = a (i-1)+p*j := by rw [he,hej,one_mul,mul_add]
      have he'' : (a i:ℝ) = a (i-1)+p*j := by exact_mod_cast he'
      have hj' : (C:ℝ)+m ≤ j := by exact_mod_cast (hA.trans hjA.le)
      have hp' := mul_le_mul_of_nonneg_left hpz.le (Nat.cast_nonneg C)
      have hh := mul_le_mul_of_nonneg_left hj' (Nat.cast_nonneg p)
      exact Or.inl (h.previous_delayed hi hpr (hpred.mp hpr) hp hpd hpz hb
        (by linarith only [he'',hh,hp',h.xz]))
  · exact Or.inr (h.near_self hi up hpr)
end Regime
end
end Rise

/-! ## 20. Charging candidates to earlier and later values -/

namespace Rise
open Finset Filter OMA.S_oeis_a387231_c2 OMA.R_oeis_a387231_c2_R3
open scoped Classical
noncomputable section

def hard (m T C A : ℕ) (X Z : ℝ) := (pool T C).filter fun w =>
  Full m w ∧ ∃ i k p q j : ℕ, w = a (i+1) ∧ Near i X ∧ a i ≤ size T ∧
    Product T C Z w k p q ∧ A < j ∧ a i = p*(k*q+j)

def account (m T C A : ℕ) (X Z : ℝ) :=
  P m T (U X) ∪ prior (P m T (V X)) ∪ earlier (light m T X Z ∪ hard m T C A X Z)

lemma account_cost (m T C A : ℕ) (X Z : ℝ) :
    mass (account m T C A X Z) ≤ mass (P m T (U X)) + mass (P m T (V X)) +
         mass (light m T X Z) + mass (hard m T C A X Z) := by
  unfold account
  refine (mass_union_le _ _).trans ?_
  rw [add_assoc (mass (P m T (U X)) + _)]
  exact add_le_add ((mass_union_le _ _).trans (add_le_add_right (prior_mass _) _))
    ((earlier_mass _).trans (mass_union_le _ _))

namespace Regime
variable {m B T C : ℕ} {X Z : ℝ} (h : Regime m B T C X Z)
include h

lemma after {i A : ℕ} (hA : C ≤ A) (hi : 3 ≤ i) (hu : a (i-1) < a i)
    (hb : a i ≤ size T) (hc : m.Coprime (a i)) (hm : Medium T Z (a i))
    (hn : ¬ Shift T A Z (a i)) (he : Near i X)
    (hg : (a (i+1):ℝ) + 0.9996*X ≤ a i) :
    a (i+1) ∈ light m T X Z ∪ hard m T C A X Z := by
  obtain ⟨p,hp,hd,hpt⟩ := rise_prime (show 2 ≤ i by omega) hu
  have hl := late_succ h.xp he hb hg
  have hs := h.prime_medium hp hpt hb hm (a_pos (by omega))
  rcases h.classify (a_pos (by omega)) hl hp (cop_external hc hp hpt) hd hs with hl|⟨hf,k,q,hk⟩
  · exact mem_union_left _ hl
  · have hlt : a (i+1) < a i := Nat.cast_lt.mp (show (a (i+1):ℝ) < a i by linarith [h.xp])
    obtain ⟨j,hj,hej⟩ := get_shift hp hpt (hk.eq.symm.trans_lt hlt)
    have hja := avoid_shift hA hn hp hk.prime2 hk.left hk.right hk.cleft hk.cright hk.pos hk.bound hj hej
    exact mem_union_right _ (mem_filter.mpr ⟨hk.mem,hf,i,k,p,q,j,rfl,he,hb,hk,hja,hej⟩)

lemma account_seen {j A y : ℕ} (hA : C+m ≤ A) (hy : 0 < y) (hf : Fresh (j+1) y)
    (hb : a j ≤ size T) (hc : m.Coprime (a j)) (hm : Medium T Z (a j))
    (hn : ¬ Shift T A Z (a j)) (hs : shared m Z (a j) y)
    (hg : (y:ℝ)+0.9996*X ≤ a j) :
    a j ∈ account m T C A X Z := by
  have ht : 0.9996*X ≤ a j := by linarith [Nat.cast_nonneg (α:=ℝ) y]
  obtain ⟨hi,hu,_⟩ := h.cut j (h.abv ht)
  rcases h.before hA ht hb hc hm hn with hp|he
  · exact mem_union_left _ (mem_union_right _ (into_prior (by omega) hp))
  · obtain ⟨p,hp,hpt,hpy⟩ := hs
    have hl := rise_greedy (show 2 ≤ j by omega) (hu.mpr hc) hp.1 hpt hpy hy hf
    have hg' : (a (j+1):ℝ)+0.9996*X ≤ a j :=
      (add_le_add_left (Nat.cast_le.mpr hl.le) _).trans hg
    exact mem_union_right _ (into_earlier (h.after (by omega) hi (hu.mpr hc) hb hc hm hn he hg'))

lemma charge_candidate {A : ℕ} (hA : C+m ≤ A) :
    candidates m T A X Z (D m T X Z) ⊆ account m T C A X Z := by
  intro t ht
  obtain ⟨hi,hc,hm,hn,y,hy,hs,hg⟩ := mem_filter.mp ht
  obtain ⟨ht0,hb⟩ := mem_Icc.mp hi
  obtain ⟨hy',⟨hcap,i,h1,h2,h3,h4,hf⟩,_⟩ := mem_filter.mp hy
  have hy0 := (mem_Icc.mp hy').1
  have ht' : (t:ℝ)+U X ≤ (y:ℝ)+X := by unfold U; linarith [hg.2,h.xp]
  by_cases hfr : Fresh i t
  · have hl : Late T (U X) t := ⟨ht'.trans hcap,i,h1,h2,h3,ht'.trans h4,hfr⟩
    exact mem_union_left _ (mem_union_left _ (p_cop h.hm hc ht0 hl (by unfold U; linarith [h.xp])))
  · obtain ⟨j,_,hji,rfl⟩ := seen hfr
    have hj : j < i := lt_of_le_of_ne hji (by
      intro e
      subst j
      linarith [hg.2,h.xp])
    exact h.account_seen hA hy0 (hf.early hj) hb hc hm hn hs hg.1
end Regime
end
end Rise

/-! ## 21. Uniqueness of auxiliary values -/

namespace Rise
open Finset Filter OMA.S_oeis_a387231_c2 OMA.R_oeis_a387231_c2_R3
open scoped Classical
noncomputable section

def auxLimit (C N : ℕ) := C*(C+N)+1
def tagLimit (C F : ℕ) := C + F + (C*C+F)*C
def offset (C k i : ℕ) := k*(C+i)+1
def marker (C k p q i : ℕ) := p*(k*q+offset C k i)
structure Tag (T C F : ℕ) (Z : ℝ) (w t k p q s : ℕ) : Prop where
  prod : Product T C Z w k p q
  pos : 0 < s
  bound : s ≤ F
  eq : t = p*(k*q+s)

lemma offset_bounds {C k i N : ℕ} (hk : 0 < k) (hc : k ≤ C) (hi : i < N) :
    C < offset C k i ∧ offset C k i ≤ auxLimit C N := by
  have hl : C+i ≤ k*(C+i) := Nat.le_mul_of_pos_left _ hk
  exact ⟨by unfold offset; omega, Nat.succ_le_succ (Nat.mul_le_mul hc (by omega))⟩

lemma marker_inj (C k p q : ℕ) (hk : 0 < k) (hp : 0 < p) :
    Function.Injective (marker C k p q) := by
  intro i j he
  simp only [marker,offset] at he
  have e := Nat.eq_of_mul_eq_mul_left hp he
  have e' : k*(C+i) = k*(C+j) := by omega
  have := Nat.eq_of_mul_eq_mul_left hk e'
  omega

lemma Tag.large {T C F w t k p q s : ℕ} {Z : ℝ}
    (h : Tag T C F Z w t k p q s) : p ∣ t := by rw [h.eq]; exact dvd_mul_right _ _

namespace Regime
variable {m B T C : ℕ} {X Z : ℝ} (h : Regime m B T C X Z)
include h

lemma twice_bound : (T:ℝ) ≤ C*Z := by
  have h1 := h.sizeZ
  rw [size_cast] at h1
  have ht : 0 < (T:ℝ) := Nat.cast_pos.mpr h.tpos
  apply le_of_mul_le_mul_left _ ht
  linarith only [h1,sq_nonneg (T:ℝ)]

lemma factor_bound {d v q k s F : ℕ} (hv : Z < v) (hq : q ≤ C*T)
    (hk : k ≤ C) (hs : s ≤ F) (he : k*q+s = d*v) :
    d ≤ tagLimit C F := by
  have ht : k*q+s ≤ (C*C+F)*T := by
    calc
      _ ≤ C*(C*T)+F*T := Nat.add_le_add (Nat.mul_le_mul hk hq)
        (hs.trans (Nat.le_mul_of_pos_right _ h.tpos))
      _ = _ := by ring
  rw [he] at ht
  have hu : d ≤ (C*C+F)*C := by
    have hh : (d:ℝ)*v ≤ ((C:ℝ)*C+F)*T := by exact_mod_cast ht
    have he' : (d:ℝ)*Z ≤ ((C:ℝ)*C+F)*C*Z := by
      calc
        _ ≤ (d:ℝ)*v := mul_le_mul_of_nonneg_left hv.le (by positivity)
        _ ≤ _ := hh
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h.twice_bound (by positivity)
    exact_mod_cast le_of_mul_le_mul_right he' h.zp
  unfold tagLimit
  omega

lemma unique_prime {F w t k p q s r : ℕ} {E : Finset ℕ}
    (hE : Pairs (tagLimit C F) T E) (hn : w ∉ E) (ht : Tag T C F Z w t k p q s)
    (hr : r.Prime) (hrz : Z < r) (hd : r ∣ t) : r = p := by
  have hw := ht.prod
  rw [ht.eq] at hd
  rcases hr.dvd_mul.mp hd with h1|h1
  · exact ((Nat.dvd_prime hw.prime1).mp h1).resolve_left hr.ne_one
  · obtain ⟨d,he⟩ := h1
    have he' := he.trans (Nat.mul_comm _ _)
    have dh := h.factor_bound hrz hw.cright hw.bound ht.bound he'
    have d0 : 0 < d := Nat.pos_of_mul_pos_left (by rw [←he]; exact Nat.add_pos_right _ ht.pos :
      0 < r*d)
    have hc : C ≤ tagLimit C F := by unfold tagLimit; omega
    have hf : F ≤ tagLimit C F := by unfold tagLimit; omega
    apply False.elim
    apply hn
    rw [hw.eq]
    exact hE p q r k k d s hw.prime1 hw.prime2 hr
      (hw.cleft.trans (Nat.mul_le_mul_right _ hc))
      (hw.cright.trans (Nat.mul_le_mul_right _ hc))
      hw.pos (hw.bound.trans hc) hw.pos (hw.bound.trans hc) d0 dh ht.pos
      (ht.bound.trans hf) (Or.inl he')

lemma disjoint_tag {F w t k p q s w' k' p' q' s' : ℕ} {E : Finset ℕ}
    (hE : Pairs (tagLimit C F) T E) (hn : w ∉ E) (ht : Tag T C F Z w t k p q s)
    (ht' : Tag T C F Z w' t k' p' q' s') : w = w' := by
  have hw := ht.prod
  have hw' := ht'.prod
  have he := h.unique_prime hE hn ht hw'.prime1 hw'.left ht'.large
  subst p'
  have eq := Nat.eq_of_mul_eq_mul_left hw.prime1.pos (ht.eq.symm.trans ht'.eq)
  have hh : s = s' := by
    by_contra hs
    obtain ⟨j,hj,hjf,hrel⟩ : ∃ j : ℕ, 0 < j ∧ j ≤ F ∧ (k*q+j=k'*q' ∨ k'*q'+j=k*q) := by
      have h1 := ht.bound
      have h2 := ht'.bound
      rcases lt_or_gt_of_ne hs with hl|hl
      · exact ⟨s'-s,by omega,by omega,Or.inr (by omega)⟩
      · exact ⟨s-s',by omega,by omega,Or.inl (by omega)⟩
    have hc : C ≤ tagLimit C F := by unfold tagLimit; omega
    have hf : F ≤ tagLimit C F := by unfold tagLimit; omega
    apply hn
    rw [hw.eq]
    exact hE p q q' k k k' j hw.prime1 hw.prime2 hw'.prime2
      (hw.cleft.trans (Nat.mul_le_mul_right _ hc))
      (hw.cright.trans (Nat.mul_le_mul_right _ hc))
      hw.pos (hw.bound.trans hc) hw.pos (hw.bound.trans hc) hw'.pos
      (hw'.bound.trans hc) hj (hjf.trans hf) hrel
  have hq : k*q = k'*q' := by omega
  calc
    _ = p*(k*q) := by rw [hw.eq]; ring
    _ = p*(k'*q') := by rw [hq]
    _ = w' := by rw [hw'.eq]; ring
end Regime
end
end Rise

/-! ## 22. Accounting for the auxiliary values -/

namespace Rise
open Finset Filter OMA.S_oeis_a387231_c2 OMA.R_oeis_a387231_c2_R3
open scoped Classical
noncomputable section

def alt (m T C : ℕ) (X Z : ℝ) :=
  P m T (U X) ∪ earlier (light m T X Z ∪ pool T C)

def labels (m T C F : ℕ) (X Z : ℝ) (w : ℕ) :=
  (alt m T C X Z).filter fun t => ∃ k p q s, Tag T C F Z w t k p q s

lemma alt_cost (m T C : ℕ) (X Z : ℝ) :
    mass (alt m T C X Z) ≤ mass (P m T (U X)) + mass (light m T X Z) + mass (pool T C) := by
  unfold alt
  rw [add_assoc]
  exact (mass_union_le _ _).trans (add_le_add_right
    ((earlier_mass _).trans (mass_union_le _ _)) _)

namespace Regime
variable {m B T C : ℕ} {X Z : ℝ} (h : Regime m B T C X Z)
include h

lemma cop_marker {w k p q : ℕ} (hw : Product T C Z w k p q) (hf : Full m w)
    (n : ℕ) : m.Coprime (marker C k p q n) := by
  have hmp : m.Coprime p := (hw.prime1.coprime_iff_not_dvd.mpr (h.not_m hw.left)).symm
  have hmq : m.Coprime q := (hw.prime2.coprime_iff_not_dvd.mpr (h.not_m hw.right)).symm
  apply Nat.coprime_mul_iff_right.mpr
  refine ⟨hmp,?_⟩
  by_contra hn
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd
    (show Nat.gcd m (k*q+offset C k n) ≠ 1 from hn)
  have hrm := hd.trans (Nat.gcd_dvd_left _ _)
  have hrd := hd.trans (Nat.gcd_dvd_right _ _)
  have hrw := hf r hr hrm
  rw [hw.eq] at hrw
  have hrkp := (Nat.Coprime.of_dvd_left hrm hmq).dvd_of_dvd_mul_right hrw
  have hrk := (Nat.Coprime.of_dvd_left hrm hmp).dvd_of_dvd_mul_right hrkp
  have he : r ∣ offset C k n := (Nat.dvd_add_right (dvd_mul_of_dvd_left hrk q)).mp hrd
  have hu := (Nat.dvd_add_right (dvd_mul_of_dvd_left hrk (C+n))).mp he
  exact hr.ne_one (Nat.dvd_one.mp hu)

lemma marker_gap {w t k p q n j N A : ℕ} (hw : Product T C Z w k p q)
    (hn : n < N) (ha : auxLimit C N + C ≤ A) (hj : A < j) (ht : t = p*(k*q+j)) :
    (w:ℝ)+X ≤ marker C k p q n ∧ (marker C k p q n:ℝ)+X ≤ t := by
  obtain ⟨hl,hu⟩ := offset_bounds hw.pos hw.bound hn
  have h1 : w+C*p ≤ marker C k p q n := by
    calc
      _ ≤ w+offset C k n*p := Nat.add_le_add_left (Nat.mul_le_mul_right _ hl.le) _
      _ = _ := by rw [hw.eq,marker]; ring
  have h2 : marker C k p q n+C*p ≤ t := by
    calc
      _ = p*(k*q+(offset C k n+C)) := by unfold marker; ring
      _ ≤ _ := by rw [ht]; exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (by omega) _)
  have hx := h.xz.trans (mul_le_mul_of_nonneg_left hw.left.le (Nat.cast_nonneg _))
  exact ⟨(add_le_add_right hx _).trans (by exact_mod_cast h1),
    (add_le_add_right hx _).trans (by exact_mod_cast h2)⟩

lemma label_near {F w t k p q s i : ℕ} {E : Finset ℕ}
    (hE : Pairs (tagLimit C F) T E) (hn : w ∉ E) (ht : Tag T C F Z w t k p q s)
    (hi : 3 ≤ i) (hup : a (i-1) < a i) (he : a i = t)
    (hwt : (w:ℝ)+X ≤ t) (hw : 0 < w) (hfr : Fresh i w) : Near i X := by
  rcases arrive (show 2 ≤ i-1 by omega) with up|down
  · obtain ⟨r,hr,hrd,hrp⟩ := entering_prime hi up
    have hrz : (r:ℝ) ≤ Z := by
      by_contra! he'
      have er := h.unique_prime hE hn ht hr he' (he ▸ hrd)
      subst r
      have hpd : p ∣ w := by
        rw [ht.prod.eq]
        exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      have hgreedy := greedy (show 2 ≤ i-1 by omega) hw (hfr.early (Nat.sub_le i 1))
        (Or.inl ⟨up,sharing_dvd hr.one_lt hpd hrp (a_pos (by omega))⟩)
      rw [show i-1+1=i by omega,he] at hgreedy
      linarith [h.xp,Nat.cast_le (α:=ℝ) |>.mpr hgreedy]
    have htg : 0.9996*X ≤ a i := by rw [he]; linarith [Nat.cast_nonneg (α:=ℝ) w,h.xp]
    exact h.near_small hi htg up hr hrp hrz
  · exact h.near_self hi hup down

lemma label_seen {F w t k p q s i : ℕ} {E : Finset ℕ}
    (hE : Pairs (tagLimit C F) T E) (hn : w ∉ E) (ht : Tag T C F Z w t k p q s)
    (he : a i = t) (hwt : (w:ℝ)+X ≤ t) (hw : 0 < w) (hfr : Fresh (i+1) w)
    (hc : m.Coprime t) (hb : t ≤ size T) :
    a (i+1) ∈ light m T X Z ∪ pool T C := by
  have htg : 0.9996*X ≤ a i := by rw [he]; linarith [Nat.cast_nonneg (α:=ℝ) w,h.xp]
  obtain ⟨hi,hup,_⟩ := h.cut i (h.abv htg)
  have up := hup.mpr (by rwa [he])
  have hnear := h.label_near hE hn ht hi up he hwt hw (hfr.early (Nat.le_succ _))
  have hpd : p ∣ w := by rw [ht.prod.eq]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hlt := rise_greedy (show 2 ≤ i by omega) up ht.prod.prime1
    (by rw [he]; exact ht.large) hpd hw hfr
  have hlt' : (a (i+1):ℝ) < w := by exact_mod_cast hlt
  have hl := late_succ h.xp hnear (he.le.trans hb) (by rw [he];linarith [h.xp])
  obtain ⟨r,hr,hd,htr⟩ := rise_prime (show 2 ≤ i by omega) up
  rw [he] at htr
  have hrb : r ≤ C*T := by
    rcases le_or_gt (r:ℝ) Z with hrz|hrz
    · exact_mod_cast hrz.trans h.zc
    · rw [h.unique_prime hE hn ht hr hrz htr]; exact ht.prod.cleft
  have hs := (Nat.mul_le_mul_right (S T) hrb).trans h.short
  rcases h.classify (a_pos (by omega)) hl hr (cop_external hc hr htr) hd hs with hu|⟨_,k',q',hh⟩
  · exact mem_union_left _ hu
  · exact mem_union_right _ hh.mem

lemma label_alt {F w t k p q s i : ℕ} {E : Finset ℕ}
    (hE : Pairs (tagLimit C F) T E) (hn : w ∉ E) (ht : Tag T C F Z w t k p q s)
    (hw : w = a (i+1)) (hi : Near i X) (hb : a i ≤ size T)
    (hg : (w:ℝ)+X ≤ t ∧ (t:ℝ)+X ≤ a i) (hc : m.Coprime t) :
    t ∈ alt m T C X Z := by
  have hw0 : 0 < w := hw.symm ▸ a_pos (by omega)
  have ht0 : 0 < t := Nat.cast_pos.mp (show (0:ℝ)<t by linarith [hg.1,h.xp,Nat.cast_nonneg (α:=ℝ) w])
  have hbs : (a i:ℝ) ≤ size T := by exact_mod_cast hb
  by_cases hf : Fresh i t
  · obtain ⟨l,hl,htop,hnear⟩ := hi
    have hlate : Late T (U X) t := make_late (by unfold U; linarith [hg.2,h.xp]) htop
      (by unfold U; linarith [hg.2,h.xp]) (hf.early hl)
    exact mem_union_left _ (p_cop h.hm hc ht0 hlate (by unfold U; linarith [h.xp]))
  · obtain ⟨j,_,hj,he⟩ := seen hf
    have hji : j < i := lt_of_le_of_ne hj (by
      rintro rfl
      have he' : (a j : ℝ) = t := by exact_mod_cast he
      linarith [hg.2,h.xp])
    have hfr : Fresh (j+1) w := by rw [hw]; exact fresh_prev (by omega)
    have htb : t ≤ size T := Nat.cast_le.mp (show (t:ℝ) ≤ size T by linarith [hg.2,h.xp])
    have ha := h.label_seen hE hn ht he hg.1 hw0 hfr hc htb
    exact mem_union_right _ (he ▸ into_earlier ha)

end Regime
end
end Rise

/-! ## 23. Bounding the remaining successors by amplification -/

namespace Rise
open Finset Filter OMA.S_oeis_a387231_c2
open scoped Classical
noncomputable section

namespace Regime
variable {m B T C : ℕ} {X Z : ℝ} (h : Regime m B T C X Z)
include h

lemma many_labels {N A w : ℕ} {E : Finset ℕ} (hA : auxLimit C N + C ≤ A)
    (hE : Pairs (tagLimit C (auxLimit C N)) T E) (hn : w ∉ E)
    (hw : w ∈ hard m T C A X Z) :
    (N:ℝ) ≤ mass (labels m T C (auxLimit C N) X Z w) := by
  obtain ⟨_,hf,i,k,p,q,j,hwi,hi,hb,hprod,hj,he⟩ := mem_filter.mp hw
  rw [← show mass (range N) = (N:ℝ) by simp [mass]]
  refine mass_inj (f:=marker C k p q) ?_ (marker_inj C k p q hprod.pos hprod.prime1.pos).injOn
  intro n hn'
  have hnN := mem_range.mp hn'
  have hs := offset_bounds hprod.pos hprod.bound hnN
  have ht : Tag T C (auxLimit C N) Z w (marker C k p q n) k p q (offset C k n) :=
    ⟨hprod,by omega,hs.2,rfl⟩
  have hg := h.marker_gap hprod hnN hA hj he
  have halt := h.label_alt hE hn ht hwi hi hb hg (h.cop_marker hprod hf n)
  exact mem_filter.mpr ⟨halt,k,p,q,_,ht⟩

lemma amplify {N A : ℕ} {E : Finset ℕ} (hA : auxLimit C N + C ≤ A)
    (hE : Pairs (tagLimit C (auxLimit C N)) T E) :
    (N:ℝ)*mass (hard m T C A X Z) ≤ mass (alt m T C X Z) + (N:ℝ)*mass E := by
  let F := auxLimit C N
  let H := hard m T C A X Z
  let J := H \ E
  let f := labels m T C F X Z
  have hd : (↑J : Set ℕ).PairwiseDisjoint f := by
    intro w hw v _ hne
    rw [Function.onFun, disjoint_left]
    intro t ht ht'
    obtain ⟨_,k,p,q,s,htag⟩ := mem_filter.mp ht
    obtain ⟨_,k',p',q',s',htag'⟩ := mem_filter.mp ht'
    exact hne (h.disjoint_tag hE (mem_sdiff.mp hw).2 htag htag')
  have hm : (N:ℝ)*mass J ≤ mass (alt m T C X Z) := by
    calc
      _ = ∑ _w ∈ J, (N:ℝ) := by simp [mass,mul_comm]
      _ ≤ ∑ w ∈ J, mass (f w) := by
        apply sum_le_sum
        intro w hw
        obtain ⟨hw,hn⟩ := mem_sdiff.mp hw
        exact h.many_labels hA hE hn hw
      _ ≤ _ := mass_recombine (fun _ _ => filter_subset _ _) hd
  have hsub : H ⊆ J ∪ E := by
    intro w hw
    by_cases he : w ∈ E
    · exact mem_union_right _ he
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hw,he⟩)
  change (N:ℝ) * mass H ≤ _
  linarith only [hm,mul_le_mul_of_nonneg_left (mass_sub hsub) (Nat.cast_nonneg (α:=ℝ) N)]

lemma hard_bound {N A : ℕ} {E : Finset ℕ} {δ : ℝ}
    (hN : 20 ≤ (N:ℝ)) (hA : auxLimit C N + C ≤ A)
    (hE : Pairs (tagLimit C (auxLimit C N)) T E)
    (hs : scale T * mass E ≤ δ) (hc : poolBound C ≤ (N:ℝ)*δ) :
    scale T * mass (hard m T C A X Z) ≤
      (scale T * mass (P m T (U X)) + scale T * mass (light m T X Z))/20 + 2*δ := by
  have h1 := mul_le_mul_of_nonneg_left (h.amplify hA hE) (scale_nn T)
  have h2 := mul_le_mul_of_nonneg_left (alt_cost m T C X Z) (scale_nn T)
  have h3 := mass_pool h.tpos (show 0 < C by have := h.cpos; omega)
  have h4 := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) N)
  have hsum : 0 ≤ scale T * mass (P m T (U X)) + scale T * mass (light m T X Z) :=
    add_nonneg (mul_nonneg (scale_nn T) (mass_nn _)) (mul_nonneg (scale_nn T) (mass_nn _))
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<N by linarith)
  linarith only [h1,h2,h3,h4,hc,mul_le_mul_of_nonneg_right hN hsum]

lemma conclude {N A : ℕ} {E : Finset ℕ} {ε : ℝ}
    (he : 0 < ε) (hN : 20 ≤ (N:ℝ)) (hA : auxLimit C N + C ≤ A) (ha : C+m ≤ A)
    (hE : Pairs (tagLimit C (auxLimit C N)) T E)
    (hs : scale T * mass E ≤ ε/10) (hc : poolBound C ≤ (N:ℝ)*(ε/10))
    (hsim : scale T * mass (simple m T) ≤ ε/10)
    (hlo : 1.8 * (scale T * mass (D m T X Z)) ≤
      scale T * mass (candidates m T A X Z (D m T X Z)) + ε/10) :
    scale T * mass (D m T X Z) ≤ 3/5 * (scale T * mass (D m T (V X) Z))
        + 2 * (scale T * mass (P m T (U X))) + scale T * mass (P m T (V X)) + ε := by
  have hhard := h.hard_bound hN hA hE hs hc
  have h1 := mul_le_mul_of_nonneg_left (mass_mono (h.charge_candidate ha)) (scale_nn T)
  have h2 := mul_le_mul_of_nonneg_left (account_cost m T C A X Z) (scale_nn T)
  have h3 := mul_le_mul_of_nonneg_left (mass_light m T X Z) (scale_nn T)
  have huv : U X ≤ V X := by unfold U V; linarith [h.xp]
  have h4 := mul_le_mul_of_nonneg_left (mass_mono (p_mono (T:=T) (m:=m) huv)) (scale_nn T)
  have h5 := mul_nonneg (scale_nn T) (mass_nn (D m T (V X) Z))
  have h6 := mul_nonneg (scale_nn T) (mass_nn (P m T (U X)))
  linarith only [hlo,hhard,h1,h2,h3,h4,h5,h6,hsim,he]
end Regime
end
end Rise

/-! ## 24. The fixed-distance estimate -/

namespace Rise
open Finset Filter
open scoped Classical

theorem fixed_estimate {m B : ℕ} (hm : 1 < m) (ho : m.Coprime 2) (cut : Cut m B) :
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → 1 ≤ A →
    ∀ x z : ℝ, 0 < x → 0 < z → A*z ≤ x →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop,
      scale T * mass (D m T (x*T) (z*T)) ≤
        3/5 * (scale T * mass (D m T (V (x*T)) (z*T))) +
        2 * (scale T * mass (P m T (U (x*T)))) +
        scale T * mass (P m T (V (x*T))) + ε := by
  obtain ⟨d,hd,hl⟩ := count_lower m hm ho
  refine ⟨200000*(m:ℝ)*d,?_⟩
  intro A hA _ x z hx hz hxz ε he
  have hdx : 200000*(m:ℝ)*d*z ≤ x := (mul_le_mul_of_nonneg_right hA hz.le).trans hxz
  have hp : (m:ℝ)*z ≤ 0.00005*x := by
    have hh : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have ht := mul_le_mul_of_nonneg_right hh (show (0:ℝ) ≤ m*z by positivity)
    linarith only [ht,hdx,hx]
  obtain ⟨C,_,hc⟩ := regime_eventually hm cut hx hz hp
  obtain ⟨L,hl'⟩ := hl x z hx hz hdx
  have he' : 0 < ε/10 := by positivity
  obtain ⟨N,hn⟩ := exists_nat_gt (max 20 (poolBound C / (ε/10)))
  obtain ⟨hn1,hn2⟩ := max_lt_iff.mp hn
  have hn' := (div_lt_iff₀ he').mp hn2
  let J := L + auxLimit C N + C + m
  filter_upwards [hc, obtain_pairs (tagLimit C (auxLimit C N)) he', simple_small hm he',
    hl' J (by unfold J; omega) (ε/10) he'] with T hreg hpair hsimple hlow
  obtain ⟨E,hs,hE⟩ := hpair
  exact hreg.conclude (A:=J) he hn1.le (by unfold J; omega) (by unfold J; omega) hE hs hn'.le
    hsimple (hlow _ (d_ready m T (x*T) (z*T)))

end Rise

open Filter Rise in
theorem OMA.solution : OMA.R_oeis_a387231_c2_R3_H4_R1.H3 := by
  intro m B hm ho cut
  obtain ⟨A₀,h⟩ := fixed_estimate (B:=B) hm ho cut
  refine ⟨A₀,?_⟩
  intro A hA ha x z hx hz hxz ε he
  filter_upwards [h A hA ha x z hx hz hxz ε he] with T ht
  unfold U V at ht
  rw [← mul_assoc (1999/2000:ℝ) x (T:ℝ), ← mul_assoc (1/10000:ℝ) x (T:ℝ)] at ht
  unfold scale mass D P Late Full Two Fresh at ht
  convert! ht using 1 <;> congr!
