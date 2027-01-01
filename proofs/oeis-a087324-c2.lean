import OMAStatements.S_oeis_a087324_c2
/-
# Proof sketch: Murthy's conjectures on A087324, (1) true and (2) false

Notation: `comp9 n = 10^d - 1 - n` with `d` the number of decimal digits of `n`, and `sig m` the
multiset of exponents in the factorisation of `m`.

Basic fact (`sig_prime_mul`). If `p` is prime, `m ≠ 0` and `p ∤ m`, then
`sig (p * m) = {1} + sig m`: the primes of `p m` are `p` (exponent 1) and those of `m`, with
unchanged exponents.

(1) Infinitely many terms. Let `N = 10^(6k)` and `R = (10 N - 1)/9 = 11…1` (`6k + 1` ones).
Then `n = 2R = 22…2` has `6k + 1` digits (`10^(6k) ≤ 2R < 10^(6k+1)`), and
`comp9 n = 10 N - 1 - 2R = 9R - 2R = 7R = 77…7`. Since `10^6 ≡ 1 (mod 63)`, `N ≡ 1 (mod 63)`,
hence `9R = 10N - 1 ≡ 9 (mod 126)` and `R ≡ 1 (mod 14)`: `R` is odd and not divisible by `7`.
By the basic fact, `sig (2R) = {1} + sig R = sig (7R)`, so `2R` is a term (`key`). These terms
exceed every given bound, so the set of terms is infinite (`part1`).
(For `d` digits in general, `22…2` is a term whenever `6 ∤ d`; `6k + 1` suffices.)

(2) The nonempty signature `{2}` of the prime squares has no term. Suppose `P n` and
`sig n = {2}`. Then `sig (comp9 n) = {2}` as well, so `n = p^2` and `comp9 n = q^2` for primes
(`sq_of_sig`; only the squares matter). With `d ≥ 1` digits, `p^2 + q^2 = 10^d - 1`. For `d = 1`
this is `p^2 + q^2 = 9` with `p, q ≥ 1`, which has no solution (check `p, q ≤ 3`). For `d ≥ 2`,
`10^d - 1 ≡ 3 (mod 4)` while a sum of two squares is `0, 1` or `2 (mod 4)` (`sq_mod4`).
So `∀ s ≠ 0, (∀ e ∈ s, 1 ≤ e) → ∃ n, P n ∧ sig n = s` fails at `s = {2}` (`part2`).

Prior work: Amarnath Murthy (the conjectures), David Wasserman (the data), the community review
of PR 14434 (the nonempty-signature reading), and Robert Israel's analogous remark on A087325
(Jul 02 2024). The Lean argument follows a draft from the same pipeline.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA_oeis_a087324_c2_aux

open OMA.S_oeis_a087324_c2

/-- Multiplying by a new prime adds one exponent `1` to the signature. -/
lemma sig_prime_mul {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) (hpm : ¬ p ∣ m) :
    sig (p * m) = 1 ::ₘ sig m := by
  have hnot : p ∉ m.primeFactors := by
    simp [Nat.mem_primeFactors, hpm]
  have hpf : (p * m).primeFactors = insert p m.primeFactors := by
    rw [Nat.primeFactors_mul hp.ne_zero hm, hp.primeFactors, Finset.insert_eq]
  unfold sig
  rw [hpf, Finset.insert_val_of_notMem hnot, Multiset.map_cons]
  congr 1
  · rw [Nat.factorization_mul hp.ne_zero hm]
    simp [hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hpm]
  · apply Multiset.map_congr rfl
    intro q hq
    have hqp : q ≠ p := fun h => hnot (h ▸ hq)
    rw [Nat.factorization_mul hp.ne_zero hm]
    simp [hp.factorization, Ne.symm hqp]

/-- `22…2` with `6k + 1` twos is a term: its complement is `77…7`. -/
lemma key (k : ℕ) : P (2 * ((10 ^ (6 * k + 1) - 1) / 9)) := by
  have h10 : 10 ^ (6 * k + 1) = 10 * 10 ^ (6 * k) := by rw [pow_succ]; ring
  have hN63 : 10 ^ (6 * k) % 63 = 1 := by
    rw [pow_mul, Nat.pow_mod]; norm_num
  have hNpos : 1 ≤ 10 ^ (6 * k) := Nat.one_le_pow _ _ (by norm_num)
  rw [h10]
  generalize hN : 10 ^ (6 * k) = N at hN63 hNpos
  generalize hR : (10 * N - 1) / 9 = R
  have hR9 : 9 * R = 10 * N - 1 := by omega
  have hRpos : R ≠ 0 := by omega
  have hlen : (Nat.digits 10 (2 * R)).length = 6 * k + 1 := by
    rw [Nat.length_digits 10 _ (by norm_num) (by omega)]
    congr 1
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · rw [hN]; omega
    · rw [pow_succ, hN]; omega
  have hc : comp9 (2 * R) = 7 * R := by
    unfold comp9; rw [hlen, h10, hN]; omega
  refine ⟨by omega, by rw [hc]; omega, ?_⟩
  rw [hc, sig_prime_mul Nat.prime_two hRpos (by omega),
    sig_prime_mul (by norm_num) hRpos (by omega)]

/-- Conjecture (1): there are infinitely many terms. -/
theorem part1 : {n : ℕ | P n}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  refine ⟨2 * ((10 ^ (6 * a + 1) - 1) / 9), key a, ?_⟩
  have h1 : a < 10 ^ a := Nat.lt_pow_self (by norm_num)
  have h2 : 10 ^ a ≤ 10 ^ (6 * a) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 10 ^ (6 * a + 1) = 10 * 10 ^ (6 * a) := by rw [pow_succ]; ring
  omega

/-- A number with signature `{2}` is a square. -/
lemma sq_of_sig {n : ℕ} (h : sig n = {2}) : ∃ p, n = p ^ 2 := by
  have hcard : n.primeFactors.card = 1 := by
    have := congrArg Multiset.card h
    simpa [sig] using this
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
  have hn : n ≠ 0 := by rintro rfl; simp at hp
  have hfp : n.factorization p = 2 := by
    have : sig n = {n.factorization p} := by simp [sig, hp]
    rw [h] at this
    exact (Multiset.singleton_inj.mp this).symm
  refine ⟨p, ?_⟩
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization, hp, Finset.prod_singleton, hfp]

/-- Squares are `0` or `1` modulo `4`. -/
lemma sq_mod4 (p : ℕ) : p ^ 2 % 4 = 0 ∨ p ^ 2 % 4 = 1 := by
  rw [Nat.pow_mod]
  have := Nat.mod_lt p (show 4 > 0 by norm_num)
  interval_cases p % 4 <;> simp

/-- Conjecture (2) fails for the nonempty signature `{2}`. -/
theorem part2 :
    ¬ ∀ s : Multiset ℕ, s ≠ 0 → (∀ e ∈ s, 1 ≤ e) → ∃ n : ℕ, P n ∧ sig n = s := by
  intro h
  obtain ⟨n, ⟨h1, h2, h3⟩, hs⟩ := h {2} (by simp) (by simp)
  obtain ⟨p, rfl⟩ := sq_of_sig hs
  obtain ⟨q, hq⟩ := sq_of_sig (h3 ▸ hs)
  have hlt : p ^ 2 < 10 ^ (Nat.digits 10 (p ^ 2)).length :=
    Nat.lt_base_pow_length_digits (by norm_num)
  have hc : comp9 (p ^ 2) = 10 ^ (Nat.digits 10 (p ^ 2)).length - 1 - p ^ 2 := rfl
  generalize (Nat.digits 10 (p ^ 2)).length = d at hlt hc
  have hsum : p ^ 2 + q ^ 2 = 10 ^ d - 1 := by omega
  rcases Nat.lt_or_ge d 2 with hd | hd
  · interval_cases d
    · simp at hlt; omega
    · norm_num at hsum hlt
      have hp3 : p ≤ 3 := by nlinarith
      have hq3 : q ≤ 3 := by nlinarith
      interval_cases p <;> interval_cases q <;> omega
  · have h4 : 10 ^ d % 4 = 0 := by
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
      rw [pow_add]; simp [Nat.mul_mod]
    have hpos : 1 ≤ 10 ^ d := Nat.one_le_pow _ _ (by norm_num)
    rcases sq_mod4 p with hp | hp <;> rcases sq_mod4 q with hq' | hq' <;> omega

end OMA_oeis_a087324_c2_aux

theorem OMA.solution : type_of% @OMA.S_oeis_a087324_c2.main :=
  ⟨OMA_oeis_a087324_c2_aux.part1, OMA_oeis_a087324_c2_aux.part2⟩
