import FormalConjectures.Wikipedia.ErdosMoser
import Mathlib

/-
Reduction ErdosMoser.erdos_moser_conjecture.R3 of the Erdős-Moser equation S_k(m) = m^k.

Unconditionally proved inside `main` (Leo Moser 1953, Scripta Math. 19, 84-88):
1. Odd-exponent theorem: if `Odd k` and `powerSum k m = m ^ k` (`0 < k`, `0 < m`), then
   `k = 1 ∧ m = 3` (by pairing `i` with `m + 1 - i` in `ZMod (m + 1)` to obtain `(m + 1) ∣ 4`).
2. Quadratic exclusion: `powerSum 2 m ≠ m ^ 2` for all `0 < m`, hence `Even k` and `4 ≤ k`.
3. Modulo-16 obstruction: for `Even k`, `4 ≤ k`, `powerSum k m % 8 = (m / 2) % 8`, forcing
   `m % 16 = 0 ∨ m % 16 = 3` and `16 ≤ m` (ruling out `m = 3` directly).
4. Moser's `m - 1` prime-divisor congruence & squarefreeness: for every prime `p ∣ (m - 1)`,
   `(p - 1) ∣ k` and `p ∣ (m - 1) / p + 1`; in particular `Squarefree (m - 1)`.
5. Moser's `m + 1` prime-divisor congruence: for every odd prime `p ∣ (m + 1)`,
   `(p - 1) ∣ k` and `p ∣ (m + 1) / p + 2`.

Zero-overstrengthening split of the remaining reduced core (`Even k`, `4 ≤ k`, `16 ≤ m`,
`m % 16 = 0 ∨ m % 16 = 3`, `Squarefree (m - 1)`, plus both Moser prime-divisor congruences):
* `H1`: Moser's 1953 prime-factor-count obstruction (`m % 16 = 0 ∧ (m - 1).primeFactors.card ≤ 8`,
  or `m % 16 = 3 ∧ (m - 1).primeFactors.card ≤ 3`) via Moser's reciprocal-sum integrality theorem.
* `H2`: Quartic, sextic, and octic exponents (`k = 4 ∨ k = 6 ∨ k = 8`) via Faulhaber polynomials.
* `H3`: Open core (`Even k`, `10 ≤ k`, `16 ≤ m`, `m % 16 = 0 ∨ m % 16 = 3`, `Squarefree (m - 1)`,
  both Moser `m - 1` and `m + 1` congruences, at least 9 prime factors of `m - 1` when `16 ∣ m`,
  and at least 4 prime factors of `m - 1` when `m % 16 = 3`).
-/

namespace OMA.R_ErdosMoser_erdos_moser_conjecture_R3

open ErdosMoser

/-- Moser's 1953 prime-factor-count obstruction: no solution with `m % 16 = 0` and at most 8 prime
factors of `m - 1`, or `m % 16 = 3` and at most 3 prime factors of `m - 1`. -/
def H1 : Prop :=
  ∀ k m : ℕ, Even k → 4 ≤ k → 16 ≤ m → (m % 16 = 0 ∨ m % 16 = 3) →
    Squarefree (m - 1) →
    (∀ p : ℕ, p.Prime → p ∣ m - 1 → (p - 1) ∣ k ∧ p ∣ (m - 1) / p + 1) →
    ((m % 16 = 0 ∧ (m - 1).primeFactors.card ≤ 8) ∨
      (m % 16 = 3 ∧ (m - 1).primeFactors.card ≤ 3)) →
    ErdosMoser.powerSum k m ≠ m ^ k

/-- Quartic, sextic, and octic exponent exclusion (`k ∈ {4, 6, 8}`) for `16 ≤ m`. -/
def H2 : Prop :=
  ∀ k m : ℕ, Even k → 4 ≤ k → 16 ≤ m → (m % 16 = 0 ∨ m % 16 = 3) →
    (k = 4 ∨ k = 6 ∨ k = 8) →
    ErdosMoser.powerSum k m ≠ m ^ k

/-- Open core of the Erdős-Moser equation (`Even k`, `10 ≤ k`, `16 ≤ m`, `m % 16 ∈ {0, 3}`,
`Squarefree (m - 1)`, Moser congruences for both `m - 1` and odd primes dividing `m + 1`,
and prime-factor lower bounds `9 ≤ ω(m - 1)` for even `m`, `4 ≤ ω(m - 1)` for odd `m`). -/
def H3 : Prop :=
  ∀ k m : ℕ, Even k → 10 ≤ k → 16 ≤ m → (m % 16 = 0 ∨ m % 16 = 3) →
    Squarefree (m - 1) →
    (∀ p : ℕ, p.Prime → p ∣ m - 1 → (p - 1) ∣ k ∧ p ∣ (m - 1) / p + 1) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ m + 1 → (p - 1) ∣ k ∧ p ∣ (m + 1) / p + 2) →
    (m % 16 = 0 → 9 ≤ (m - 1).primeFactors.card) →
    (m % 16 = 3 → 4 ≤ (m - 1).primeFactors.card) →
    ErdosMoser.powerSum k m ≠ m ^ k

lemma powerSum_succ (k m : ℕ) (hm : 1 ≤ m) :
    powerSum k (m + 1) = powerSum k m + m ^ k := by
  simp [powerSum, Finset.sum_Ico_succ_top hm]

lemma one_add_two_pow_lt_three_pow : ∀ t : ℕ, 1 + 2 ^ (t + 2) < 3 ^ (t + 2)
  | 0 => by norm_num
  | t + 1 => by
    have ih := one_add_two_pow_lt_three_pow t
    have h2 : 2 ^ (t + 1 + 2) = 2 * 2 ^ (t + 2) := by ring
    have h3 : 3 ^ (t + 1 + 2) = 3 * 3 ^ (t + 2) := by ring
    omega

lemma odd_exponent_sol {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (hodd : Odd k)
    (heq : powerSum k m = m ^ k) : k = 1 ∧ m = 3 := by
  have hsum_succ : powerSum k (m + 1) = 2 * m ^ k := by
    rw [powerSum_succ k m hm, heq]; ring
  have hdvd : m + 1 ∣ 2 * powerSum k (m + 1) := by
    rw [← ZMod.natCast_eq_zero_iff]
    have h1 : ((2 * powerSum k (m + 1) : ℕ) : ZMod (m + 1)) =
        (∑ i ∈ Finset.Ico 1 (m + 1), (i : ZMod (m + 1)) ^ k) +
        (∑ i ∈ Finset.Ico 1 (m + 1), (i : ZMod (m + 1)) ^ k) := by
      simp [powerSum, two_mul, Nat.cast_sum, Nat.cast_pow]
    have hrev : ∑ i ∈ Finset.Ico 1 (m + 1), (i : ZMod (m + 1)) ^ k =
        ∑ i ∈ Finset.Ico 1 (m + 1), ((m + 1 - i : ℕ) : ZMod (m + 1)) ^ k := by
      refine Finset.sum_bij (fun i _ => m + 1 - i) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_Ico] at hi ⊢
        omega
      · intro i hi j hj hij
        simp only [Finset.mem_Ico] at hi hj
        omega
      · intro j hj
        simp only [Finset.mem_Ico] at hj
        exact ⟨m + 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro a ha
        simp only [Finset.mem_Ico] at ha
        rw [show m + 1 - (m + 1 - a) = a by omega]
    have h2sum : ((2 * powerSum k (m + 1) : ℕ) : ZMod (m + 1)) =
        (∑ i ∈ Finset.Ico 1 (m + 1), (i : ZMod (m + 1)) ^ k) +
        (∑ i ∈ Finset.Ico 1 (m + 1), ((m + 1 - i : ℕ) : ZMod (m + 1)) ^ k) := by
      calc ((2 * powerSum k (m + 1) : ℕ) : ZMod (m + 1))
          = (∑ i ∈ Finset.Ico 1 (m + 1), (i : ZMod (m + 1)) ^ k) +
            (∑ i ∈ Finset.Ico 1 (m + 1), (i : ZMod (m + 1)) ^ k) := h1
        _ = (∑ i ∈ Finset.Ico 1 (m + 1), (i : ZMod (m + 1)) ^ k) +
            (∑ i ∈ Finset.Ico 1 (m + 1), ((m + 1 - i : ℕ) : ZMod (m + 1)) ^ k) := by rw [hrev]
    rw [h2sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_Ico] at hi
    have hneg : ((m + 1 - i : ℕ) : ZMod (m + 1)) = -(i : ZMod (m + 1)) := by
      have hadd : ((m + 1 - i : ℕ) : ZMod (m + 1)) + (i : ZMod (m + 1)) = 0 := by
        have hnat : (m + 1 - i) + i = m + 1 := by omega
        rw [← Nat.cast_add, hnat, ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left hadd
    rw [hneg, Odd.neg_pow hodd]
    ring
  rw [hsum_succ] at hdvd
  have h4 : m + 1 ∣ 4 * m ^ k := by
    convert hdvd using 1
    ring
  have hcop : (m + 1).Coprime (m ^ k) := (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left m)).pow_right k
  have hdvd4 : m + 1 ∣ 4 := hcop.dvd_of_dvd_mul_right h4
  have hm3 : m ≤ 3 := by
    have := Nat.le_of_dvd (by omega) hdvd4
    omega
  interval_cases m
  · simp [powerSum] at heq
  · have hps : powerSum k 2 = 1 := by simp [powerSum]
    rw [hps] at heq
    have h2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  · have hps : powerSum k 3 = 1 + 2 ^ k := by
      have hI : Finset.Ico 1 3 = {1, 2} := by decide
      simp [powerSum, hI]
    rw [hps] at heq
    by_cases hk1 : k = 1
    · exact ⟨hk1, rfl⟩
    · have hk2 : 2 ≤ k := by omega
      have hlt := one_add_two_pow_lt_three_pow (k - 2)
      rw [show k - 2 + 2 = k by omega] at hlt
      omega

lemma faulhaber_two (m : ℕ) (hm : 1 ≤ m) :
    6 * (powerSum 2 m : ℤ) = (m : ℤ) * (m - 1) * (2 * m - 1) := by
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; simp [powerSum]
    · have hn1 : 1 ≤ n := by omega
      rw [powerSum_succ 2 n hn1]
      push_cast
      have hih := ih hn1
      linarith

lemma ne_two_of_sol {m : ℕ} (hm : 0 < m) (heq : powerSum 2 m = m ^ 2) : False := by
  have hf := faulhaber_two m hm
  have heqz : (powerSum 2 m : ℤ) = (m : ℤ) ^ 2 := by exact_mod_cast heq
  rw [heqz] at hf
  have hpoly : (m : ℤ) * (2 * (m : ℤ) ^ 2 - 9 * (m : ℤ) + 1) = 0 := by linarith
  have hm0 : (m : ℤ) ≠ 0 := by omega
  have hquad : 2 * (m : ℤ) ^ 2 - 9 * (m : ℤ) + 1 = 0 := (mul_eq_zero.mp hpoly).resolve_left hm0
  by_cases hm5 : 5 ≤ m
  · have hmz : (5 : ℤ) ≤ m := by exact_mod_cast hm5
    nlinarith
  · interval_cases m <;> norm_num at hquad

lemma odd_pow_mod_eight {i k : ℕ} (hi : i % 2 = 1) (hk : Even k) : i ^ k % 8 = 1 := by
  obtain ⟨t, rfl⟩ := hk
  have hsq : i ^ 2 % 8 = 1 := by
    have hmod : i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 := by omega
    rw [Nat.pow_mod]
    rcases hmod with h | h | h | h <;> rw [h] <;> decide
  have hpow : ∀ n : ℕ, (i ^ 2) ^ n % 8 = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.mul_mod, ih, hsq]
  rw [← two_mul, pow_mul]
  exact hpow t

lemma even_pow_mod_eight {i k : ℕ} (hi : i % 2 = 0) (hk : 4 ≤ k) : i ^ k % 8 = 0 := by
  have h2 : 2 ∣ i := Nat.dvd_of_mod_eq_zero hi
  have hpow : 2 ^ 4 ∣ i ^ k := by
    calc 2 ^ 4 ∣ 2 ^ k := Nat.pow_dvd_pow 2 hk
      _ ∣ i ^ k := pow_dvd_pow_of_dvd h2 k
  have h8 : 8 ∣ i ^ k := dvd_trans (by decide : 8 ∣ 2 ^ 4) hpow
  exact Nat.mod_eq_zero_of_dvd h8

lemma powerSum_mod_eight {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) :
    ∀ m : ℕ, powerSum k m % 8 = (m / 2) % 8 := by
  intro m
  induction m with
  | zero => simp [powerSum]
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; simp [powerSum]
    · rw [powerSum_succ k n (by omega), Nat.add_mod, ih]
      by_cases hpar : n % 2 = 0
      · rw [even_pow_mod_eight hpar hk4]
        have hdiv : (n + 1) / 2 = n / 2 := by omega
        rw [hdiv]; simp
      · have hodd : n % 2 = 1 := by omega
        rw [odd_pow_mod_eight hodd hk]
        have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
        rw [hdiv]
        simp [Nat.add_mod]

lemma mod_sixteen_of_sol {k m : ℕ} (hk : Even k) (hk4 : 4 ≤ k) (hm : 0 < m)
    (heq : powerSum k m = m ^ k) : (m % 16 = 0 ∨ m % 16 = 3) ∧ 16 ≤ m := by
  have hmod := powerSum_mod_eight hk hk4 m
  rw [heq] at hmod
  have hres : m % 16 = 0 ∨ m % 16 = 3 := by
    by_cases hpar : m % 2 = 0
    · rw [even_pow_mod_eight hpar hk4] at hmod
      left; omega
    · have hodd : m % 2 = 1 := by omega
      rw [odd_pow_mod_eight hodd hk] at hmod
      right; omega
  have hm16 : 16 ≤ m := by
    by_contra hlt
    have hm3 : m = 3 := by omega
    subst hm3
    have hps : powerSum k 3 = 1 + 2 ^ k := by
      have hI : Finset.Ico 1 3 = {1, 2} := by decide
      simp [powerSum, hI]
    rw [hps] at heq
    have hlt3 := one_add_two_pow_lt_three_pow (k - 2)
    rw [show k - 2 + 2 = k by omega] at hlt3
    omega
  exact ⟨hres, hm16⟩

lemma zmod_sum_pow {p k : ℕ} [NeZero p] (hp : p.Prime) (hk : 0 < k) :
    ∑ r : ZMod p, r ^ k = if (p - 1) ∣ k then (-1 : ZMod p) else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hdvd : (p - 1) ∣ k
  · rw [if_pos hdvd]
    obtain ⟨t, rfl⟩ := hdvd
    have hsplit := Finset.add_sum_erase Finset.univ (fun r : ZMod p => r ^ ((p - 1) * t))
      (Finset.mem_univ (0 : ZMod p))
    have h0 : (0 : ZMod p) ^ ((p - 1) * t) = 0 := zero_pow hk.ne'
    have h1 : ∑ r ∈ Finset.univ.erase (0 : ZMod p), r ^ ((p - 1) * t) =
        ∑ _r ∈ Finset.univ.erase (0 : ZMod p), (1 : ZMod p) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr0 : r ≠ 0 := Finset.ne_of_mem_erase hr
      rw [pow_mul, ZMod.pow_card_sub_one_eq_one hr0, one_pow]
    rw [← hsplit, h0, zero_add, h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    have hp1 : 1 ≤ p := hp.one_le
    have hadd : ((p - 1 : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hp1, ZMod.natCast_self]
    simpa using eq_neg_of_add_eq_zero_left hadd
  · rw [if_neg hdvd]
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
    have hgk_ne : g ^ k ≠ 1 := by
      intro h1
      exact hdvd (hord ▸ orderOf_dvd_of_pow_eq_one h1)
    have hval_ne : ((g : ZMod p) ^ k) - 1 ≠ 0 := by
      intro h0
      apply hgk_ne
      apply Units.ext
      simpa [sub_eq_zero] using h0
    let S : ZMod p := ∑ r : ZMod p, r ^ k
    have hmul : (g : ZMod p) ^ k * S = S := by
      dsimp only [S]
      rw [Finset.mul_sum]
      have hrewrite : ∑ r : ZMod p, (g : ZMod p) ^ k * r ^ k =
          ∑ r : ZMod p, ((g : ZMod p) * r) ^ k :=
        Finset.sum_congr rfl fun r _ => (mul_pow (g : ZMod p) r k).symm
      rw [hrewrite]
      exact Equiv.sum_comp (Units.mulLeft g) (fun r : ZMod p => r ^ k)
    have hzero : ((g : ZMod p) ^ k - 1) * S = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left hval_ne

lemma sum_Ico_block_zmod {p k : ℕ} [NeZero p] (hp : 0 < p) (a : ℕ) :
    ∑ i ∈ Finset.Ico a (a + p), (i : ZMod p) ^ k = ∑ r : ZMod p, r ^ k := by
  refine Finset.sum_bij (fun i _ => (i : ZMod p)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj hij
    simp only [Finset.mem_Ico] at hi hj
    have hmod : i % p = j % p := (ZMod.natCast_eq_natCast_iff' i j p).mp hij
    have hdi := Nat.div_add_mod i p
    have hdj := Nat.div_add_mod j p
    have hq_eq : i / p = j / p := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : p * (i / p) + p ≤ p * (j / p) := by
          have : i / p + 1 ≤ j / p := hlt
          nlinarith
        omega
      · have : p * (j / p) + p ≤ p * (i / p) := by
          have : j / p + 1 ≤ i / p := hgt
          nlinarith
        omega
    rw [← hdi, ← hdj, hq_eq, hmod]
  · intro z _
    let d : ℕ := (z.val + p - a % p) % p
    have hd : d < p := Nat.mod_lt _ hp
    refine ⟨a + d, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    have hmod : (a + d) % p = z.val := by
      have hzlt : z.val < p := z.val_lt
      have ham : a % p < p := Nat.mod_lt a hp
      have h2 : a % p + (z.val + p - a % p) = z.val + p := by omega
      dsimp only [d]
      rw [Nat.add_mod_mod, ← Nat.mod_add_mod, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hzlt]
    have hcast : ((a + d : ℕ) : ZMod p) = ((z.val : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' (a + d) z.val p).mpr (by rw [hmod, Nat.mod_eq_of_lt z.val_lt])
    simpa [ZMod.natCast_zmod_val] using hcast

lemma powerSum_zmod_mul_add_one {p k : ℕ} [NeZero p] (hp : 0 < p) (q : ℕ) :
    ((powerSum k (q * p + 1) : ℕ) : ZMod p) = (q : ZMod p) * ∑ r : ZMod p, r ^ k := by
  induction q with
  | zero => simp [powerSum]
  | succ q ih =>
    have hsplit : Finset.Ico 1 ((q + 1) * p + 1) =
        Finset.Ico 1 (q * p + 1) ∪ Finset.Ico (q * p + 1) (q * p + 1 + p) := by
      have h1 : 1 ≤ q * p + 1 := by omega
      have h2 : q * p + 1 ≤ (q + 1) * p + 1 := by nlinarith
      rw [show (q + 1) * p + 1 = q * p + 1 + p by ring] at h2 ⊢
      exact (Finset.Ico_union_Ico_eq_Ico h1 h2).symm
    have hdisj : Disjoint (Finset.Ico 1 (q * p + 1)) (Finset.Ico (q * p + 1) (q * p + 1 + p)) :=
      Finset.Ico_disjoint_Ico_consecutive 1 (q * p + 1) (q * p + 1 + p)
    simp only [powerSum, hsplit, Finset.sum_union hdisj, Nat.cast_add, Nat.cast_sum, Nat.cast_pow]
    have ih' : ∑ x ∈ Finset.Ico 1 (q * p + 1), (x : ZMod p) ^ k =
        (q : ZMod p) * ∑ r : ZMod p, r ^ k := by
      simpa [powerSum, Nat.cast_sum, Nat.cast_pow] using ih
    rw [ih', sum_Ico_block_zmod hp (q * p + 1)]
    push_cast
    ring

lemma moser_sub_one_congruences {k m : ℕ} (hk : 0 < k) (hm : 2 ≤ m)
    (heq : powerSum k m = m ^ k) :
    (∀ p : ℕ, p.Prime → p ∣ m - 1 → (p - 1) ∣ k ∧ p ∣ (m - 1) / p + 1) ∧
      Squarefree (m - 1) := by
  have hcong : ∀ p : ℕ, p.Prime → p ∣ m - 1 → (p - 1) ∣ k ∧ p ∣ (m - 1) / p + 1 := by
    intro p hp hdvd
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    let q : ℕ := (m - 1) / p
    have hmq : m = q * p + 1 := by
      have h1 : q * p = m - 1 := by rw [mul_comm]; exact Nat.mul_div_cancel' hdvd
      omega
    have hlhs : ((powerSum k m : ℕ) : ZMod p) = (q : ZMod p) * ∑ r : ZMod p, r ^ k := by
      rw [hmq]
      exact powerSum_zmod_mul_add_one hp.pos q
    have hrhs : ((m ^ k : ℕ) : ZMod p) = 1 := by
      rw [hmq, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
        Nat.cast_one, one_pow]
    have hzeq : (q : ZMod p) * ∑ r : ZMod p, r ^ k = 1 := by
      rw [← hlhs, heq, hrhs]
    rw [zmod_sum_pow hp hk] at hzeq
    by_cases hpk : (p - 1) ∣ k
    · rw [if_pos hpk] at hzeq
      have hq1 : ((q + 1 : ℕ) : ZMod p) = 0 := by
        push_cast
        linear_combination -hzeq
      exact ⟨hpk, (ZMod.natCast_eq_zero_iff (q + 1) p).mp hq1⟩
    · rw [if_neg hpk, mul_zero] at hzeq
      exact (zero_ne_one hzeq).elim
  refine ⟨hcong, ?_⟩
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hd1 : p ∣ m - 1 := dvd_trans (dvd_mul_right p p) hpp
  have h2 := (hcong p hp hd1).2
  have hpq : p ∣ (m - 1) / p := by
    obtain ⟨c, hc⟩ := hpp
    refine ⟨c, ?_⟩
    rw [hc, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
  have hp1 : p ∣ 1 := (Nat.dvd_add_right hpq).mp h2
  exact hp.not_dvd_one hp1

lemma moser_add_one_congruences {k m : ℕ} (hk : 0 < k) (heven : Even k) (hm : 1 ≤ m)
    (heq : powerSum k m = m ^ k) :
    ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ m + 1 → (p - 1) ∣ k ∧ p ∣ (m + 1) / p + 2 := by
  intro p hp hp2 hdvd
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let q : ℕ := (m + 1) / p
  have hmq : m + 1 = q * p := by
    have h1 : q * p = m + 1 := by rw [mul_comm]; exact Nat.mul_div_cancel' hdvd
    omega
  have hsucc : powerSum k (m + 1) = 2 * m ^ k := by
    rw [powerSum_succ k m hm, heq]; ring
  have hps_eq : ((powerSum k (m + 1) : ℕ) : ZMod p) =
      ((powerSum k (q * p + 1) : ℕ) : ZMod p) := by
    have h1 : powerSum k (q * p + 1) = powerSum k (q * p) + (q * p) ^ k :=
      powerSum_succ k (q * p) (by omega)
    rw [hmq, h1, Nat.cast_add, Nat.cast_pow, Nat.cast_mul, ZMod.natCast_self, mul_zero,
      zero_pow hk.ne', add_zero]
  have hlhs : ((powerSum k (m + 1) : ℕ) : ZMod p) = (q : ZMod p) * ∑ r : ZMod p, r ^ k := by
    rw [hps_eq]
    exact powerSum_zmod_mul_add_one hp.pos q
  have hm_neg : (m : ZMod p) = -1 := by
    have hadd : (m : ZMod p) + 1 = 0 := by
      rw [← Nat.cast_one, ← Nat.cast_add, hmq, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    exact eq_neg_of_add_eq_zero_left hadd
  have hrhs : ((2 * m ^ k : ℕ) : ZMod p) = 2 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, hm_neg, Even.neg_pow heven, one_pow, mul_one]
  have hzeq : (q : ZMod p) * ∑ r : ZMod p, r ^ k = 2 := by
    rw [← hlhs, hsucc, hrhs]
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) h2dvd
    have := hp.two_le
    omega
  rw [zmod_sum_pow hp hk] at hzeq
  by_cases hpk : (p - 1) ∣ k
  · rw [if_pos hpk] at hzeq
    have hq2 : ((q + 2 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination -hzeq
    exact ⟨hpk, (ZMod.natCast_eq_zero_iff (q + 2) p).mp hq2⟩
  · rw [if_neg hpk, mul_zero] at hzeq
    exact (h2ne0 hzeq.symm).elim

theorem main : H1 → H2 → H3 → type_of% @ErdosMoser.erdos_moser_conjecture := by
  intro h1 h2 h3 k m hk hm heq
  rcases Nat.even_or_odd k with heven | hodd
  · exfalso
    by_cases hk2 : k = 2
    · subst hk2; exact ne_two_of_sol hm heq
    · have hk4 : 4 ≤ k := by
        obtain ⟨t, rfl⟩ := heven
        omega
      obtain ⟨hmod16, hm16⟩ := mod_sixteen_of_sol heven hk4 hm heq
      obtain ⟨hsub, hsqf⟩ := moser_sub_one_congruences hk (by omega) heq
      have hadd := moser_add_one_congruences hk heven hm heq
      by_cases hpf : (m % 16 = 0 ∧ (m - 1).primeFactors.card ≤ 8) ∨
          (m % 16 = 3 ∧ (m - 1).primeFactors.card ≤ 3)
      · exact h1 k m heven hk4 hm16 hmod16 hsqf hsub hpf heq
      · by_cases hksmall : k = 4 ∨ k = 6 ∨ k = 8
        · exact h2 k m heven hk4 hm16 hmod16 hksmall heq
        · have hk10 : 10 ≤ k := by
            obtain ⟨t, rfl⟩ := heven
            omega
          have hpf0 : m % 16 = 0 → 9 ≤ (m - 1).primeFactors.card := by
            intro h0; by_contra hlt; exact hpf (Or.inl ⟨h0, by omega⟩)
          have hpf3 : m % 16 = 3 → 4 ≤ (m - 1).primeFactors.card := by
            intro h3m; by_contra hlt; exact hpf (Or.inr ⟨h3m, by omega⟩)
          exact h3 k m heven hk10 hm16 hmod16 hsqf hsub hadd hpf0 hpf3 heq
  · exact odd_exponent_sol hk hm hodd heq

end OMA.R_ErdosMoser_erdos_moser_conjecture_R3
