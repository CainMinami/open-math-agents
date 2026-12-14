import FormalConjectures.ErdosProblems.«913»

/-!
# Coprime-Exponent Parametrization and Schinzel-Type Reduction for Erdős Problem 913

Erdős Problem 913 asks whether there are infinitely many `n : ℕ` for which all prime exponents
in the factorization of `n * (n + 1)` are pairwise distinct.

Because `Nat.Coprime n (n + 1)`, the prime factorizations of `n` and `n + 1` have disjoint
supports. We prove unconditionally:
1. `injOn_factorization_mul_of_coprime`: if `Nat.Coprime u v` (`u, v ≠ 0`), `u.factorization`
   is injective on `u.primeFactors`, `v.factorization` is injective on `v.primeFactors`, and
   their exponent images are disjoint, then `(u * v).factorization` is injective on
   `(u * v).primeFactors`.
2. `primeFactors_two_pow_mul_prime_pow` and `factorization_two_pow_mul_prime_pow`: for any
   odd prime `p` and exponents `a, b ≥ 1`, `2 ^ a * p ^ b` has prime factor set `{2, p}` with
   exact exponents `a` and `b`.
3. `mem_erdos913_of_two_pow_mul_prime_pow`: whenever `2 ≤ a`, `2 ≤ b`, `a ≠ b`, `p` is an odd
   prime, and `2 ^ a * p ^ b + 1` is prime, the integer `n = 2 ^ a * p ^ b` satisfies
   `Set.InjOn (n * (n + 1)).factorization (n * (n + 1)).primeFactors` (with distinct exponents
   `a`, `b`, and `1`).
4. `inj_two_pow_mul_pow`: the map `p ↦ 2 ^ a * p ^ b` is strictly monotone (hence injective)
   when `1 ≤ b`.

This reduces `Erdos913.erdos_913` cleanly to two independent number-theoretic statements:
* `H1`: existence of distinct exponents `a, b ≥ 2` for which `2^a X^b + 1 ∈ ℤ[X]` is
  irreducible and the pair `(X, 2^a X^b + 1)` is locally admissible at every prime `r`
  (provable, e.g., for `a = 2, b = 3`, where `4 X^3 + 1` is irreducible and unobstructed).
* `H2`: Schinzel's Hypothesis H for every such irreducible, locally admissible pair
  `(X, 2^a X^b + 1)` produces infinitely many primes `p` with `2^a * p^b + 1` prime.
-/

namespace OMA.R_Erdos913_erdos_913_R2

open Nat Polynomial Set

/-- Existence of an irreducible, locally admissible exponent pair `(a, b)` with `a, b ≥ 2` and
`a ≠ b` for the prime-value pair `(X, 2^a X^b + 1)`. -/
def H1 : Prop :=
  ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a ≠ b ∧
    Irreducible (Polynomial.C ((2 ^ a : ℕ) : ℤ) * Polynomial.X ^ b + 1) ∧
    ∀ r : ℕ, r.Prime → ∃ x : ℕ, ¬ r ∣ x ∧ ¬ r ∣ (2 ^ a * x ^ b + 1)

/-- Schinzel's Hypothesis H for irreducible, locally admissible pairs `(X, 2^a X^b + 1)`:
there are infinitely many primes `p` such that `2^a * p^b + 1` is also prime. -/
def H2 : Prop :=
  ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → a ≠ b →
    Irreducible (Polynomial.C ((2 ^ a : ℕ) : ℤ) * Polynomial.X ^ b + 1) →
    (∀ r : ℕ, r.Prime → ∃ x : ℕ, ¬ r ∣ x ∧ ¬ r ∣ (2 ^ a * x ^ b + 1)) →
    Set.Infinite { p : ℕ | p.Prime ∧ (2 ^ a * p ^ b + 1).Prime }

lemma injOn_factorization_mul_of_coprime {u v : ℕ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hcop : Nat.Coprime u v)
    (hinj_u : Set.InjOn u.factorization u.primeFactors)
    (hinj_v : Set.InjOn v.factorization v.primeFactors)
    (hdisj_exp : ∀ p ∈ u.primeFactors, ∀ q ∈ v.primeFactors,
      u.factorization p ≠ v.factorization q) :
    Set.InjOn (u * v).factorization (u * v).primeFactors := by
  have hdisj_pf : Disjoint u.primeFactors v.primeFactors := hcop.disjoint_primeFactors
  have hfac_u : ∀ p ∈ u.primeFactors, (u * v).factorization p = u.factorization p := by
    intro p hp
    rw [Nat.factorization_mul hu hv, Finsupp.add_apply]
    have hpv : p ∉ v.primeFactors := Finset.disjoint_left.mp hdisj_pf hp
    have hzero : v.factorization p = 0 := by
      rw [← Nat.support_factorization] at hpv
      exact Finsupp.notMem_support_iff.mp hpv
    omega
  have hfac_v : ∀ q ∈ v.primeFactors, (u * v).factorization q = v.factorization q := by
    intro q hq
    rw [Nat.factorization_mul hu hv, Finsupp.add_apply]
    have hqu : q ∉ u.primeFactors := Finset.disjoint_right.mp hdisj_pf hq
    have hzero : u.factorization q = 0 := by
      rw [← Nat.support_factorization] at hqu
      exact Finsupp.notMem_support_iff.mp hqu
    omega
  intro p hp q hq heq
  rw [Finset.mem_coe, Nat.primeFactors_mul hu hv, Finset.mem_union] at hp hq
  rcases hp with hpu | hpv <;> rcases hq with hqu | hqv
  · rw [hfac_u p hpu, hfac_u q hqu] at heq
    exact hinj_u hpu hqu heq
  · rw [hfac_u p hpu, hfac_v q hqv] at heq
    exact False.elim (hdisj_exp p hpu q hqv heq)
  · rw [hfac_v p hpv, hfac_u q hqu] at heq
    exact False.elim (hdisj_exp q hqu p hpv heq.symm)
  · rw [hfac_v p hpv, hfac_v q hqv] at heq
    exact hinj_v hpv hqv heq

lemma primeFactors_two_pow_mul_prime_pow {a b p : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : p.Prime) :
    (2 ^ a * p ^ b).primeFactors = {2, p} := by
  have h2a : 2 ^ a ≠ 0 := by positivity
  have hpb : p ^ b ≠ 0 := pow_ne_zero b hp.ne_zero
  rw [Nat.primeFactors_mul h2a hpb, Nat.primeFactors_pow 2 (by omega),
    Nat.primeFactors_pow p (by omega), Nat.Prime.primeFactors Nat.prime_two,
    Nat.Prime.primeFactors hp]
  ext x
  simp

lemma factorization_two_pow_mul_prime_pow_left {a b p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) :
    (2 ^ a * p ^ b).factorization 2 = a := by
  have h2a : 2 ^ a ≠ 0 := by positivity
  have hpb : p ^ b ≠ 0 := pow_ne_zero b hp.ne_zero
  rw [Nat.factorization_mul h2a hpb, Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow hp,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne hp2.symm]
  omega

lemma factorization_two_pow_mul_prime_pow_right {a b p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) :
    (2 ^ a * p ^ b).factorization p = b := by
  have h2a : 2 ^ a ≠ 0 := by positivity
  have hpb : p ^ b ≠ 0 := pow_ne_zero b hp.ne_zero
  rw [Nat.factorization_mul h2a hpb, Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow hp,
    Finsupp.single_eq_of_ne hp2, Finsupp.single_eq_same]
  omega

lemma mem_erdos913_of_two_pow_mul_prime_pow {a b p : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a ≠ b)
    (hp : p.Prime) (hp2 : p ≠ 2) (hq : (2 ^ a * p ^ b + 1).Prime) :
    Set.InjOn ((2 ^ a * p ^ b) * (2 ^ a * p ^ b + 1)).factorization
      ((2 ^ a * p ^ b) * (2 ^ a * p ^ b + 1)).primeFactors := by
  set u : ℕ := 2 ^ a * p ^ b
  have hu : u ≠ 0 := by
    have : 0 < p := hp.pos
    positivity
  have hv : u + 1 ≠ 0 := Nat.succ_ne_zero u
  have hpf_u : u.primeFactors = {2, p} :=
    primeFactors_two_pow_mul_prime_pow (by omega) (by omega) hp
  have hpf_v : (u + 1).primeFactors = {u + 1} := Nat.Prime.primeFactors hq
  have hfu2 : u.factorization 2 = a := factorization_two_pow_mul_prime_pow_left hp hp2
  have hfup : u.factorization p = b := factorization_two_pow_mul_prime_pow_right hp hp2
  have hfv : (u + 1).factorization (u + 1) = 1 := by
    rw [Nat.Prime.factorization hq, Finsupp.single_eq_same]
  refine injOn_factorization_mul_of_coprime hu hv (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right u)) ?_ ?_ ?_
  · intro x hx y hy hxy
    rw [Finset.mem_coe, hpf_u, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · rw [hfu2, hfup] at hxy; exact False.elim (hab hxy)
    · rw [hfu2, hfup] at hxy; exact False.elim (hab hxy.symm)
    · rfl
  · intro x hx y hy _
    rw [Finset.mem_coe, hpf_v, Finset.mem_singleton] at hx hy
    rw [hx, hy]
  · intro x hx y hy
    rw [hpf_u, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [hpf_v, Finset.mem_singleton] at hy
    subst hy
    rw [hfv]
    rcases hx with rfl | rfl
    · rw [hfu2]; omega
    · rw [hfup]; omega

lemma strictMono_two_pow_mul_pow {a b : ℕ} (hb : 1 ≤ b) :
    StrictMono (fun p : ℕ => 2 ^ a * p ^ b) := by
  intro x y hxy
  have h2a : 0 < 2 ^ a := by positivity
  have hpow : x ^ b < y ^ b := Nat.pow_lt_pow_left hxy (by omega)
  exact Nat.mul_lt_mul_of_pos_left hpow h2a

theorem main : H1 → H2 → type_of% @Erdos913.erdos_913 := by
  intro h1 h2
  obtain ⟨a, b, ha, hb, hab, hirr, hadm⟩ := h1
  have hinf : Set.Infinite { p : ℕ | p.Prime ∧ (2 ^ a * p ^ b + 1).Prime } :=
    h2 a b ha hb hab hirr hadm
  have hinf_odd : Set.Infinite ({ p : ℕ | p.Prime ∧ (2 ^ a * p ^ b + 1).Prime } \ {2}) :=
    hinf.sdiff (Set.finite_singleton 2)
  have hinj : Function.Injective (fun p : ℕ => 2 ^ a * p ^ b) :=
    (strictMono_two_pow_mul_pow (by omega)).injective
  refine (hinf_odd.image (hinj.injOn)).mono ?_
  rintro n ⟨p, ⟨⟨hp, hq⟩, hp2⟩, rfl⟩
  exact mem_erdos913_of_two_pow_mul_prime_pow ha hb hab hp (Set.notMem_singleton_iff.mp hp2) hq

end OMA.R_Erdos913_erdos_913_R2
