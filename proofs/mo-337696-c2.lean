import OMAStatements.S_mo_337696_c2

-- Problem: mo-337696-c2
-- Upstream: open-math-agents statements/mo-337696-c2.lean (declaration OMA.S_mo_337696_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Proof:
Let `m = σ(n) - 2 ≥ 1`. For any prime `p ∣ n`, periodicity modulo `p` gives
`(∑_{k=1}^{n-1} k^m : ZMod p) = (n / p : ZMod p) * ∑_{x : ZMod p} x^m`, and the prime power sum
`∑_{x : ZMod p} x^m` is `-1` if `p - 1 ∣ m` and `0` otherwise (via a generator of `(ZMod p)ˣ`).
Hence `CondC n` implies `p - 1 ∣ m` and `p ∣ n / p - 1` for every prime `p ∣ n`, which also forces
`Squarefree n` since `p^2 ∣ n` would give `p ∣ 1`. Conversely, if `Squarefree n` and both conditions
hold for every prime `p ∣ n`, then every prime factor of `n` divides `(∑ k^m) + 1`, so their
coprime product `n` does as well.
-/

namespace OMA.P1

open OMA.S_mo_337696_c2

private lemma sigma_ge_three {n : ℕ} (hn : 1 < n) : 3 ≤ ArithmeticFunction.sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
  have hn_mem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have hne : (1 : ℕ) ≠ n := by omega
  have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hle := Finset.sum_le_sum_of_subset (f := fun x => x ^ 1) hsub
  rw [Finset.sum_pair hne] at hle
  simp only [pow_one] at hle ⊢
  omega

private lemma sum_pow_zmod_prime (p m : ℕ) [Fact p.Prime] (hm : 0 < m) :
    (∑ x : ZMod p, x ^ m) = if p - 1 ∣ m then (-1 : ZMod p) else 0 := by
  have hp : p.Prime := Fact.out
  by_cases hdvd : p - 1 ∣ m
  · rw [if_pos hdvd]
    have hterm : ∀ x : ZMod p, x ^ m = if x = 0 then 0 else 1 := by
      intro x
      by_cases hx : x = 0
      · rw [if_pos hx, hx, zero_pow (by omega)]
      · rw [if_neg hx]
        obtain ⟨q, rfl⟩ := hdvd
        rw [pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter (fun x : ZMod p => ¬ x = 0)).card = p - 1 := by
      have h1 : Finset.univ.filter (fun x : ZMod p => ¬ x = 0) = Finset.univ.erase (0 : ZMod p) := by
        ext x; simp
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card p]
    rw [hcard, Nat.cast_sub hp.one_lt.le, ZMod.natCast_self, Nat.cast_one, zero_sub]
  · rw [if_neg hdvd]
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units p]
    have hgm_ne : (g : ZMod p) ^ m ≠ 1 := by
      intro heq
      have hu : g ^ m = 1 := by
        apply Units.ext
        simpa using heq
      have hdiv : orderOf g ∣ m := orderOf_dvd_of_pow_eq_one hu
      rw [hord] at hdiv
      exact hdvd hdiv
    have hshift : (g : ZMod p) ^ m * (∑ x : ZMod p, x ^ m) = ∑ x : ZMod p, x ^ m := by
      rw [Finset.mul_sum]
      have hmul : ∀ x : ZMod p, (g : ZMod p) ^ m * x ^ m = ((g : ZMod p) * x) ^ m := fun x =>
        (mul_pow _ _ _).symm
      simp_rw [hmul]
      exact Fintype.sum_equiv (Units.mulLeft g) _ _ fun _ => rfl
    have hzero : ((g : ZMod p) ^ m - 1) * (∑ x : ZMod p, x ^ m) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    have hne0 : (g : ZMod p) ^ m - 1 ≠ 0 := sub_ne_zero.mpr hgm_ne
    exact (mul_eq_zero.mp hzero).resolve_left hne0

private lemma sum_range_zmod (p m : ℕ) [NeZero p] :
    ∑ x ∈ Finset.range p, (x : ZMod p) ^ m = ∑ x : ZMod p, x ^ m := by
  refine Finset.sum_bij (fun x _ => (x : ZMod p)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb hab
    rw [Finset.mem_range] at ha hb
    have hval := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
  · intro x _
    exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩

private lemma sum_ico_cast_zmod {n p m : ℕ} [Fact p.Prime] (hpn : p ∣ n) (hm : 0 < m) :
    ((∑ k ∈ Finset.Ico 1 n, (k : ℤ) ^ m : ℤ) : ZMod p) =
      ((n / p : ℕ) : ZMod p) * ∑ x : ZMod p, x ^ m := by
  rw [show ((∑ k ∈ Finset.Ico 1 n, (k : ℤ) ^ m : ℤ) : ZMod p) =
      ∑ k ∈ Finset.range n, (k : ZMod p) ^ m by
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    · have h0' : (∑ k ∈ Finset.range n, (k : ℤ) ^ m) = ∑ k ∈ Finset.Ico 1 n, (k : ℤ) ^ m := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn0]
        simp [zero_pow (by omega : m ≠ 0)]
      rw [← h0']
      push_cast
      rfl]
  have hn_eq : n = (n / p) * p := (Nat.div_mul_cancel hpn).symm
  set q := n / p
  have hrange : ∑ k ∈ Finset.range (q * p), (k : ZMod p) ^ m = (q : ZMod p) * ∑ x : ZMod p, x ^ m := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih]
      have hblock : ∑ x ∈ Finset.range p, (((q * p + x : ℕ) : ZMod p) ^ m) = ∑ x : ZMod p, x ^ m := by
        have hper : ∀ x ∈ Finset.range p, (((q * p + x : ℕ) : ZMod p) ^ m) = (x : ZMod p) ^ m := by
          intro x _
          push_cast
          rw [ZMod.natCast_self, mul_zero, zero_add]
        rw [Finset.sum_congr rfl hper, sum_range_zmod]
      rw [hblock]
      push_cast
      ring
  conv_lhs => rw [hn_eq]
  exact hrange

private lemma prod_primeFactors_of_squarefree {n : ℕ} (hn : Squarefree n) :
    ∏ p ∈ n.primeFactors, p = n := by
  have hn0 : n ≠ 0 := hn.ne_zero
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have h1 : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (by
    rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hp)
  have h2 : n.factorization p ≤ 1 := by
    by_contra hgt
    have hsq : p * p ∣ n := by
      have : p ^ 2 ∣ n := (hprime.pow_dvd_iff_le_factorization hn0).mpr (by omega)
      simpa [sq] using this
    exact hprime.ne_one (Nat.isUnit_iff.mp (hn p hsq))
  have heq : n.factorization p = 1 := by omega
  rw [heq, pow_one]

theorem sol_aux : ∀ n : ℕ, 1 < n →
    (CondC n ↔ Squarefree n ∧
      ∀ p : ℕ, p.Prime → p ∣ n → (p - 1 ∣ ArithmeticFunction.sigma 1 n - 2 ∧ p ∣ n / p - 1)) := by
  intro n hn
  set m := ArithmeticFunction.sigma 1 n - 2
  have hm : 0 < m := by
    have h3 := sigma_ge_three hn
    omega
  constructor
  · intro hC
    have hcond : ∀ p : ℕ, p.Prime → p ∣ n → p - 1 ∣ m ∧ p ∣ n / p - 1 := by
      intro p hp hpn
      have : Fact p.Prime := ⟨hp⟩
      have hmod_n : ((∑ k ∈ Finset.Ico 1 n, (k : ℤ) ^ m : ℤ) : ZMod n) = -1 := by
        have hC' : (∑ k ∈ Finset.Ico 1 n, (k : ℤ) ^ m) ≡ -1 [ZMOD n] := hC
        rw [← ZMod.intCast_eq_intCast_iff] at hC'
        simpa using hC'
      have hmod_p : ((∑ k ∈ Finset.Ico 1 n, (k : ℤ) ^ m : ℤ) : ZMod p) = -1 := by
        have h := congrArg (ZMod.castHom hpn (ZMod p)) hmod_n
        simpa only [map_intCast, map_neg, map_one] using h
      rw [sum_ico_cast_zmod hpn hm, sum_pow_zmod_prime p m hm] at hmod_p
      by_cases hdvd : p - 1 ∣ m
      · rw [if_pos hdvd] at hmod_p
        have hq1 : ((n / p : ℕ) : ZMod p) = 1 := by
          have : -((n / p : ℕ) : ZMod p) = -1 := by simpa using hmod_p
          exact neg_inj.mp this
        have hq_pos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos
        have hsub0 : (((n / p - 1 : ℕ) : ℕ) : ZMod p) = 0 := by
          rw [Nat.cast_sub hq_pos, hq1, Nat.cast_one, sub_self]
        exact ⟨hdvd, (ZMod.natCast_eq_zero_iff (n / p - 1) p).mp hsub0⟩
      · rw [if_neg hdvd, mul_zero] at hmod_p
        have h10 : (1 : ZMod p) = 0 := by linear_combination hmod_p
        exact False.elim (one_ne_zero h10)
    refine ⟨?_, hcond⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hsq
    have hpn : p ∣ n := dvd_trans (dvd_mul_right p p) hsq
    have hpdvd1 : p ∣ n / p - 1 := (hcond p hp hpn).2
    have hpdvd2 : p ∣ n / p := by
      obtain ⟨c, hc⟩ := hsq
      have : n / p = p * c := by
        rw [hc, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
      exact ⟨c, this⟩
    have hq_pos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos
    have h1 : p ∣ 1 := by
      have hsub := Nat.dvd_sub hpdvd2 hpdvd1
      rwa [Nat.sub_sub_self hq_pos] at hsub
    exact hp.not_dvd_one h1
  · rintro ⟨hsq, hcond⟩
    unfold CondC
    rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
    rw [sub_neg_eq_add]
    rw [Int.emod_eq_zero_of_dvd]
    set S : ℤ := (∑ k ∈ Finset.Ico 1 n, (k : ℤ) ^ m) + 1
    have hprod : (n : ℤ) = ∏ p ∈ n.primeFactors, (p : ℤ) := by
      rw [← Nat.cast_prod, prod_primeFactors_of_squarefree hsq]
    rw [hprod]
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro p hp q hq hpq
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hq' := Nat.prime_of_mem_primeFactors hq
      exact Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp' hq').mpr hpq)
    · intro p hp_mem
      have hp := Nat.prime_of_mem_primeFactors hp_mem
      have hpn := Nat.dvd_of_mem_primeFactors hp_mem
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨hdvd_m, hdvd_q⟩ := hcond p hp hpn
      have hq_pos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos
      have hq1 : ((n / p : ℕ) : ZMod p) = 1 := by
        have h0 : (((n / p - 1 : ℕ) : ℕ) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff (n / p - 1) p).mpr hdvd_q
        rw [Nat.cast_sub hq_pos, Nat.cast_one, sub_eq_zero] at h0
        exact h0
      have hmod_p : (S : ZMod p) = 0 := by
        dsimp [S]
        rw [Int.cast_add, Int.cast_one, sum_ico_cast_zmod hpn hm, sum_pow_zmod_prime p m hm,
          if_pos hdvd_m, hq1]
        ring
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd S p).mp hmod_p

end OMA.P1

theorem OMA.solution : type_of% @OMA.S_mo_337696_c2.main := OMA.P1.sol_aux
