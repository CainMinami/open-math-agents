import OMAReductions.R_oeis_a252503_R1
import Mathlib

/-!
# A252503 on even indices: growth of the least survivor of an order sieve

At a fixed cutoff the sieve never exhausts the prime inputs. A prime
value exists precisely when the least surviving input is small enough
just before some strict increase. Apart from the single value at 2, this size test uses
only the totient. The proof includes the exceptional moduli dividing n.
-/

-- Credit: @kumagi
-- Source: https://oeis.org/A252503
namespace OMA.R_oeis_a252503_R1_H1_R1
open Polynomial

/-- The least surviving prime exists at every finite cutoff. -/
def H1 : Prop := ∀ n : ℕ, n % 2 = 0 → 0 < n → (∀ k : ℕ, n ≠ 2^k) →
    ∃ P : ℕ → ℕ, ∀ B : ℕ, IsLeast
      {p : ℕ | p.Prime ∧ ∀ q : ℕ, q.Prime → q ≤ B →
      n / q ^ n.factorization q ∣ q - 1 →
      orderOf (p : ZMod q) ≠ n / q ^ n.factorization q} (P B)

/-- A quantitative upper bound just before one strict increase.
Only the exceptional input 2 needs a cyclotomic evaluation. -/
def H2 : Prop := ∀ n : ℕ, n % 2 = 0 → 0 < n → (∀ k : ℕ, n ≠ 2^k) →
    ∀ P : ℕ → ℕ, (∀ B : ℕ, IsLeast
      {p : ℕ | p.Prime ∧ ∀ q : ℕ, q.Prime → q ≤ B →
      n / q ^ n.factorization q ∣ q - 1 →
      orderOf (p : ZMod q) ≠ n / q ^ n.factorization q} (P B)) →
    ∃ r : ℕ, P (r-1) < P r ∧
      (if P (r-1) = 2 then ((cyclotomic n ℤ).eval 2).natAbs
       else (P (r-1) + 1)^n.totient) < r^2

/-- All prime factors, including primes of bad reduction. -/
lemma factor_iff {n p q : ℕ} (hn : 0 < n) (hq : q.Prime) :
    q ∣ ((cyclotomic n ℤ).eval (p : ℤ)).natAbs ↔
    orderOf (p : ZMod q) = n / q ^ n.factorization q := by
  have : Fact q.Prime := ⟨hq⟩
  let m := n / q ^ n.factorization q
  have : NeZero (m : ZMod q) := NeZero.of_not_dvd _ (Nat.not_dvd_ordCompl hq hn.ne')
  have hm : q ^ n.factorization q * m = n := Nat.ordProj_mul_ordCompl_eq_self n q
  have hr : (cyclotomic n (ZMod q)).IsRoot (p : ZMod q) ↔ IsPrimitiveRoot (p : ZMod q) m := by
    simpa only [hm] using
      (isRoot_cyclotomic_prime_pow_mul_iff_of_charP
        (p := q) (k := n.factorization q) (m := m) (μ := (p : ZMod q)))
  have cast := cyclotomic.eval_apply (p : ℤ) n (Int.castRingHom (ZMod q))
  simp only [Int.coe_castRingHom, Int.cast_natCast] at cast
  rw [IsRoot.def, cast, ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.dvd_natAbs] at hr
  rw [Int.natCast_dvd_natCast] at hr
  rw [hr]
  constructor
  · exact fun h => h.eq_orderOf.symm
  · intro h
    change orderOf (p : ZMod q) = m at h
    rw [← h]
    exact IsPrimitiveRoot.orderOf _

lemma eligible {n p q : ℕ} (hn : 0 < n) (hq : q.Prime)
    (h : q ∣ ((cyclotomic n ℤ).eval (p : ℤ)).natAbs) :
    n / q ^ n.factorization q ∣ q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have e := (factor_iff hn hq).mp h
  have nz : (p : ZMod q) ≠ 0 := by
    intro z
    rw [z, orderOf_zero] at e
    exact (Nat.ordCompl_pos q hn.ne').ne e
  rw [← e]
  exact ZMod.orderOf_dvd_card_sub_one nz

theorem sieve {n p B : ℕ} (hn : 0 < n) :
    (∀ q : ℕ, q.Prime → q ≤ B → n / q ^ n.factorization q ∣ q - 1 →
      orderOf (p : ZMod q) ≠ n / q ^ n.factorization q) ↔
    ∀ q : ℕ, q.Prime → q ≤ B → ¬q ∣ ((cyclotomic n ℤ).eval (p : ℤ)).natAbs := by
  constructor
  · exact fun h q hq le dv => h q hq le (eligible hn hq dv) ((factor_iff hn hq).mp dv)
  · exact fun h q hq le _ eq => h q hq le ((factor_iff hn hq).mpr eq)

lemma mixed {n : ℕ} (he : n % 2 = 0) (ht : ∀ k : ℕ, n ≠ 2^k)
    {q : ℕ} (hq : q.Prime) (k : ℕ) : q^k ≠ n := by
  intro h
  have dv : 2 ∣ n := Nat.dvd_of_mod_eq_zero he
  rw [← h] at dv
  have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp
    (Nat.prime_two.dvd_of_dvd_pow dv)
  exact ht k (by rwa [eq, eq_comm])

/-- No fixed finite set of moduli covers the primes. -/
theorem unbounded {n : ℕ} (he : n % 2 = 0)
    (ht : ∀ k : ℕ, n ≠ 2^k) (B L : ℕ) :
    ∃ p : ℕ, L < p ∧ p ∈ {p : ℕ | p.Prime ∧ ∀ q : ℕ, q.Prime → q ≤ B →
      n / q ^ n.factorization q ∣ q - 1 →
      orderOf (p : ZMod q) ≠ n / q ^ n.factorization q} := by
  obtain ⟨p, hp, lt, mod⟩ := Nat.exists_prime_gt_modEq_one L (Nat.factorial_pos B).ne'
  refine ⟨p, lt, hp, ?_⟩
  intro q hq le _ eq
  have : Fact q.Prime := ⟨hq⟩
  have c : (p : ZMod q) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff p 1 q).mpr
      (mod.of_dvd (Nat.dvd_factorial hq.pos le))
  rw [c, orderOf_one] at eq
  have h := Nat.ordProj_mul_ordCompl_eq_self n q
  rw [← eq, mul_one] at h
  exact mixed he ht hq _ h

theorem least : H1 := by
  classical
  intro n he _ ht
  have h (B : ℕ) : ∃ p : ℕ, p ∈ {p : ℕ | p.Prime ∧ ∀ q : ℕ, q.Prime → q ≤ B →
      n / q ^ n.factorization q ∣ q - 1 →
      orderOf (p : ZMod q) ≠ n / q ^ n.factorization q} := by
    obtain ⟨p, _, hp⟩ := unbounded he ht B 0
    exact ⟨p, hp⟩
  exact ⟨fun B => Nat.find (h B), fun B =>
    ⟨Nat.find_spec (h B), fun _ hp => Nat.find_min' (h B) hp⟩⟩

lemma value {n p : ℕ} (hn : 1 < n) (hp : p.Prime) :
    let Q := ((cyclotomic n ℤ).eval (p : ℤ)).natAbs
    1 < Q ∧ (Q : ℤ) = (cyclotomic n ℤ).eval (p : ℤ) ∧ Q ≤ (p+1)^n.totient := by
  have one : 1 < (p : ℤ) := by exact_mod_cast hp.one_lt
  have eq := Int.natAbs_of_nonneg (cyclotomic_pos' n one).le
  refine ⟨lt_of_le_of_lt (by have := hp.two_le; omega : 1 ≤ p-1)
    (sub_one_lt_natAbs_cyclotomic_eval hn hp.ne_one), eq, ?_⟩
  have h := cyclotomic_eval_le_add_one_pow_totient
    (show 1 < (p : ℝ) by exact_mod_cast hp.one_lt) n
  have hmap := cyclotomic.eval_apply (p : ℤ) n (Int.castRingHom ℝ)
  simp only [Int.coe_castRingHom, Int.cast_natCast] at hmap
  rw [hmap, ← eq, Int.cast_natCast] at h
  exact_mod_cast h

lemma powers {k : ℕ} (lo : 0 < k) (hi : k ≤ 5) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (cyclotomic (2^k) ℤ).eval (p : ℤ) = (q : ℤ) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero lo.ne'
  refine ⟨2, 2^(2^j)+1, Nat.prime_two, ?_, ?_⟩
  · have : j ≤ 4 := by omega
    interval_cases j <;> norm_num
  · rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
    simp [Finset.sum_range_succ, add_comm]

lemma sandwiched {n p : ℕ} (hn : 1 < n) (hp : p.Prime) :
    let Q := ((cyclotomic n ℤ).eval (p : ℤ)).natAbs
    let U := if p = 2 then ((cyclotomic n ℤ).eval 2).natAbs else (p+1)^n.totient
    Q ≤ U ∧ U < Q^2 := by
  obtain ⟨big, _, up⟩ := value hn hp
  dsimp only
  split
  · rename_i h
    subst p
    norm_num at big ⊢
    nlinarith
  · rename_i h
    have h3 : 3 ≤ p := by have := hp.two_le; omega
    have a : p+1 ≤ (p-1)^2 := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h3
      rw [show 3+j-1 = 2+j by omega]
      nlinarith
    refine ⟨up, lt_of_le_of_lt (Nat.pow_le_pow_left a _) ?_⟩
    rw [← pow_mul, mul_comm, pow_mul]
    exact Nat.pow_lt_pow_left (sub_one_pow_totient_lt_natAbs_cyclotomic_eval hn hp.ne_one)
      (by decide)

/-- A successful size test makes the least survivor itself a witness. -/
theorem witness {n p r : ℕ} (hn : 1 < n) (hp : p.Prime)
    (clean : ∀ q : ℕ, q.Prime → q ≤ r-1 → n / q ^ n.factorization q ∣ q-1 →
      orderOf (p : ZMod q) ≠ n / q ^ n.factorization q)
    (small : (if p = 2 then ((cyclotomic n ℤ).eval 2).natAbs
      else (p+1)^n.totient) < r^2) :
    ∃ q : ℕ, q.Prime ∧ (cyclotomic n ℤ).eval (p : ℤ) = (q : ℤ) := by
  let Q := ((cyclotomic n ℤ).eval (p : ℤ)).natAbs
  obtain ⟨big, eq, _⟩ := value hn hp
  refine ⟨Q, ?_, eq.symm⟩
  by_contra bad
  have ub : Q < r^2 := lt_of_le_of_lt (sandwiched hn hp).1 small
  have hlt : Q.minFac < r := by
    by_contra! le
    exact ub.not_ge ((Nat.pow_le_pow_left le 2).trans
      (Nat.minFac_sq_le_self (by exact Nat.zero_lt_of_lt big) bad))
  exact (sieve (by omega : 0 < n)).mp clean _ (Nat.minFac_prime big.ne')
    (by change Q.minFac ≤ r-1; omega) (Nat.minFac_dvd Q)

theorem main : H1 → H2 → OMA.R_oeis_a252503_R1.H1 := by
  intro localSieve size n he hn allowed
  have hn' : 1 < n := by omega
  by_cases ht : ∀ k : ℕ, n ≠ 2^k
  · obtain ⟨P, hP⟩ := localSieve n he hn ht
    obtain ⟨r, _, small⟩ := size n he hn ht P hP
    obtain ⟨hp, clean⟩ := (hP (r-1)).1
    obtain ⟨q, hq, eq⟩ := witness hn' hp clean small
    exact ⟨P (r-1), q, hp, hq, eq⟩
  · push Not at ht
    obtain ⟨k, rfl⟩ := ht
    exact powers (by by_contra! h; interval_cases k; norm_num at he)
      (by by_contra! h; exact allowed k h rfl)

section
variable {n : ℕ} {P : ℕ → ℕ} (hP : ∀ B : ℕ, IsLeast
      {p : ℕ | p.Prime ∧ ∀ q : ℕ, q.Prime → q ≤ B →
      n / q ^ n.factorization q ∣ q - 1 →
      orderOf (p : ZMod q) ≠ n / q ^ n.factorization q} (P B))
include hP

theorem increasing : Monotone P := by
  intro a b le
  apply (hP a).2
  obtain ⟨hp, ok⟩ := (hP b).1
  exact ⟨hp, fun q hq lim => ok q hq (lim.trans le)⟩

/-- From any cutoff B, the least prime factor of the current value is
exactly the next cutoff at which the least surviving input changes. -/
theorem nextJump (hn : 1 < n) (B : ℕ) :
    let r := ((cyclotomic n ℤ).eval (P B : ℤ)).natAbs.minFac
    B < r ∧ P (r-1) = P B ∧ P B < P r := by
  let Q := ((cyclotomic n ℤ).eval (P B : ℤ)).natAbs
  have hn0 := Nat.zero_lt_of_lt hn
  obtain ⟨hp, ok⟩ := (hP B).1
  have hr : Q.minFac.Prime := Nat.minFac_prime (value hn hp).1.ne'
  have lt : B < Q.minFac := by
    by_contra! le
    exact (sieve hn0).mp ok _ hr le (Nat.minFac_dvd Q)
  refine ⟨lt, le_antisymm ?_ (increasing hP (show B ≤ Q.minFac-1 by omega)), ?_⟩
  · apply (hP (Q.minFac-1)).2
    refine ⟨hp, (sieve hn0).mpr ?_⟩
    intro q hq b dv
    have : Q.minFac ≤ q := Nat.minFac_le_of_dvd hq.two_le dv
    omega
  · apply lt_of_le_of_ne (increasing hP lt.le)
    intro eq
    have ok' := (sieve hn0).mp (hP Q.minFac).1.2
    rw [← eq] at ok'
    exact ok' _ hr le_rfl (Nat.minFac_dvd Q)

/-- Each strict jump identifies its modulus without any search. -/
theorem jumpFactor (hn : 1 < n) {r : ℕ} (jump : P (r-1) < P r) :
    ((cyclotomic n ℤ).eval (P (r-1) : ℤ)).natAbs.minFac = r := by
  let s := ((cyclotomic n ℤ).eval (P (r-1) : ℤ)).natAbs.minFac
  obtain ⟨lo, eq, _⟩ := nextJump hP hn (r-1)
  change r-1 < s at lo
  change P (s-1) = P (r-1) at eq
  change s = r
  by_contra ne
  have le : r ≤ s-1 := by omega
  exact jump.not_ge ((increasing hP le).trans_eq eq)

/-- Exact interpretation of the quantitative test at a jump.
The jump index itself is the prime output when the test passes. -/
theorem jumpTest (hn : 1 < n) {r : ℕ} (jump : P (r-1) < P r) :
    r.Prime ∧
    ((if P (r-1) = 2 then ((cyclotomic n ℤ).eval 2).natAbs
      else (P (r-1) + 1)^n.totient) < r^2 ↔
      (cyclotomic n ℤ).eval (P (r-1) : ℤ) = (r : ℤ)) := by
  obtain ⟨hp, clean⟩ := (hP (r-1)).1
  have hf := jumpFactor hP hn jump
  have hr := Nat.minFac_prime (value hn hp).1.ne'
  rw [hf] at hr
  refine ⟨hr, ?_, ?_⟩
  · intro small
    obtain ⟨q, hq, eq⟩ := witness hn hp clean small
    rw [eq, Int.natAbs_natCast, hq.minFac_eq] at hf
    rwa [hf] at eq
  · intro eq
    have hi := (sandwiched hn hp).2
    rwa [eq, Int.natAbs_natCast] at hi

end

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/419997
-- Extends my primitive-root count to all indices, also when q divides n.
open Finset in
theorem localCount {n q : ℕ} (hn : 0 < n) [hq : Fact q.Prime] :
    let m := n / q ^ n.factorization q
    ((univ : Finset (ZMod q)).filter fun x => eval x (cyclotomic n (ZMod q)) = 0).card =
      if m ∣ q - 1 then m.totient else 0 := by
  let m := n / q ^ n.factorization q
  have pos : 0 < m := Nat.ordCompl_pos q hn.ne'
  have : NeZero (m : ZMod q) := NeZero.of_not_dvd _ (Nat.not_dvd_ordCompl hq.out hn.ne')
  have hm : q ^ n.factorization q * m = n := Nat.ordProj_mul_ordCompl_eq_self n q
  have he : ((univ : Finset (ZMod q)).filter fun x => eval x (cyclotomic n (ZMod q)) = 0) =
      primitiveRoots m (ZMod q) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_primitiveRoots pos]
    simpa only [hm, IsRoot.def] using
      (isRoot_cyclotomic_prime_pow_mul_iff_of_charP
        (p := q) (k := n.factorization q) (m := m) (μ := x))
  dsimp only
  rw [he]
  split
  · rename_i hd
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod q)ˣ)
    rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
    have hg' : IsPrimitiveRoot (g : ZMod q) (q - 1) :=
      IsPrimitiveRoot.coe_units_iff.mpr (hg ▸ IsPrimitiveRoot.orderOf g)
    have hr := hg'.pow (Nat.sub_pos_of_lt hq.out.one_lt) (Nat.div_mul_cancel hd).symm
    exact hr.card_primitiveRoots
  · rename_i hd
    apply card_eq_zero.mpr
    refine eq_empty_of_forall_notMem fun x hx => hd ?_
    have hr := (mem_primitiveRoots pos).mp hx
    change m ∣ q - 1
    rw [hr.eq_orderOf]
    exact ZMod.orderOf_dvd_card_sub_one (hr.ne_zero pos.ne')

/-- Given any prime-valued input p with output r, the least survivor
at r-1 also gives a prime value, possibly at a smaller input.
Advancing to its next jump gives the growth certificate. -/
theorem equivalence : OMA.R_oeis_a252503_R1.H1 ↔ H2 := by
  refine ⟨?_, main least⟩
  intro h n he hn ht P hP
  have hn' : 1 < n := by omega
  obtain ⟨p, r, hp, hr, eq⟩ := h n he hn (fun k _ => ht k)
  have val : ((cyclotomic n ℤ).eval (p : ℤ)).natAbs = r := by rw [eq]; simp
  have le : P (r-1) ≤ p := by
    apply (hP (r-1)).2
    refine ⟨hp, (sieve hn).mpr ?_⟩
    intro q hq b dv
    rw [val] at dv
    have := (Nat.prime_dvd_prime_iff_eq hq hr).mp dv
    have := hr.two_le
    omega
  let s := ((cyclotomic n ℤ).eval (P (r-1) : ℤ)).natAbs.minFac
  obtain ⟨gt, same, jump⟩ := nextJump hP hn' (r-1)
  refine ⟨s, same.trans_lt jump, ?_⟩
  change P (s-1) = P (r-1) at same
  rw [same]
  have rs : r ≤ s := by change r-1 < s at gt; omega
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left rs 2)
  have up := (sandwiched hn' hp).2
  rw [val] at up
  have hp' := (hP (r-1)).1.1
  rcases le.eq_or_lt with e|lt
  · rwa [e]
  · have gt : 2 < p := lt_of_le_of_lt hp'.two_le lt
    rw [if_neg gt.ne'] at up
    apply lt_of_le_of_lt _ up
    split
    · have b := (value hn' Nat.prime_two).2.2
      norm_num at b
      exact b.trans (Nat.pow_le_pow_left (by omega) _)
    · exact Nat.pow_le_pow_left (by omega) _

end OMA.R_oeis_a252503_R1_H1_R1
