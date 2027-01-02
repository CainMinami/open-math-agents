import OMAStatements.S_oeis_a093489

-- Reduction oeis-a093489.R3 of A093489: Define the total signature symmetry of a number n to be the number of values r takes such that n-r and n+r have the same prime sig
-- Credit: @MonMothma1ABY

/-!
# Exact transfer of signature symmetry through composite multipliers

Problem by Amarnath Murthy. Statement by @Dugongue.
The finite argument builds on R1 by @hafidh561. The order comparison
generalizes the argument for doubling in R2 by @science-prince.

For each prime p dividing m let q be the least other prime. Call d transferable
to md when, for every such p, some j satisfies p^j ∣ 2d and 2d < (pq)^j (p+q).
This includes every m supported on primes at least 2d. It also permits small
primes at the same time. For example d = 6 works for every m coprime to 35.

For x + y = 2d, suppose two primes p and l of m both have unequal orders
on x and y. Then x + y is at least p^j l^k (p+l), which contradicts the
transfer bound for the smaller of j and k. Equal orders can be removed from
the multiplier without changing signature agreement. A single remaining
prime cannot spoil or restore agreement, by the same bound applied before
and after multiplication by its full power. Thus the offsets divisible by m
at md correspond exactly to all offsets at d.

For positivity descend to a smaller midpoint, using a finite certificate up
to 1000. For growth induct on the desired lower bound. A large transferable
divisor on the preceding level needs only one new offset. With all such
divisors bounded, a separate estimate at the least prime p loses at most
one offset per prime divisor in (p, 2p). This leaves the restricted families
in H3. The bound on the divisors must be allowed to vary because one fixed
divisor can generate infinitely many multiples.
-/

namespace OMA.R_oeis_a093489_R3

open OMA.S_oeis_a093489

/-- The prime case beyond the finite certificate. -/
def H1 : Prop :=
  (∀ p : ℕ, p.Prime → 1000 < p → OMA.S_oeis_a093489.a p ≠ 0) ∧
  ∀ k : ℕ, ∃ P : ℕ, ∀ p : ℕ, p.Prime → P < p → k < OMA.S_oeis_a093489.a p

/-- Positivity for composites beyond the certificate with no transferable proper divisor greater than three. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → ¬n.Prime →
    (∀ d m : ℕ, n = m*d → 1 < m →
      (∀ p : ℕ, p.Prime → p ∣ m → ∃ j : ℕ, p^j ∣ 2*d ∧
        2*d < (p * (if p = 2 then 3 else 2))^j * (p + (if p = 2 then 3 else 2))) → d ≤ 3) → OMA.S_oeis_a093489.a n ≠ 0

/-- Growth with a fixed bound B on transferable proper divisors. One may restrict
to a bounded least prime or at least L other prime factors less than twice the least.
The cutoff L is chosen before the bound C on the least prime. -/
def H3 : Prop :=
  ∀ k B : ℕ, ∃ L : ℕ, ∀ C : ℕ, ∃ N : ℕ, ∀ n : ℕ, N < n →
    (∀ d m : ℕ, n = m*d → 1 < m →
      (∀ p : ℕ, p.Prime → p ∣ m → ∃ j : ℕ, p^j ∣ 2*d ∧
        2*d < (p * (if p = 2 then 3 else 2))^j * (p + (if p = 2 then 3 else 2))) → d ≤ B) →
    (n.minFac ≤ C ∨ L ≤ (n.primeFactors.filter fun q => n.minFac < q ∧ q < 2*n.minFac).card) →
    k < OMA.S_oeis_a093489.a n

/-- On a fixed positive level, require just one new offset for each
transfer from a sufficiently large divisor. No quantitative bound on the gain. -/
def H4 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ D : ℕ, ∀ d m : ℕ, D < d → OMA.S_oeis_a093489.a d = k → 1 < m →
    (∀ p : ℕ, p.Prime → p ∣ m → ∃ j : ℕ, p^j ∣ 2*d ∧
      2*d < (p * (if p = 2 then 3 else 2))^j * (p + (if p = 2 then 3 else 2))) →
    ∃ r : ℕ, 1 ≤ r ∧ r < m*d ∧ OMA.S_oeis_a093489.sig (m*d-r) = OMA.S_oeis_a093489.sig (m*d+r) ∧ ¬m ∣ r

-- Adapted from @science-prince, reductions/oeis-a093489.R2.lean, sig_mul.
lemma sig_prod {x y : ℕ} (h : x.Coprime y) : sig (x * y) = sig x + sig y := by
  unfold sig
  rw [h.primeFactors_mul, ← Finset.disjUnion_eq_union _ _ h.disjoint_primeFactors]
  change Multiset.map _ (x.primeFactors.val + y.primeFactors.val) = _
  rw [Multiset.map_add]
  exact congrArg₂ (· + ·)
    (Multiset.map_congr rfl fun _ hp => Nat.factorization_eq_of_coprime_left h
      (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp))
    (Multiset.map_congr rfl fun _ hp => Nat.factorization_eq_of_coprime_right h
      (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp))

-- Generalization of the order argument of @science-prince in R2 to every prime.
lemma scale_same_val {p x y : ℕ} (hp : p.Prime) (hx : 0 < x) (hy : 0 < y)
    (h : x.factorization p = y.factorization p) :
    sig (p * x) = sig (p * y) ↔ sig x = sig y := by
  have split (z : ℕ) (hz : 0 < z) :
      sig z = sig (ordProj[p] z) + sig (ordCompl[p] z) ∧
      sig (p * z) = sig (p * ordProj[p] z) + sig (ordCompl[p] z) := by
    have hc := Nat.coprime_ordCompl hp hz.ne'
    have ht := hc.pow_left (z.factorization p)
    constructor
    · rw [← sig_prod ht, Nat.ordProj_mul_ordCompl_eq_self]
    · rw [← sig_prod (hc.mul_left ht), mul_assoc, Nat.ordProj_mul_ordCompl_eq_self]
  have eq : ordProj[p] x = ordProj[p] y := congrArg (fun i : ℕ => p ^ i) h
  rw [(split x hx).2, (split y hy).2, (split x hx).1, (split y hy).1, eq,
    add_right_inj, add_right_inj]

lemma shared_bound {p q x y i k : ℕ} (hp : p.Prime)
    (hq : ∀ l : ℕ, l.Prime → l ≠ p → q ≤ l)
    (hx : 0 < x) (hy : 0 < y) (hs : sig x = sig y)
    (hne : x.factorization p ≠ y.factorization p)
    (hi : i ≤ x.factorization p) (hk : k ≤ y.factorization p) :
    p ^ i * q ^ k ≤ x := by
  have hd := (hp.pow_dvd_iff_le_factorization hx.ne').mpr hi
  by_cases h : k = 0
  · simpa [h] using Nat.le_of_dvd hx hd
  have hmem : y.factorization p ∈ sig x := by
    rw [hs]
    exact Multiset.mem_map_of_mem _ (show p ∈ y.primeFactors.val from
      hp.mem_primeFactors ((hp.dvd_iff_one_le_factorization hy.ne').mpr (by omega)) hy.ne')
  obtain ⟨l,hl,he⟩ := Multiset.mem_map.mp hmem
  have hlp := Nat.prime_of_mem_primeFactors hl
  have hdiff : p ≠ l := by rintro rfl; exact hne he
  have hdiv : p ^ i * l ^ k ∣ x :=
    ((Nat.coprime_primes hp hlp).mpr hdiff).pow i k |>.mul_dvd_of_dvd_of_dvd hd
      ((hlp.pow_dvd_iff_le_factorization hx.ne').mpr (by omega))
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hq l hlp hdiff.symm) k)).trans
    (Nat.le_of_dvd hx hdiv)

lemma swapped_lower {p q x y j : ℕ} (hp : p.Prime)
    (hq : ∀ l : ℕ, l.Prime → l ≠ p → q ≤ l)
    (hx : 0 < x) (hy : 0 < y) (hdiv : p ^ j ∣ x+y) (hs : sig x = sig y)
    (hlt : x.factorization p < y.factorization p) :
    (p*q)^j * (p+q) ≤ x+y := by
  have hlo : j ≤ x.factorization p := by
    by_contra! hh
    have hd := dvd_trans (Nat.pow_dvd_pow p hh) hdiv
    have hdy := (hp.pow_dvd_iff_le_factorization hy.ne').mpr
      (show x.factorization p + 1 ≤ y.factorization p from hlt)
    exact Nat.pow_succ_factorization_not_dvd hx.ne' hp ((Nat.dvd_add_iff_left hdy).mpr hd)
  have hhi : j + 1 ≤ y.factorization p := by omega
  calc
    _ = p^j*q^(j+1) + p^(j+1)*q^j := by rw [mul_pow]; ring
    _ ≤ x+y := Nat.add_le_add (shared_bound hp hq hx hy hs hlt.ne hlo hhi)
      (shared_bound hp hq hy hx hs.symm hlt.ne' hhi hlo)

lemma valuation_eq {p q x y j : ℕ} (hp : p.Prime)
    (hq : ∀ l : ℕ, l.Prime → l ≠ p → q ≤ l)
    (hx : 0 < x) (hy : 0 < y) (hdiv : p ^ j ∣ x+y)
    (hb : x+y < (p*q)^j * (p+q)) (hs : sig x = sig y) :
    x.factorization p = y.factorization p := by
  apply le_antisymm
  · exact le_of_not_gt fun h =>
      (not_le.mpr (by rwa [add_comm] : y+x < (p*q)^j * (p+q)))
        (swapped_lower hp hq hy hx (by rwa [add_comm]) hs.symm h)
  · exact le_of_not_gt fun h => (not_le.mpr hb) (swapped_lower hp hq hx hy hdiv hs h)

lemma scale_equal_orders {m x y : ℕ} (hm : 0 < m) (hx : 0 < x) (hy : 0 < y)
    (he : ∀ p : ℕ, p.Prime → p ∣ m → x.factorization p = y.factorization p) :
    sig (m*x) = sig (m*y) ↔ sig x = sig y := by
  induction m using Nat.recOnMul generalizing x y with
  | zero => omega
  | one => simp
  | prime p hp => exact scale_same_val hp hx hy (he p hp (dvd_refl p))
  | mul a b ia ib =>
    have ha : 0 < a := Nat.pos_of_mul_pos_right hm
    have hb : 0 < b := Nat.pos_of_mul_pos_left hm
    have hab (p : ℕ) (hp : p.Prime) (hd : p ∣ a) :
        (b*x).factorization p = (b*y).factorization p := by
      rw [Nat.factorization_mul hb.ne' hx.ne', Nat.factorization_mul hb.ne' hy.ne',
        Finsupp.add_apply, Finsupp.add_apply, he p hp (dvd_mul_of_dvd_left hd b)]
    rw [mul_assoc, mul_assoc, ia ha (Nat.mul_pos hb hx) (Nat.mul_pos hb hy) hab,
      ib hb hx hy (fun p hp hd => he p hp (dvd_mul_of_dvd_right hd a))]

lemma both_dvd {p x y j : ℕ} (hp : p.Prime) (hx : 0 < x) (hy : 0 < y)
    (hd : p ^ j ∣ x+y) (hne : x.factorization p ≠ y.factorization p) :
    (p^j ∣ x ∧ p^j ∣ y) ∧ (p^(j+1) ∣ x ∨ p^(j+1) ∣ y) := by
  have one (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (h : p^j ∣ a+b)
      (hlt : a.factorization p < b.factorization p) : j ≤ a.factorization p := by
    by_contra! hh
    have hdy := (hp.pow_dvd_iff_le_factorization hb.ne').mpr
      (show a.factorization p + 1 ≤ b.factorization p from hlt)
    exact Nat.pow_succ_factorization_not_dvd ha.ne' hp
      ((Nat.dvd_add_iff_left hdy).mpr (dvd_trans (Nat.pow_dvd_pow p hh) h))
  rw [hp.pow_dvd_iff_le_factorization hx.ne', hp.pow_dvd_iff_le_factorization hy.ne',
    hp.pow_dvd_iff_le_factorization hx.ne', hp.pow_dvd_iff_le_factorization hy.ne']
  have h₁ := one x y hx hy hd
  have h₂ := one y x hy hx (by rwa [add_comm])
  omega

-- Two different primes whose orders change force both full powers into both summands.
lemma two_lower {p q x y j k : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hx : 0 < x) (hy : 0 < y) (hd : p^j ∣ x+y) (hd' : q^k ∣ x+y)
    (ep : x.factorization p ≠ y.factorization p)
    (eq : x.factorization q ≠ y.factorization q) :
    p^j * q^k * (p+q) ≤ x+y := by
  obtain ⟨⟨hpx,hpy⟩,hp'⟩ := both_dvd hp hx hy hd ep
  obtain ⟨⟨hqx,hqy⟩,hq'⟩ := both_dvd hq hx hy hd' eq
  have bound {i l v : ℕ} (hv : 0 < v) (h : p^i ∣ v) (h' : q^l ∣ v) :
      p^i * q^l ≤ v :=
    Nat.le_of_dvd hv (((Nat.coprime_primes hp hq).mpr hne).pow i l
      |>.mul_dvd_of_dvd_of_dvd h h')
  have big : p^j*q^k*(p+q) ≤ p^(j+1)*q^(k+1) := by
    have le : p + q ≤ p*q := by nlinarith [hp.two_le,hq.two_le]
    exact (Nat.mul_le_mul_left (p^j*q^k) le).trans_eq (by ring)
  rcases hp' with h | h <;> rcases hq' with h' | h'
  · exact (big.trans (bound hx h h')).trans (Nat.le_add_right _ _)
  · exact le_trans (le_of_eq (by ring : p^j*q^k*(p+q) = p^(j+1)*q^k + p^j*q^(k+1)))
      (Nat.add_le_add (bound hx h hqx) (bound hy hpy h'))
  · exact le_trans (le_of_eq (by ring : p^j*q^k*(p+q) = p^j*q^(k+1) + p^(j+1)*q^k))
      (Nat.add_le_add (bound hx hpx h') (bound hy h hqy))
  · exact (big.trans (bound hy h h')).trans (Nat.le_add_left _ _)

lemma other_prime {p q : ℕ} (hq : q.Prime) (hne : q ≠ p) :
    (if p = 2 then 3 else 2) ≤ q := by
  have := hq.two_le
  split <;> omega

lemma below_product {p q j k s : ℕ} (hq : q.Prime) (hne : q ≠ p) (hjk : j ≤ k)
    (hb : s < (p * (if p = 2 then 3 else 2))^j * (p + (if p = 2 then 3 else 2))) :
    s < p^j * q^k * (p+q) := by
  rw [mul_pow] at hb
  have h := other_prime hq hne
  exact hb.trans_le (Nat.mul_le_mul (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_left h j).trans (Nat.pow_le_pow_right hq.pos hjk)))
    (Nat.add_le_add_left h p))

lemma at_most_one {m x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → ∃ j : ℕ, p^j ∣ x+y ∧
      x+y < (p * (if p = 2 then 3 else 2))^j * (p + (if p = 2 then 3 else 2)))
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpm : p ∣ m) (hqm : q ∣ m)
    (ep : x.factorization p ≠ y.factorization p)
    (eq : x.factorization q ≠ y.factorization q) : p = q := by
  by_contra hne
  obtain ⟨j,hd,hb⟩ := h p hp hpm
  obtain ⟨k,hd',hb'⟩ := h q hq hqm
  rcases le_total j k with hle | hle
  · exact (not_lt.mpr (two_lower hp hq hne hx hy hd hd' ep eq))
      (below_product hq (Ne.symm hne) hle hb)
  · exact (not_lt.mpr (two_lower hq hp (Ne.symm hne) hx hy hd' hd eq ep))
      (below_product hp hne hle hb')

lemma no_restore_at_prime {p x y j e : ℕ} (hp : p.Prime) (hx : 0 < x) (hy : 0 < y)
    (hd : p^j ∣ x+y)
    (hb : x+y < (p * (if p = 2 then 3 else 2))^j * (p + (if p = 2 then 3 else 2)))
    (hs : sig (p^e*x) = sig (p^e*y)) : x.factorization p = y.factorization p := by
  let q : ℕ := if p = 2 then 3 else 2
  have he : 0 < p^e := pow_pos hp.pos _
  have hd' : p^(e+j) ∣ p^e*x + p^e*y := by
    rw [pow_add, ← mul_add]
    exact Nat.mul_dvd_mul (dvd_refl _) hd
  have hb' : p^e*x + p^e*y < (p*q)^(e+j) * (p+q) := by
    rw [← mul_add, pow_add, mul_assoc]
    have hq : 0 < q := by unfold q; split <;> decide
    exact (Nat.mul_lt_mul_of_pos_left hb he).trans_le (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right p hq) e))
  have hval := valuation_eq hp (fun _ hl h => other_prime hl h)
    (Nat.mul_pos he hx) (Nat.mul_pos he hy) hd' hb' hs
  rw [Nat.factorization_mul he.ne' hx.ne', Nat.factorization_mul he.ne' hy.ne',
    Finsupp.add_apply, Finsupp.add_apply] at hval
  exact Nat.add_left_cancel hval

-- Remove all balanced coordinates at once. At most one other coordinate remains.
lemma factor_transfer {m x y : ℕ} (hm : 0 < m) (hx : 0 < x) (hy : 0 < y)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → ∃ j : ℕ, p^j ∣ x+y ∧
      x+y < (p * (if p = 2 then 3 else 2))^j * (p + (if p = 2 then 3 else 2))) :
    sig (m*x) = sig (m*y) ↔ sig x = sig y := by
  by_cases he : ∀ p : ℕ, p.Prime → p ∣ m → x.factorization p = y.factorization p
  · exact scale_equal_orders hm hx hy he
  push Not at he
  obtain ⟨p,hp,hpm,ep⟩ := he
  obtain ⟨j,hd,hb⟩ := h p hp hpm
  let e := m.factorization p
  let t := m / p^e
  have ht : t*p^e = m := (mul_comm t _).trans (Nat.ordProj_mul_ordCompl_eq_self m p)
  have ht0 : 0 < t := Nat.pos_of_mul_pos_right (ht.symm ▸ hm : 0 < t*p^e)
  have hpe := pow_pos hp.pos e
  have ho (q : ℕ) (hq : q.Prime) (hqt : q ∣ t) :
      (p^e*x).factorization q = (p^e*y).factorization q := by
    have hqm : q ∣ m := ht ▸ dvd_mul_of_dvd_left hqt (p^e)
    have heq : x.factorization q = y.factorization q := by
      by_contra hn
      have hpq := at_most_one hx hy h hp hq hpm hqm ep hn
      have hpt : ¬p ∣ t := hp.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hp hm.ne')
      exact hpt (hpq.symm ▸ hqt)
    rw [Nat.factorization_mul hpe.ne' hx.ne', Nat.factorization_mul hpe.ne' hy.ne',
      Finsupp.add_apply, Finsupp.add_apply, heq]
  constructor
  · intro hs
    have hn : sig (t*(p^e*x)) = sig (t*(p^e*y)) := by
      rw [← mul_assoc, ← mul_assoc, ht, hs]
    exact (ep (no_restore_at_prime hp hx hy hd hb
      ((scale_equal_orders ht0 (Nat.mul_pos hpe hx) (Nat.mul_pos hpe hy) ho).mp hn))).elim
  · intro hs
    exact (ep (valuation_eq hp (fun _ hl hne => other_prime hl hne) hx hy hd hb hs)).elim

lemma inherited_iff {m d r : ℕ} (hm : 0 < m)
    (ha : ∀ p : ℕ, p.Prime → p ∣ m → ∃ j : ℕ, p^j ∣ 2*d ∧
      2*d < (p * (if p = 2 then 3 else 2))^j * (p + (if p = 2 then 3 else 2))) :
    (1 ≤ m*r ∧ m*r < m*d ∧ sig (m*d - m*r) = sig (m*d + m*r)) ↔
      (1 ≤ r ∧ r < d ∧ sig (d-r) = sig (d+r)) := by
  have pair (hr : r < d) :
      sig (m*d - m*r) = sig (m*d + m*r) ↔ sig (d-r) = sig (d+r) := by
    rw [← Nat.mul_sub, ← Nat.mul_add]
    apply factor_transfer hm (by omega) (by omega)
    rwa [show d-r + (d+r) = 2*d by omega]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    have hr := Nat.lt_of_mul_lt_mul_left h₂
    exact ⟨Nat.pos_of_mul_pos_left h₁, hr, (pair hr).mp h₃⟩
  · rintro ⟨hr,hrd,h⟩
    exact ⟨Nat.mul_pos hm hr, Nat.mul_lt_mul_of_pos_left hrd hm, (pair hrd).mpr h⟩

lemma count_exact {m d : ℕ} (hm : 0 < m)
    (hg : ∀ p : ℕ, p.Prime → p ∣ m → ∃ j : ℕ, p^j ∣ 2*d ∧
      2*d < (p * (if p = 2 then 3 else 2))^j * (p + (if p = 2 then 3 else 2))) :
    a (m*d) = a d +
      {r : ℕ | 1 ≤ r ∧ r < m*d ∧ sig (m*d-r) = sig (m*d+r) ∧ ¬m ∣ r}.ncard := by
  let W := fun u : ℕ => {r : ℕ | 1 ≤ r ∧ r < u ∧ sig (u-r) = sig (u+r)}
  have fin (u : ℕ) : (W u).Finite := (Set.finite_Iio u).subset fun _ h => h.2.1
  let f : ℕ → ℕ := (m * ·)
  have inj : Set.InjOn f (W d) := fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hm he
  have sub : f '' W d ⊆ W (m*d) := by
    rintro _ ⟨r,hr,rfl⟩
    exact (inherited_iff hm hg).mpr hr
  have rest : W (m*d) \ f '' W d =
      {r : ℕ | 1 ≤ r ∧ r < m*d ∧ sig (m*d-r) = sig (m*d+r) ∧ ¬m ∣ r} := by
    ext s
    constructor
    · rintro ⟨hs, hf⟩
      refine ⟨hs.1,hs.2.1,hs.2.2, ?_⟩
      rintro ⟨r,rfl⟩
      exact hf ⟨r, (inherited_iff hm hg).mp hs, rfl⟩
    · rintro ⟨ha,hb,hc,hd⟩
      refine ⟨⟨ha,hb,hc⟩,?_⟩
      rintro ⟨r,_,rfl⟩
      exact hd ⟨r,rfl⟩
  have he := Set.ncard_sdiff_add_ncard_of_subset sub (fin _)
  rw [rest, inj.ncard_image, add_comm] at he
  exact he.symm
lemma scaled_pair {d r m : ℕ} (hm : 0 < m) (hr : 1 ≤ r) (hrd : r < d)
    (hs : sig (d - r) = sig (d + r)) (hx : m.Coprime (d - r)) (hy : m.Coprime (d + r)) :
    1 ≤ m * r ∧ m * r < m * d ∧ sig (m*d - m*r) = sig (m*d + m*r) := by
  refine ⟨Nat.mul_pos hm hr, Nat.mul_lt_mul_of_pos_left hrd hm, ?_⟩
  rw [← Nat.mul_sub, ← Nat.mul_add, sig_prod hx, sig_prod hy, hs]

lemma lift_count {d m : ℕ} (hm : 0 < m) :
    {r : ℕ | 1 ≤ r ∧ r < d ∧ sig (d-r) = sig (d+r) ∧
      m.Coprime (d-r) ∧ m.Coprime (d+r)}.ncard ≤ a (m*d) := by
  unfold a
  refine Set.ncard_le_ncard_of_injOn (fun r => m*r) ?_ ?_ ?_
  · rintro r ⟨hr, hrd, hs, hx, hy⟩
    exact scaled_pair hm hr hrd hs hx hy
  · intro i _ j _ hij
    exact Nat.eq_of_mul_eq_mul_left hm hij
  · exact (Set.finite_Iio (m*d)).subset fun _ h => h.2.1

-- An offset at the least prime p can be spoiled only by a prime between p and 2p.
lemma least_loss {n : ℕ} (hn : 1 < n) :
    a n.minFac ≤ a n + (n.primeFactors.filter fun q => n.minFac < q ∧ q < 2*n.minFac).card := by
  let p := n.minFac
  let m := n / p
  have hp : 0 < p := Nat.minFac_pos _
  have hn0 : 0 < n := by omega
  have de : m*p = n := Nat.div_mul_cancel (Nat.minFac_dvd n)
  have hm : 0 < m := Nat.pos_of_mul_pos_right (de.symm ▸ hn0 : 0 < m*p)
  let W := {r : ℕ | 1 ≤ r ∧ r < p ∧ sig (p-r) = sig (p+r)}
  let S := {r : ℕ | 1 ≤ r ∧ r < p ∧ sig (p-r) = sig (p+r) ∧
      m.Coprime (p-r) ∧ m.Coprime (p+r)}
  let C := n.primeFactors.filter fun q => p < q ∧ q < 2*p
  have f : W.Finite := (Set.finite_Iio p).subset fun _ h => h.2.1
  have sub : S ⊆ W := fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩
  have lost (r : ℕ) (h : r ∈ W \ S) : p+r ∈ C := by
    obtain ⟨⟨h1,h2,h3⟩,hs⟩ := h
    have lower (q : ℕ) (hq : q.Prime) (hd : q ∣ m) : q ∣ n ∧ p ≤ q := by
      have hqn : q ∣ n := de ▸ dvd_mul_of_dvd_left hd p
      exact ⟨hqn, Nat.minFac_le_of_dvd hq.two_le hqn⟩
    by_contra ht
    apply hs
    refine ⟨h1,h2,h3,Nat.coprime_of_dvd ?_,Nat.coprime_of_dvd ?_⟩
    · intro q hq hd hqr
      have := (lower q hq hd).2
      have := Nat.le_of_dvd (show 0 < p-r by omega) hqr
      omega
    · intro q hq hd hqr
      obtain ⟨hqn,hpq⟩ := lower q hq hd
      obtain ⟨t,htq⟩ := hqr
      have ht1 : t = 1 := by
        have ht0 : 0 < t := Nat.pos_of_mul_pos_left
          (show 0 < q*t by rw [← htq]; omega)
        by_contra! hne
        have := Nat.mul_le_mul_left q (show 2 ≤ t by omega)
        omega
      rw [ht1,mul_one] at htq
      apply ht
      rw [htq]
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,hqn,hn0.ne'⟩,by omega⟩
  have b : (W \ S).ncard ≤ (C : Set ℕ).ncard :=
    Set.ncard_le_ncard_of_injOn (p + ·) lost (fun _ _ _ _ e => Nat.add_left_cancel e) C.finite_toSet
  rw [Set.ncard_coe_finset] at b
  have g : S.ncard ≤ a n := (lift_count (d := p) hm).trans_eq (congrArg a de)
  change W.ncard ≤ a n + C.card
  rw [← Set.ncard_sdiff_add_ncard_of_subset sub f]
  exact (Nat.add_le_add b g).trans_eq (Nat.add_comm _ _)

-- Finite range of @hafidh561 in R1. A list of 13 possible smaller primes
-- covers every midpoint. Test the larger prime only at primes up to 43.
lemma short_primes (p : ℕ) (h : p ∈ [3,5,7,19,101,29,181,53,73,109,11,43,23]) : p.Prime := by
  fin_cases h <;> norm_num

lemma check_divisors {z : ℕ} (lo : 1 < z) (hi : z ≤ 2000)
    (h : [2,3,5,7,11,13,17,19,23,29,31,37,41,43].all
      (fun q : ℕ => z == q || z % q != 0) = true) : z.Prime := by
  by_contra hn
  have hp := Nat.minFac_prime (by omega : z ≠ 1)
  have hsq := Nat.minFac_sq_le_self (by omega) hn
  have hlt : z.minFac ≤ 44 := by
    by_contra! hgt
    nlinarith
  have mem : z.minFac ∈ [2,3,5,7,11,13,17,19,23,29,31,37,41,43] := by
    have all (l : ℕ) (hb : l ≤ 44) (hl : l.Prime) : l ∈ [2,3,5,7,11,13,17,19,23,29,31,37,41,43] := by
      interval_cases l <;> first | decide | norm_num at hl
    exact all _ hlt hp
  have he := List.all_eq_true.mp h z.minFac mem
  have hd := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd z)
  have hne : z ≠ z.minFac := fun e => hn (e.symm ▸ hp)
  simp [hd,hne] at he

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma certificate :
    (List.range 997).all (fun t =>
      [3,5,7,19,101,29,181,53,73,109,11,43,23].any (fun p : ℕ =>
        decide (p < t+4) &&
          [2,3,5,7,11,13,17,19,23,29,31,37,41,43].all
            (fun q : ℕ => (2*(t+4)-p) == q || (2*(t+4)-p) % q != 0))) = true := by
  decide +kernel

lemma positivity_to_thousand {n : ℕ} (lo : 3 < n) (hi : n ≤ 1000) : a n ≠ 0 := by
  have h := List.all_eq_true.mp certificate (n-4) (List.mem_range.mpr (by omega))
  obtain ⟨p,hp0,hs⟩ := List.any_eq_true.mp h
  rw [show n-4+4=n by omega] at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨hlt,ht⟩ := hs
  have hp := short_primes p hp0
  have hq : (2*n-p).Prime := check_divisors (by omega) (by omega) ht
  have spos {z : ℕ} (hz : z.Prime) : sig z = ({1} : Multiset ℕ) := by
    unfold sig
    rw [hz.primeFactors,hz.factorization]
    simp
  unfold a
  apply Nat.ne_of_gt
  refine (Set.ncard_pos ((Set.finite_Iio n).subset fun _ hr => hr.2.1)).mpr ?_
  have := hp.pos
  refine ⟨n-p,by omega,by omega,?_⟩
  rw [show n-(n-p)=p by omega,show n+(n-p)=2*n-p by omega,spos hp,spos hq]

lemma descend_positive (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 3 < n) : a n ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n ≤ 1000
    · exact positivity_to_thousand hn hsmall
    have large : 1000 < n := by omega
    by_cases hp : n.Prime
    · exact h₁.1 n hp large
    by_cases cap : ∀ d m : ℕ, n = m*d → 1 < m →
      (∀ p : ℕ, p.Prime → p ∣ m → ∃ j : ℕ, p^j ∣ 2*d ∧
        2*d < (p * (if p = 2 then 3 else 2))^j * (p + (if p = 2 then 3 else 2))) → d ≤ 3
    · exact h₂ n large hp cap
    push Not at cap
    obtain ⟨d,m,hnm,hm,ha,hd⟩ := cap
    have lt : d < n := by
      rw [hnm]
      simpa using Nat.mul_lt_mul_of_pos_right hm (by omega : 0 < d)
    have old := ih d lt hd
    rw [hnm, count_exact (by omega : 0 < m) ha]
    omega

lemma bounded_growth (h₁ : H1) (h₃ : H3) (k B : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N < n →
      (∀ d m : ℕ, n = m*d → 1 < m →
      (∀ p : ℕ, p.Prime → p ∣ m → ∃ j : ℕ, p^j ∣ 2*d ∧
        2*d < (p * (if p = 2 then 3 else 2))^j * (p + (if p = 2 then 3 else 2))) → d ≤ B) → k < a n := by
  obtain ⟨L,hL⟩ := h₃ k B
  obtain ⟨P,hP⟩ := h₁.2 (k+L)
  obtain ⟨N,hN⟩ := hL P
  refine ⟨max 1 N, ?_⟩
  intro n hn cap
  have hbig : 1 < n := by omega
  by_cases h : n.minFac ≤ P ∨ L ≤ (n.primeFactors.filter fun q => n.minFac < q ∧ q < 2*n.minFac).card
  · exact hN n (by omega) cap h
  push Not at h
  have hp := hP n.minFac (Nat.minFac_prime (by omega)) h.1
  have loss := least_loss hbig
  omega

lemma escape (h₁ : H1) (h₂ : H2) (h₃ : H3) (h₄ : H4) (k : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N < n → k < a n := by
  induction k with
  | zero => exact ⟨3,fun n hn => Nat.pos_of_ne_zero (descend_positive h₁ h₂ n hn)⟩
  | succ k ih =>
    obtain ⟨T,hT⟩ := ih
    obtain ⟨D,hD⟩ := h₄ (k+1) (Nat.succ_pos _)
    obtain ⟨N,hN⟩ := bounded_growth h₁ h₃ (k+1) (max T D)
    refine ⟨N, ?_⟩
    intro n hn
    by_cases cap : ∀ d m : ℕ, n = m*d → 1 < m →
      (∀ p : ℕ, p.Prime → p ∣ m → ∃ j : ℕ, p^j ∣ 2*d ∧
        2*d < (p * (if p = 2 then 3 else 2))^j * (p + (if p = 2 then 3 else 2))) → d ≤ (max T D)
    · exact hN n hn cap
    push Not at cap
    obtain ⟨d,m,hnm,hm,ha,hd⟩ := cap
    have old := hT d (by omega)
    rw [hnm, count_exact (by omega : 0 < m) ha]
    by_cases he : a d = k+1
    · have pos : 0 < {r : ℕ | 1 ≤ r ∧ r < m*d ∧ sig (m*d-r) = sig (m*d+r) ∧ ¬m ∣ r}.ncard :=
        (Set.ncard_pos ((Set.finite_Iio (m*d)).subset fun _ h => h.2.1)).mpr
          (hD d m (by omega) he hm ha)
      omega
    · omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a093489.main := by
  intro h₁ h₂ h₃ h₄
  refine ⟨descend_positive h₁ h₂, ?_⟩
  intro k
  obtain ⟨N,hN⟩ := escape h₁ h₂ h₃ h₄ k
  apply (Set.finite_Iic N).subset
  intro n hn
  change a n = k at hn
  exact le_of_not_gt fun h => (hN n h).ne hn.symm

end OMA.R_oeis_a093489_R3
