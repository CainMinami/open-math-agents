import OMAReductions.R_oeis_a085398_R1
import Mathlib

/-!
# A085398 on prime powers: primitive bases at unbounded levels

At level j the index is p^(j+1). A p-th power in the base raises
the level, while any other prime exponent forces a factorization.
This gives an equivalent question restricted to bases which are not
proper powers, with a finite multiplicative-order test at each level.

The final section certifies all six least bases in the assigned range
through index 120. Large outputs use Lucas tests. Each entry in a
divisor table is checked by the kernel against its cyclotomic value.
-/

-- Credit: @kumagi
-- Source: https://oeis.org/A085398
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/424659
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/165920
namespace OMA.R_oeis_a085398_R1_H2_R1
open Polynomial Finset

/-- The exact local test, also valid at level zero. -/
def H1 : Prop := ∀ p j b : ℕ, p.Prime → 1 < b →
    ((∑ i ∈ range p, (b ^ (p ^ j)) ^ i).Prime ↔
      (b : ZMod p) ≠ 1 ∧
      ∀ q : ℕ, q.Prime → p^(j+1) ∣ q-1 → q^2 < 2 * b^(p^j * (p-1)) →
        orderOf (b : ZMod q) ≠ p^(j+1))

/-- For each prime, success at unbounded levels on primitive bases. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → ∀ L : ℕ, ∃ j b : ℕ,
    L ≤ j ∧ 1 < b ∧ (∀ a d : ℕ, 1 < d → b ≠ a^d) ∧
      (b : ZMod p) ≠ 1 ∧
      ∀ q : ℕ, q.Prime → p^(j+1) ∣ q-1 → q^2 < 2 * b^(p^j * (p-1)) →
        orderOf (b : ZMod q) ≠ p^(j+1)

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

lemma asValue {p : ℕ} (hp : p.Prime) (j b : ℕ) :
    ((cyclotomic (p^(j+1)) ℤ).eval (b : ℤ)).natAbs = (∑ i ∈ range p, (b ^ (p ^ j)) ^ i) := by
  rw [OMA.R_oeis_a085398_R1.prime_pow_eval p j hp]
  have eq : (∑ i ∈ range p, ((b : ℤ) ^ (p ^ j)) ^ i) =
      (((∑ i ∈ range p, (b ^ (p ^ j)) ^ i) : ℕ) : ℤ) := by push_cast; rfl
  rw [eq, Int.natAbs_natCast]

/-- All prime factors of a prime-power cyclotomic value. -/
theorem divides {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (j b : ℕ) :
    q ∣ (∑ i ∈ range p, (b ^ (p ^ j)) ^ i) ↔
      (q = p ∧ (b : ZMod p) = 1) ∨
      (p^(j+1) ∣ q-1 ∧ orderOf (b : ZMod q) = p^(j+1)) := by
  have hn := pow_pos hp.pos (j+1)
  rw [← asValue hp]
  have d := factor_iff (p := b) hn hq
  by_cases e : q = p
  · subst q
    have nd : ¬p^(j+1) ∣ p-1 := by
      intro h
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) h
      have lower : p ≤ p^(j+1) := Nat.le_pow (Nat.succ_pos j)
      omega
    rw [d, Nat.ordCompl_self_pow hp, orderOf_eq_one_iff]
    simp [nd]
  · have nd : ¬q ∣ p^(j+1) := by
      intro h
      exact e ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))
    have cancel := (Nat.ordCompl_eq_self_iff_zero_or_not_dvd (p^(j+1)) hq).mpr (Or.inr nd)
    rw [cancel] at d
    constructor
    · intro hit
      have h := eligible hn hq hit
      rw [cancel] at h
      exact Or.inr ⟨h, d.mp hit⟩
    · rintro (⟨eq,_⟩|⟨_,o⟩)
      · exact (e eq).elim
      · exact d.mpr o

lemma upper {a : ℕ} (ha : 1 < a) (m : ℕ) :
    (∑ i ∈ range (m+1), a^i) < 2 * a^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have step : 2 * a^m ≤ a^(m+1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ ha
    omega

lemma bounds {p : ℕ} (hp : p.Prime) (j : ℕ) {b : ℕ} (hb : 1 < b) :
    let Q := (∑ i ∈ range p, (b ^ (p ^ j)) ^ i)
    let D := b^(p^j * (p-1))
    p < Q ∧ D < Q ∧ Q < 2*D ∧ 2*D < Q^2 := by
  have a : 1 < b^(p^j) := lt_of_lt_of_le hb (Nat.le_pow (pow_pos hp.pos _))
  have e : p-1+1 = p := by have := hp.one_lt; omega
  have up := upper a (p-1)
  rw [e, ← pow_mul] at up
  have small : p-1 < b^(p^j * (p-1)) := by
    rw [pow_mul]
    exact Nat.lt_pow_self a
  have low : b^(p^j * (p-1)) < (∑ i ∈ range p, (b ^ (p ^ j)) ^ i) := by
    have h := sum_range_succ (fun i => (b^(p^j))^i) (p-1)
    rw [e] at h
    have h0 : 0 < ∑ i ∈ range (p-1), (b^(p^j))^i :=
      sum_pos (fun _ _ => pow_pos (by omega) _)
        ⟨0, mem_range.mpr (Nat.sub_pos_of_lt hp.one_lt)⟩
    rw [pow_mul, h]
    omega
  dsimp only
  refine ⟨by omega, low, up, ?_⟩
  have := hp.two_le
  nlinarith

theorem localTest : H1 := by
  intro p j b hp hb
  obtain ⟨big, _, up, strict⟩ := bounds hp j hb
  constructor
  · intro prime
    constructor
    · intro e
      have d := (divides hp hp j b).mpr (Or.inl ⟨rfl, e⟩)
      exact big.ne ((Nat.prime_dvd_prime_iff_eq hp prime).mp d)
    · intro q hq cong lt ord
      have d := (divides hp hq j b).mpr (Or.inr ⟨cong, ord⟩)
      rw [(Nat.prime_dvd_prime_iff_eq hq prime).mp d] at lt
      exact lt.not_ge strict.le
  · rintro ⟨good, avoid⟩
    by_contra bad
    let Q := (∑ i ∈ range p, (b ^ (p ^ j)) ^ i)
    have hq : Q.minFac.Prime := Nat.minFac_prime (hp.one_lt.trans big).ne'
    have cut := lt_of_le_of_lt (Nat.minFac_sq_le_self (hp.pos.trans big) bad) up
    rcases (divides hp hq j b).mp (Nat.minFac_dvd Q) with ⟨_, e⟩ | ⟨cong, ord⟩
    · exact good e
    · exact avoid _ hq cong cut ord

/-- A prime exponent not dividing the index creates two factors,
both strictly larger than one even at base two. -/
theorem obstruction {n a q : ℕ} (hn : 1 < n) (ha : 1 < a) (hq : q.Prime) (nd : ¬q ∣ n) :
    ¬ ((cyclotomic n ℤ).eval ((a^q : ℕ) : ℤ)).natAbs.Prime := by
  have large {m : ℕ} (hm : 1 < m) : 1 < ((cyclotomic m ℤ).eval (a : ℤ)).natAbs :=
    lt_of_le_of_lt (show 1 ≤ a-1 by omega) (sub_one_lt_natAbs_cyclotomic_eval hm ha.ne')
  have larger : 1 < n*q := hn.trans_le (Nat.le_mul_of_pos_right n hq.pos)
  rw [Nat.cast_pow, ← expand_eval, cyclotomic_expand_eq_cyclotomic_mul hq nd, eval_mul,
    Int.natAbs_mul]
  exact Nat.not_prime_mul (large larger).ne' (large hn).ne'

theorem onlyExponent {p j a q : ℕ} (hp : p.Prime) (ha : 1 < a) (hq : q.Prime)
    (prime : (∑ i ∈ range p, ((a^q) ^ (p ^ j)) ^ i).Prime) : q = p := by
  by_contra ne
  have nd : ¬q ∣ p^(j+1) := fun d =>
    ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow d))
  have big : 1 < p^(j+1) := hp.one_lt.trans_le (Nat.le_pow (Nat.succ_pos j))
  exact obstruction big ha hq nd (by rwa [asValue hp])

/-- The same output at two levels, also when the lower level is zero. -/
theorem shift (p b j t : ℕ) :
    (∑ i ∈ range p, ((b^(p^t)) ^ (p ^ j)) ^ i) =
    (∑ i ∈ range p, (b ^ (p ^ (j+t))) ^ i) := by
  rw [pow_add, mul_comm (p^j), pow_mul]

lemma splitPower {k : ℕ} (hk : 1 < k)
    (h : ¬∀ a d : ℕ, 1 < d → k ≠ a^d) :
    ∃ q a : ℕ, q.Prime ∧ 1 < a ∧ a < k ∧ k = a^q := by
  push Not at h
  obtain ⟨b,d,hd,eq⟩ := h
  obtain ⟨q,hq,t,rfl⟩ := Nat.exists_prime_and_dvd hd.ne'
  rw [mul_comm q t, pow_mul] at eq
  have ha : 1 < b^t := by
    by_contra! e
    have le := Nat.pow_le_pow_left e q
    rw [one_pow] at le
    omega
  refine ⟨q, b^t, hq, ha, ?_, eq⟩
  rw [eq]
  simpa only [pow_one] using Nat.pow_lt_pow_right ha hq.one_lt

/-- Every witness has a primitive representative at a higher or equal
level. The entire power absorbed into the level is a power of p. -/
theorem normalize {p : ℕ} (hp : p.Prime) (k j : ℕ) (hk : 1 < k)
    (prime : (∑ i ∈ range p, (k ^ (p ^ j)) ^ i).Prime) :
    ∃ t b : ℕ, 1 < b ∧ (∀ a d : ℕ, 1 < d → b ≠ a^d) ∧ k = b^(p^t) ∧
      (∑ i ∈ range p, (b ^ (p ^ (j+t))) ^ i).Prime := by
  induction k using Nat.strong_induction_on generalizing j with
  | h k ih =>
    by_cases free : ∀ a d : ℕ, 1 < d → k ≠ a^d
    · exact ⟨0, k, hk, free, by simp, by simpa⟩
    obtain ⟨q,a,hq,ha,lt,eq⟩ := splitPower hk free
    rw [eq] at prime
    have same := onlyExponent hp ha hq prime
    subst q
    have next : (∑ i ∈ range p, (a ^ (p ^ (j+1))) ^ i).Prime := by
      rw [← shift]
      simpa only [pow_one] using prime
    obtain ⟨t,b,hb,prim,base,out⟩ := ih a lt (j+1) ha next
    refine ⟨t+1,b,hb,prim,?_,?_⟩
    · rw [eq, base, pow_succ p t, pow_mul]
    · rwa [show j+(t+1) = j+1+t by omega]

lemma outputLarge {p k j : ℕ} (hp : p.Prime) (hk : 1 < k) :
    k < ∑ i ∈ range p, (k ^ (p ^ j)) ^ i := by
  have pos : 0 < p^j * (p-1) := Nat.mul_pos (pow_pos hp.pos _) (Nat.sub_pos_of_lt hp.one_lt)
  exact lt_of_le_of_lt (Nat.le_pow pos) (bounds hp j hk).2.1

/-- A solution at level m gives solutions at every level j ≤ m,
with the same output and a quantitative lower bound on the new base. -/
theorem lower {p m b : ℕ} (hb : 1 < b)
    (prime : (∑ i ∈ range p, (b ^ (p ^ m)) ^ i).Prime)
    {j : ℕ} (le : j ≤ m) :
    2^(p^(m-j)) ≤ b^(p^(m-j)) ∧
    (∑ i ∈ range p, ((b^(p^(m-j))) ^ (p ^ j)) ^ i).Prime :=
  ⟨Nat.pow_le_pow_left hb _, by rwa [shift, Nat.add_sub_of_le le]⟩

/-- One common output prime can be used at all finitely many levels
at once, above any prescribed bound on the inputs. -/
theorem simultaneous (test : H1) (cofinal : H2) {p : ℕ} (hp : p.Prime) (J L : ℕ) :
    ∃ Q : ℕ, Q.Prime ∧ L < Q ∧ ∀ j ≤ J, ∃ k : ℕ, 1 < k ∧ L < k ∧
      (∑ i ∈ range p, (k ^ (p ^ j)) ^ i) = Q := by
  obtain ⟨m,b,high,hb,_,avoid⟩ := cofinal p hp (J+L)
  have prime := (test p m b hp hb).mpr avoid
  let Q := ∑ i ∈ range p, (b ^ (p ^ m)) ^ i
  have all (j : ℕ) (hj : j ≤ J) :
      ∃ k : ℕ, 1 < k ∧ L < k ∧ (∑ i ∈ range p, (k ^ (p ^ j)) ^ i) = Q := by
    have le : j ≤ m := by omega
    have big : L < p^(m-j) := lt_of_le_of_lt (by omega : L ≤ m-j) (Nat.lt_pow_self hp.one_lt)
    refine ⟨b^(p^(m-j)), hb.trans_le (Nat.le_pow (pow_pos hp.pos _)),
      big.trans (Nat.lt_pow_self hb), ?_⟩
    rw [shift, Nat.add_sub_of_le le]
  obtain ⟨k,hk,gt,eq⟩ := all 0 (Nat.zero_le _)
  exact ⟨Q, prime, (gt.trans (outputLarge (j := 0) hp hk)).trans_eq eq, all⟩

theorem main : H1 → H2 → OMA.R_oeis_a085398_R1.H2 := by
  intro test cofinal p j hp _ _
  obtain ⟨Q,prime,_,all⟩ := simultaneous test cofinal hp j 0
  obtain ⟨k,hk,_,eq⟩ := all j le_rfl
  exact ⟨k,hk,by rwa [eq]⟩

/-- Cofinality on primitive bases is necessary as well as sufficient.
The restriction to indices above 22 disappears in the reformulation. -/
theorem equivalence : OMA.R_oeis_a085398_R1.H2 ↔ H2 := by
  refine ⟨?_, main localTest⟩
  intro h p hp L
  let j := L + 22
  have size : 22 < p^(j+1) :=
    lt_of_le_of_lt (by dsimp [j]; omega : 22 ≤ j+1) (Nat.lt_pow_self hp.one_lt)
  obtain ⟨k,hk,prime⟩ := h p j hp (by dsimp [j]; omega) size
  obtain ⟨t,b,hb,free,_,out⟩ := normalize hp k j hk prime
  exact ⟨j+t,b,by dsimp [j]; omega,hb,free,(localTest p (j+t) b hp hb).mp out⟩

/-- Thus the proper prime power step would also imply the prime step. -/
theorem primeBranch (h : OMA.R_oeis_a085398_R1.H2) : OMA.R_oeis_a085398_R1.H1 := by
  intro p hp _
  obtain ⟨Q,prime,_,all⟩ := simultaneous localTest (equivalence.mp h) hp 0 0
  obtain ⟨k,hk,_,eq⟩ := all 0 le_rfl
  simp only [pow_zero, pow_one] at eq
  exact ⟨k,hk,by rwa [eq]⟩

/-- The mixed-index step and the proper prime power step suffice for
the entire OEIS question. -/
theorem combine (h : OMA.R_oeis_a085398_R1.H2) (mixed : OMA.R_oeis_a085398_R1.H3) :
    type_of% @OMA.S_oeis_a085398.main :=
  OMA.R_oeis_a085398_R1.main (primeBranch h) h mixed

/-- If a least input at level j is obtained by lowering a witness
from level j+t, that witness is itself least at its level. -/
theorem liftLeast {p j t b : ℕ} (hp : p.Prime) (hb : 1 < b)
    (h : IsLeast {x : ℕ | 1 < x ∧ (∑ i ∈ range p, (x^(p^j))^i).Prime} (b^(p^t))) :
    IsLeast {x : ℕ | 1 < x ∧ (∑ i ∈ range p, (x^(p^(j+t)))^i).Prime} b := by
  refine ⟨⟨hb, by rw [← shift]; exact h.1.2⟩, ?_⟩
  rintro x ⟨hx, prime⟩
  have hpow : b^(p^t) ≤ x^(p^t) :=
    h.2 ⟨hx.trans_le (Nat.le_pow (pow_pos hp.pos t)), by rwa [shift]⟩
  exact le_of_not_gt fun lt => hpow.not_gt (Nat.pow_lt_pow_left lt (pow_pos hp.pos _).ne')

/-- Every existing least base comes from a primitive least base.
Even the levels that need inspection for this given base are bounded. -/
theorem firstPrimitive {p j k : ℕ} (hp : p.Prime)
    (h : IsLeast {x : ℕ | 1 < x ∧ (∑ i ∈ range p, (x^(p^j))^i).Prime} k) :
    ∃ t b : ℕ, t < k ∧ 2^(p^t) ≤ k ∧ k = b^(p^t) ∧ (∀ a d : ℕ, 1 < d → b ≠ a^d) ∧
      IsLeast {x : ℕ | 1 < x ∧ (∑ i ∈ range p, (x^(p^(j+t)))^i).Prime} b := by
  obtain ⟨t,b,hb,free,eq,_⟩ := normalize hp k j h.1.1 h.1.2
  have lt : t < p^t := Nat.lt_pow_self hp.one_lt
  subst k
  exact ⟨t,b,lt.trans (Nat.lt_pow_self hb),Nat.pow_le_pow_left hb _,rfl,free,
    liftLeast hp hb h⟩

/-- For any two adjacent defined entries, equality in the upper bound
is equivalent to the smaller-index entry being a proper power. -/
theorem adjacent {p j a b : ℕ} (hp : p.Prime)
    (ha : IsLeast {x : ℕ | 1 < x ∧ (∑ i ∈ range p, (x^(p^j))^i).Prime} a)
    (hb : IsLeast {x : ℕ | 1 < x ∧ (∑ i ∈ range p, (x^(p^(j+1)))^i).Prime} b) :
    a ≤ b^p ∧ (a = b^p ↔ ∃ u d : ℕ, 1 < d ∧ a = u^d) := by
  have le : a ≤ b^p := by
    have pow : a ≤ b^(p^1) := ha.2
      ⟨hb.1.1.trans_le (Nat.le_pow (pow_pos hp.pos 1)), by rw [shift]; exact hb.1.2⟩
    simpa using pow
  refine ⟨le, fun eq => ⟨b,p,hp.one_lt,eq⟩, ?_⟩
  rintro ⟨u,d,hd,eq⟩
  obtain ⟨q,v,hq,hv,_,e⟩ := splitPower ha.1.1 fun free => free u d hd eq
  have prime := ha.1.2
  rw [e] at prime
  have same := onlyExponent hp hv hq prime
  subst q
  have h : b ≤ v := hb.2 ⟨hv, by rw [← shift]; simpa only [pow_one] using prime⟩
  exact le.antisymm ((Nat.pow_le_pow_left h p).trans_eq e.symm)

/-- Arbitrarily far along each tower there must be a level at which
the actual least witness is primitive, if every requested level succeeds. -/
theorem cofinalMinima (h : OMA.R_oeis_a085398_R1.H2) {p : ℕ} (hp : p.Prime) (L : ℕ) :
    ∃ j b : ℕ, L ≤ j ∧ (∀ a d : ℕ, 1 < d → b ≠ a^d) ∧
      IsLeast {x : ℕ | 1 < x ∧ (∑ i ∈ range p, (x^(p^j))^i).Prime} b := by
  classical
  obtain ⟨Q,prime,_,all⟩ := simultaneous localTest (equivalence.mp h) hp L 0
  have ex : ∃ k : ℕ, 1 < k ∧ (∑ i ∈ range p, (k^(p^L))^i).Prime := by
    obtain ⟨k,hk,_,eq⟩ := all L le_rfl
    exact ⟨k,hk,by rwa [eq]⟩
  obtain ⟨t,b,_,_,_,free,least⟩ :=
    firstPrimitive (j := L) (k := Nat.find ex) hp
      ⟨Nat.find_spec ex, fun _ h' => Nat.find_min' ex h'⟩
  exact ⟨L+t,b,Nat.le_add_right L t,free,least⟩

/-- Evaluate a Lucas test with t hexadecimal digits. The small powers
and remainders are reduced by the kernel. -/
lemma lucasTest (p a t n : ℕ) (sz : n < 16^t) :
    ((a : ZMod p)^n = 1) ↔
    (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun _ f e => ((f (e/16))^16 * a^(e%16)) % p) t n) % p = 1 % p := by
  have eval : ∀ t n : ℕ, n < 16^t →
      (a : ZMod p)^n =
      ((Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
        (fun _ f e => ((f (e/16))^16 * a^(e%16)) % p) t n : ℕ) : ZMod p) := by
    intro k
    induction k with
    | zero =>
      intro m h
      rw [pow_zero] at h
      rw [show m = 0 by omega, pow_zero]
      exact Nat.cast_one.symm
    | succ k ih =>
      intro m h
      have lt : m/16 < 16^k := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rwa [← pow_succ])
      simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ← ih (m/16) lt]
      rw [← pow_mul, ← pow_add, Nat.div_add_mod' m 16]
  rw [eval t n sz]
  simpa only [Nat.cast_one, Nat.ModEq] using
    (ZMod.natCast_eq_natCast_iff
      (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
        (fun _ f e => ((f (e/16))^16 * a^(e%16)) % p) t n) 1 p)

lemma prime25 : Nat.Prime 705429635566498619547944801 := by
  apply lucas_primality _ ((12 : ℕ) : ZMod 705429635566498619547944801)
  · exact (lucasTest _ _ 23 _ (by decide)).mpr (by decide +kernel)
  intro q hq dv
  rw [show 705429635566498619547944801 - 1 =
      2^5 * (5^2 * (11^5 * (23^1 * (97^1 * (181^1 * (401^1 * (150901^1 * (224071^1)))))))) by decide] at dv
  have take {r k : ℕ} (hr : r.Prime) (d : q ∣ r^k) : q = r :=
    (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow d)
  simp only [hq.dvd_mul] at dv
  have split : q = 2 ∨ q = 5 ∨ q = 11 ∨ q = 23 ∨ q = 97 ∨ q = 181 ∨ q = 401 ∨ q = 150901 ∨ q = 224071 := by
    rcases dv with d|d|d|d|d|d|d|d|d
    · left; exact take (by norm_num : Nat.Prime 2) d
    · right; left; exact take (by norm_num : Nat.Prime 5) d
    · right; right; left; exact take (by norm_num : Nat.Prime 11) d
    · right; right; right; left; exact take (by norm_num : Nat.Prime 23) d
    · right; right; right; right; left; exact take (by norm_num : Nat.Prime 97) d
    · right; right; right; right; right; left; exact take (by norm_num : Nat.Prime 181) d
    · right; right; right; right; right; right; left; exact take (by norm_num : Nat.Prime 401) d
    · right; right; right; right; right; right; right; left; exact take (by norm_num : Nat.Prime 150901) d
    · right; right; right; right; right; right; right; right; exact take (by norm_num : Nat.Prime 224071) d
  rcases split with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact mt (lucasTest _ _ 23 _ (by decide)).mp (by decide +kernel)

lemma prime49 : Nat.Prime 4432676798593 := by
  apply lucas_primality _ ((5 : ℕ) : ZMod 4432676798593)
  · exact (lucasTest _ _ 11 _ (by decide)).mpr (by decide +kernel)
  intro q hq dv
  rw [show 4432676798593 - 1 =
      2^7 * (3^2 * (7^2 * (43^1 * (337^1 * (5419^1))))) by decide] at dv
  have take {r k : ℕ} (hr : r.Prime) (d : q ∣ r^k) : q = r :=
    (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow d)
  simp only [hq.dvd_mul] at dv
  have split : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 43 ∨ q = 337 ∨ q = 5419 := by
    rcases dv with d|d|d|d|d|d
    · left; exact take (by norm_num : Nat.Prime 2) d
    · right; left; exact take (by norm_num : Nat.Prime 3) d
    · right; right; left; exact take (by norm_num : Nat.Prime 7) d
    · right; right; right; left; exact take (by norm_num : Nat.Prime 43) d
    · right; right; right; right; left; exact take (by norm_num : Nat.Prime 337) d
    · right; right; right; right; right; exact take (by norm_num : Nat.Prime 5419) d
  rcases split with rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact mt (lucasTest _ _ 11 _ (by decide)).mp (by decide +kernel)

lemma prime64 : Nat.Prime 185302018885184100000000000000000000000000000001 := by
  apply lucas_primality _ ((11 : ℕ) : ZMod 185302018885184100000000000000000000000000000001)
  · exact (lucasTest _ _ 40 _ (by decide)).mpr (by decide +kernel)
  intro q hq dv
  rw [show 185302018885184100000000000000000000000000000001 - 1 =
      2^32 * (3^32 * (5^32)) by decide] at dv
  have take {r k : ℕ} (hr : r.Prime) (d : q ∣ r^k) : q = r :=
    (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow d)
  simp only [hq.dvd_mul] at dv
  have split : q = 2 ∨ q = 3 ∨ q = 5 := by
    rcases dv with d|d|d
    · left; exact take (by norm_num : Nat.Prime 2) d
    · right; left; exact take (by norm_num : Nat.Prime 3) d
    · right; right; exact take (by norm_num : Nat.Prime 5) d
  rcases split with rfl|rfl|rfl <;>
    exact mt (lucasTest _ _ 40 _ (by decide)).mp (by decide +kernel)

lemma proper {d Q : ℕ} (small : 1 < d) (lt : d < Q) (dv : d ∣ Q) : ¬Q.Prime := by
  intro prime
  exact (Nat.dvd_prime prime).mp dv |>.elim small.ne' lt.ne

/-- All earlier inputs for index 25 have a certified proper divisor. -/
lemma early25 {k : ℕ} (lo : 1 < k) (hi : k < 22) :
    ¬ (∑ i ∈ range 5, (k^(5^1))^i).Prime := by
  let ds : List ℕ := [601,8951,251,101,5,2551,601,151,21401,5,303551,701,110256001,
    46751,5,2551,602401,101,151,5]
  have table : ∀ i : Fin 20,
      let x := i.val + 2
      let d := ds[i.val]?.getD 1
      let Q := 1 + x^5 + (x^5)^2 + (x^5)^3 + (x^5)^4
      1 < d ∧ d < Q ∧ d ∣ Q := by
    unfold ds
    decide +kernel
  obtain ⟨s,t,u⟩ := table ⟨k-2,by omega⟩
  simp only [Nat.sub_add_cancel lo] at t u
  simpa only [sum_range_succ, sum_range_zero, pow_zero, zero_add, pow_one] using proper s t u

/-- All earlier inputs for index 64 have a certified proper divisor. -/
lemma early64 {k : ℕ} (lo : 1 < k) (hi : k < 30) :
    ¬ (∑ i ∈ range 2, (k^(2^5))^i).Prime := by
  let ds : List ℕ := [641,2,274177,2,2753,2,641,2,19841,2,769,2,7489,2,
    59649589127497217,2,254209,2,193,2,257,2,449,2,128134849,2,7734913,2]
  have table : ∀ i : Fin 28,
      let x := i.val + 2
      let d := ds[i.val]?.getD 1
      let Q := 1 + x^(2^5)
      1 < d ∧ d < Q ∧ d ∣ Q := by
    unfold ds
    decide +kernel
  obtain ⟨s,t,u⟩ := table ⟨k-2,by omega⟩
  simp only [Nat.sub_add_cancel lo] at t u
  simpa only [sum_range_succ, sum_range_zero, pow_zero, zero_add, pow_one] using proper s t u

theorem least25 :
    IsLeast {x : ℕ | 1 < x ∧ (∑ i ∈ range 5, (x^(5^1))^i).Prime} 22 := by
  refine ⟨⟨by decide, ?_⟩, ?_⟩
  · rw [show (∑ i ∈ range 5, ((22 : ℕ)^(5^1))^i) = 705429635566498619547944801 by
      norm_num [sum_range_succ]]
    exact prime25
  · rintro x ⟨lo,prime⟩
    exact le_of_not_gt fun lt => early25 lo lt prime

theorem least27 :
    IsLeast {x : ℕ | 1 < x ∧ (∑ i ∈ range 3, (x^(3^2))^i).Prime} 2 := by
  refine ⟨⟨by decide, ?_⟩, ?_⟩
  · rw [show (∑ i ∈ range 3, ((2 : ℕ)^(3^2))^i) = 262657 by
      norm_num [sum_range_succ]]
    norm_num
  · exact fun _ h => h.1

theorem least32 :
    IsLeast {x : ℕ | 1 < x ∧ (∑ i ∈ range 2, (x^(2^4))^i).Prime} 2 := by
  refine ⟨⟨by decide, ?_⟩, ?_⟩
  · rw [show (∑ i ∈ range 2, ((2 : ℕ)^(2^4))^i) = 65537 by
      norm_num [sum_range_succ]]
    norm_num
  · exact fun _ h => h.1

theorem least49 :
    IsLeast {x : ℕ | 1 < x ∧ (∑ i ∈ range 7, (x^(7^1))^i).Prime} 2 := by
  refine ⟨⟨by decide, ?_⟩, ?_⟩
  · rw [show (∑ i ∈ range 7, ((2 : ℕ)^(7^1))^i) = 4432676798593 by
      norm_num [sum_range_succ]]
    exact prime49
  · exact fun _ h => h.1

theorem least64 :
    IsLeast {x : ℕ | 1 < x ∧ (∑ i ∈ range 2, (x^(2^5))^i).Prime} 30 := by
  refine ⟨⟨by decide, ?_⟩, ?_⟩
  · rw [show (∑ i ∈ range 2, ((30 : ℕ)^(2^5))^i) = 185302018885184100000000000000000000000000000001 by
      norm_num [sum_range_succ]]
    exact prime64
  · rintro x ⟨lo,prime⟩
    exact le_of_not_gt fun lt => early64 lo lt prime

lemma aux81 : Nat.Prime 7101932659132249 := by
  apply lucas_primality _ ((17 : ℕ) : ZMod 7101932659132249)
  · exact (lucasTest _ _ 14 _ (by decide)).mpr (by decide +kernel)
  intro q hq dv
  rw [show 7101932659132249 - 1 =
      2^3 * (3^3 * (7^1 * (15376001^1 * (305479^1)))) by decide] at dv
  have take {r k : ℕ} (hr : r.Prime) (d : q ∣ r^k) : q = r :=
    (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow d)
  simp only [hq.dvd_mul] at dv
  have split : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 15376001 ∨ q = 305479 := by
    rcases dv with d|d|d|d|d
    · left; exact take (by norm_num : Nat.Prime 2) d
    · right; left; exact take (by norm_num : Nat.Prime 3) d
    · right; right; left; exact take (by norm_num : Nat.Prime 7) d
    · right; right; right; left; exact take (by norm_num : Nat.Prime 15376001) d
    · right; right; right; right; exact take (by norm_num : Nat.Prime 305479) d
  rcases split with rfl|rfl|rfl|rfl|rfl <;>
    exact mt (lucasTest _ _ 14 _ (by decide)).mp (by decide +kernel)

lemma prime81 : Nat.Prime 251097226443098886970664441840231990201201851332912023687544574398706423 := by
  apply lucas_primality _ ((5 : ℕ) : ZMod 251097226443098886970664441840231990201201851332912023687544574398706423)
  · exact (lucasTest _ _ 60 _ (by decide)).mpr (by decide +kernel)
  intro q hq dv
  rw [show 251097226443098886970664441840231990201201851332912023687544574398706423 - 1 =
      2^1 * (3^27 * (7^27 * (11^1 * (19^1 * (37^1 * (199^1 * (421^1 * (613^1 * (5077^1 * (17497^1 * (7101932659132249^1))))))))))) by decide] at dv
  have take {r k : ℕ} (hr : r.Prime) (d : q ∣ r^k) : q = r :=
    (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow d)
  simp only [hq.dvd_mul] at dv
  have split : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 11 ∨ q = 19 ∨ q = 37 ∨ q = 199 ∨ q = 421 ∨ q = 613 ∨ q = 5077 ∨ q = 17497 ∨ q = 7101932659132249 := by
    rcases dv with d|d|d|d|d|d|d|d|d|d|d|d
    · left; exact take (by norm_num : Nat.Prime 2) d
    · right; left; exact take (by norm_num : Nat.Prime 3) d
    · right; right; left; exact take (by norm_num : Nat.Prime 7) d
    · right; right; right; left; exact take (by norm_num : Nat.Prime 11) d
    · right; right; right; right; left; exact take (by norm_num : Nat.Prime 19) d
    · right; right; right; right; right; left; exact take (by norm_num : Nat.Prime 37) d
    · right; right; right; right; right; right; left; exact take (by norm_num : Nat.Prime 199) d
    · right; right; right; right; right; right; right; left; exact take (by norm_num : Nat.Prime 421) d
    · right; right; right; right; right; right; right; right; left; exact take (by norm_num : Nat.Prime 613) d
    · right; right; right; right; right; right; right; right; right; left; exact take (by norm_num : Nat.Prime 5077) d
    · right; right; right; right; right; right; right; right; right; right; left; exact take (by norm_num : Nat.Prime 17497) d
    · right; right; right; right; right; right; right; right; right; right; right; exact take aux81 d
  rcases split with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact mt (lucasTest _ _ 60 _ (by decide)).mp (by decide +kernel)

lemma early81 {k : ℕ} (lo : 1 < k) (hi : k < 21) :
    ¬ (∑ i ∈ range 3, (k^(3^3))^i).Prime := by
  let ds : List ℕ := [2593,3889,3,4861,27767002339,3,487,163,3,139026457,5937949,
    3,163,163,3,6770748529,487,3,150773239]
  have table : ∀ i : Fin 19,
      let x := i.val + 2
      let d := ds[i.val]?.getD 1
      let Q := 1 + x^(3^3) + (x^(3^3))^2
      1 < d ∧ d < Q ∧ d ∣ Q := by
    unfold ds
    decide +kernel
  obtain ⟨s,t,u⟩ := table ⟨k-2,by omega⟩
  simp only [Nat.sub_add_cancel lo] at t u
  simpa only [sum_range_succ, sum_range_zero, pow_zero, zero_add, pow_one] using proper s t u

theorem least81 :
    IsLeast {x : ℕ | 1 < x ∧ (∑ i ∈ range 3, (x^(3^3))^i).Prime} 21 := by
  refine ⟨⟨by decide, ?_⟩, ?_⟩
  · rw [show (∑ i ∈ range 3, ((21 : ℕ)^(3^3))^i) = 251097226443098886970664441840231990201201851332912023687544574398706423 by
      norm_num [sum_range_succ]]
    exact prime81
  · rintro x ⟨lo,prime⟩
    exact le_of_not_gt fun lt => early81 lo lt prime

/-- In particular, the entire part of the assigned step through 120
is settled without either reduction hypothesis. -/
theorem through120 (p j : ℕ) (hp : p.Prime) (hj : 1 ≤ j) (lo : 22 < p^(j+1))
    (hi : p^(j+1) ≤ 120) :
    ∃ k : ℕ, 1 < k ∧ (∑ i ∈ range p, (k ^ (p ^ j)) ^ i).Prime := by
  have pb : p ≤ 10 := by
    have h := (Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ j+1)).trans hi
    nlinarith
  have jb : j ≤ 5 := by
    by_contra! gt
    have a := Nat.pow_le_pow_left hp.two_le (j+1)
    have z := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ j+1)
    have := z.trans (a.trans hi)
    norm_num at this
  have cases : (p=5 ∧ j=1) ∨ (p=3 ∧ j=2) ∨ (p=2 ∧ j=4) ∨
      (p=7 ∧ j=1) ∨ (p=2 ∧ j=5) ∨ (p=3 ∧ j=3) := by
    have pp : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
      interval_cases p <;> first | decide | norm_num at hp
    rcases pp with rfl|rfl|rfl|rfl <;> interval_cases j <;>
      first | decide | (norm_num at lo; done) | norm_num at hi
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨22,least25.1⟩
  · exact ⟨2,least27.1⟩
  · exact ⟨2,least32.1⟩
  · exact ⟨2,least49.1⟩
  · exact ⟨30,least64.1⟩
  · exact ⟨21,least81.1⟩

/-- The range through 120 can also be removed directly, without
changing the shape of the remaining geometric sums. -/
theorem above120 (h : ∀ p j : ℕ, p.Prime → 1 ≤ j → 120 < p^(j+1) →
    ∃ k : ℕ, 1 < k ∧ (∑ i ∈ range p, (k ^ (p ^ j)) ^ i).Prime) :
    OMA.R_oeis_a085398_R1.H2 := by
  intro p j hp hj lo
  rcases le_or_gt (p^(j+1)) 120 with small|large
  · exact through120 p j hp hj lo small
  · exact h p j hp hj large

end OMA.R_oeis_a085398_R1_H2_R1
