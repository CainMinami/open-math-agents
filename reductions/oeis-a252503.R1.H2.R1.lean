import OMAReductions.R_oeis_a252503_R1
import Mathlib

/-!
# A252503 on odd indices: recovering all prime values from an order sieve

For odd n > 1 we need only primes 1 mod 2n and at most one exception,
the largest prime divisor of n. Even for prime powers, a fixed sieve
leaves infinitely many prime inputs. We show that every prime-valued
input occurs at a jump of the least survivor, and identify the successful
jumps by a size test. A monotone iteration either stops at the first witness or
escapes with an explicit lower bound.
-/

-- Credit: @kumagi
-- Source: https://oeis.org/A252503
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/424659
-- Extends my even-index sieve to a different set of moduli.
namespace OMA.R_oeis_a252503_R1_H2_R1
open Polynomial

/-- Existence of the least surviving prime input for each fixed cutoff. -/
def H1 : Prop := ∀ n : ℕ, Odd n → 1 < n →
    ∃ P : ℕ → ℕ, ∀ B : ℕ, IsLeast
      {p : ℕ | p.Prime ∧ ∀ q : ℕ, q.Prime → q ≤ B →
      (2*n ∣ q-1 ∨ (q ∣ n ∧ ∀ s : ℕ, s.Prime → s ∣ n → s ≤ q)) →
      orderOf (p : ZMod q) ≠ n / q ^ n.factorization q} (P B)

/-- A single upper bound for the least survivor at a prescribed cutoff.
No search for a jump index or for the output prime is required. -/
def H2 : Prop := ∀ n : ℕ, Odd n → 1 < n →
    ∀ P : ℕ → ℕ, (∀ B : ℕ, IsLeast
      {p : ℕ | p.Prime ∧ ∀ q : ℕ, q.Prime → q ≤ B →
      (2*n ∣ q-1 ∨ (q ∣ n ∧ ∀ s : ℕ, s.Prime → s ∣ n → s ≤ q)) →
      orderOf (p : ZMod q) ≠ n / q ^ n.factorization q} (P B)) →
    ∃ X : ℕ, 2 ≤ X ∧
      P (if X = 2 then ((cyclotomic n ℤ).eval 2).natAbs.sqrt
         else (X+1)^(n.totient/2)) ≤ X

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

/-- Apart from the largest prime divisor of n, only the progression
1 mod 2n can contribute. This includes indices with repeated factors. -/
theorem possible {n q : ℕ} (ho : Odd n) (hn : 1 < n) (hq : q.Prime)
    (hd : n / q ^ n.factorization q ∣ q - 1) :
    (2*n ∣ q-1 ∨ (q ∣ n ∧ ∀ s : ℕ, s.Prime → s ∣ n → s ≤ q)) := by
  have pos := hq.one_lt
  by_cases d : q ∣ n
  · refine Or.inr ⟨d, ?_⟩
    intro s hs h
    have hs' : s ∣ q ^ n.factorization q * (n / q ^ n.factorization q) := by
      rwa [Nat.ordProj_mul_ordCompl_eq_self]
    rcases hs.dvd_mul.mp hs' with a|a
    · exact ((Nat.prime_dvd_prime_iff_eq hs hq).mp (hs.dvd_of_dvd_pow a)).le
    · have := Nat.le_of_dvd (by omega : 0 < q-1) (a.trans hd)
      omega
  · rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd n hq).mpr (Or.inr d)] at hd
    left
    apply (Nat.coprime_two_left.mpr ho).mul_dvd_of_dvd_of_dvd _ hd
    have := Nat.le_of_dvd (by omega : 0 < q-1) hd
    rcases hq.eq_two_or_odd with e|e <;> omega

theorem sieve {n p B : ℕ} (ho : Odd n) (hn : 1 < n) :
    (∀ q : ℕ, q.Prime → q ≤ B → (2*n ∣ q-1 ∨ (q ∣ n ∧ ∀ s : ℕ, s.Prime → s ∣ n → s ≤ q)) →
      orderOf (p : ZMod q) ≠ n / q ^ n.factorization q) ↔
    ∀ q : ℕ, q.Prime → q ≤ B → ¬q ∣ ((cyclotomic n ℤ).eval (p : ℤ)).natAbs := by
  have pos := Nat.zero_lt_of_lt hn
  constructor
  · exact fun h q hq le dv => h q hq le (possible ho hn hq (eligible pos hq dv))
      ((factor_iff pos hq).mp dv)
  · exact fun h q hq le _ eq => h q hq le ((factor_iff pos hq).mpr eq)

/-- Primes congruent to -1 avoid every forbidden class simultaneously.
Unlike the class 1, this also works for odd prime powers. -/
theorem unbounded {n : ℕ} (ho : Odd n) (hn : 1 < n) (B L : ℕ) :
    ∃ p : ℕ, L < p ∧ p ∈ {p : ℕ | p.Prime ∧ ∀ q : ℕ, q.Prime → q ≤ B →
      (2*n ∣ q-1 ∨ (q ∣ n ∧ ∀ s : ℕ, s.Prime → s ∣ n → s ≤ q)) →
      orderOf (p : ZMod q) ≠ n / q ^ n.factorization q} := by
  have : NeZero B.factorial := ⟨(Nat.factorial_pos B).ne'⟩
  obtain ⟨p, lt, hp, mod⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    (show IsUnit (-1 : ZMod B.factorial) from isUnit_one.neg) L
  refine ⟨p, lt, hp, ?_⟩
  intro q hq le _ eq
  have c : (p : ZMod q) = -1 := by
    simpa only [map_natCast, map_neg, map_one] using congrArg (ZMod.castHom (Nat.dvd_factorial hq.pos le) (ZMod q)) mod
  rw [c] at eq
  by_cases h : q = 2
  · subst q
    have nd : ¬2 ∣ n := by have := Nat.odd_iff.mp ho; omega
    rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd n Nat.prime_two).mpr (Or.inr nd),
      show (-1 : ZMod 2) = 1 by decide, orderOf_one] at eq
    omega
  · have : Fact (2 < q) := ⟨by have := hq.two_le; omega⟩
    have odd := ho.of_dvd_nat (Nat.ordCompl_dvd n q)
    have pow := pow_orderOf_eq_one (-1 : ZMod q)
    rw [eq, odd.neg_one_pow] at pow
    exact ZMod.neg_one_ne_one pow

theorem least : H1 := by
  classical
  intro n ho hn
  have h (B : ℕ) : ∃ p : ℕ, p ∈ {p : ℕ | p.Prime ∧ ∀ q : ℕ, q.Prime → q ≤ B →
      (2*n ∣ q-1 ∨ (q ∣ n ∧ ∀ s : ℕ, s.Prime → s ∣ n → s ≤ q)) →
      orderOf (p : ZMod q) ≠ n / q ^ n.factorization q} := by
    obtain ⟨p, _, hp⟩ := unbounded ho hn B 0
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

lemma distance {a b : ℝ} (ha : 1 < a) (lt : a < b) {z : ℂ} (hz : ‖z‖ = 1) :
    0 < ‖(a : ℂ) - z‖ ∧ ‖(a : ℂ) - z‖ < ‖(b : ℂ) - z‖ := by
  have re : z.re ≤ 1 := (Complex.re_le_norm z).trans_eq hz
  constructor
  · have h := norm_sub_norm_le (a : ℂ) z
    rw [hz, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h
    linarith
  · have s : ‖(a : ℂ) - z‖^2 < ‖(b : ℂ) - z‖^2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im]
      nlinarith [mul_pos (sub_pos.mpr lt) (show 0 < a+b-2*z.re by linarith)]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) s

/-- Strict growth on the entire real interval (1,∞). -/
theorem growth {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 1 < a) (lt : a < b) :
    eval a (cyclotomic n ℝ) < eval b (cyclotomic n ℝ) := by
  let ζ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  have e (t : ℝ) (ht : 1 < t) :
      ‖eval (t : ℂ) (cyclotomic n ℂ)‖ = eval t (cyclotomic n ℝ) := by
    have m := cyclotomic.eval_apply t n (algebraMap ℝ ℂ)
    change eval (t : ℂ) (cyclotomic n ℂ) = ((eval t (cyclotomic n ℝ) : ℝ) : ℂ) at m
    rw [m, Complex.norm_real, Real.norm_of_nonneg (cyclotomic_pos' n ht).le]
  rw [← e a ha, ← e b (ha.trans lt), cyclotomic_eq_prod_X_sub_primitiveRoots hζ]
  simp only [eval_prod, eval_sub, eval_X, eval_C, norm_prod]
  have z (w : ℂ) (hw : w ∈ primitiveRoots n ℂ) := distance ha lt
    (((mem_primitiveRoots hn).mp hw).norm'_eq_one hn.ne')
  exact Finset.prod_lt_prod_of_nonempty (fun w hw => (z w hw).1)
    (fun w hw => (z w hw).2) ⟨ζ, (mem_primitiveRoots hn).mpr hζ⟩

theorem strictValues {n a b : ℕ} (hn : 0 < n) (ha : 1 < a) (lt : a < b) :
    ((cyclotomic n ℤ).eval (a : ℤ)).natAbs < ((cyclotomic n ℤ).eval (b : ℤ)).natAbs := by
  have h := growth hn (show 1 < (a : ℝ) by exact_mod_cast ha)
    (show (a : ℝ) < b by exact_mod_cast lt)
  have m (p : ℕ) := cyclotomic.eval_apply (p : ℤ) n (Int.castRingHom ℝ)
  simp only [Int.coe_castRingHom, Int.cast_natCast] at m
  rw [m a, m b] at h
  apply Int.natAbs_lt_natAbs_of_nonneg_of_lt
    (cyclotomic_pos' n (show 1 < (a : ℤ) by exact_mod_cast ha)).le
  exact_mod_cast h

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
theorem witness {n p r : ℕ} (ho : Odd n) (hn : 1 < n) (hp : p.Prime)
    (clean : ∀ q : ℕ, q.Prime → q ≤ r-1 → (2*n ∣ q-1 ∨ (q ∣ n ∧ ∀ s : ℕ, s.Prime → s ∣ n → s ≤ q)) →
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
  exact (sieve ho hn).mp clean _ (Nat.minFac_prime big.ne')
    (by change Q.minFac ≤ r-1; omega) (Nat.minFac_dvd Q)

section
variable {n : ℕ} {P : ℕ → ℕ} (hP : ∀ B : ℕ, IsLeast
      {p : ℕ | p.Prime ∧ ∀ q : ℕ, q.Prime → q ≤ B →
      (2*n ∣ q-1 ∨ (q ∣ n ∧ ∀ s : ℕ, s.Prime → s ∣ n → s ≤ q)) →
      orderOf (p : ZMod q) ≠ n / q ^ n.factorization q} (P B))
include hP

theorem increasing : Monotone P := by
  intro a b le
  apply (hP a).2
  obtain ⟨hp, ok⟩ := (hP b).1
  exact ⟨hp, fun q hq lim => ok q hq (lim.trans le)⟩

/-- From any cutoff B, the least prime factor of the current value is
exactly the next cutoff at which the least surviving input changes. -/
theorem nextJump (ho : Odd n) (hn : 1 < n) (B : ℕ) :
    let r := ((cyclotomic n ℤ).eval (P B : ℤ)).natAbs.minFac
    B < r ∧ P (r-1) = P B ∧ P B < P r := by
  let Q := ((cyclotomic n ℤ).eval (P B : ℤ)).natAbs
  obtain ⟨hp, ok⟩ := (hP B).1
  have hr : Q.minFac.Prime := Nat.minFac_prime (value hn hp).1.ne'
  have lt : B < Q.minFac := by
    by_contra! le
    exact (sieve ho hn).mp ok _ hr le (Nat.minFac_dvd Q)
  refine ⟨lt, le_antisymm ?_ (increasing hP (show B ≤ Q.minFac-1 by omega)), ?_⟩
  · apply (hP (Q.minFac-1)).2
    refine ⟨hp, (sieve ho hn).mpr ?_⟩
    intro q hq b dv
    have : Q.minFac ≤ q := Nat.minFac_le_of_dvd hq.two_le dv
    omega
  · apply lt_of_le_of_ne (increasing hP lt.le)
    intro eq
    have ok' := (sieve ho hn).mp (hP Q.minFac).1.2
    rw [← eq] at ok'
    exact ok' _ hr le_rfl (Nat.minFac_dvd Q)

/-- Each strict jump identifies its modulus without any search. -/
theorem jumpFactor (ho : Odd n) (hn : 1 < n) {r : ℕ} (jump : P (r-1) < P r) :
    ((cyclotomic n ℤ).eval (P (r-1) : ℤ)).natAbs.minFac = r := by
  let s := ((cyclotomic n ℤ).eval (P (r-1) : ℤ)).natAbs.minFac
  obtain ⟨lo, eq, _⟩ := nextJump hP ho hn (r-1)
  change r-1 < s at lo
  change P (s-1) = P (r-1) at eq
  change s = r
  by_contra ne
  have le : r ≤ s-1 := by omega
  exact jump.not_ge ((increasing hP le).trans_eq eq)

/-- Exact interpretation of the quantitative test at a jump.
The jump index itself is the prime output when the test passes. -/
theorem jumpTest (ho : Odd n) (hn : 1 < n) {r : ℕ} (jump : P (r-1) < P r) :
    r.Prime ∧
    ((if P (r-1) = 2 then ((cyclotomic n ℤ).eval 2).natAbs
      else (P (r-1) + 1)^n.totient) < r^2 ↔
      (cyclotomic n ℤ).eval (P (r-1) : ℤ) = (r : ℤ)) := by
  obtain ⟨hp, clean⟩ := (hP (r-1)).1
  have hf := jumpFactor hP ho hn jump
  have hr := Nat.minFac_prime (value hn hp).1.ne'
  rw [hf] at hr
  refine ⟨hr, ?_, ?_⟩
  · intro small
    obtain ⟨q, hq, eq⟩ := witness ho hn hp clean small
    rw [eq, Int.natAbs_natCast, hq.minFac_eq] at hf
    rwa [hf] at eq
  · intro eq
    have hi := (sandwiched hn hp).2
    rwa [eq, Int.natAbs_natCast] at hi

/-- The inputs ever visited by P are exactly the strict records for
the least prime factor of a cyclotomic value along prime inputs. -/
theorem record (ho : Odd n) (hn : 1 < n) {p : ℕ} (hp : p.Prime) :
    (∃ B, P B = p) ↔
    ∀ a : ℕ, a.Prime → a < p →
      ((cyclotomic n ℤ).eval (a : ℤ)).natAbs.minFac <
        ((cyclotomic n ℤ).eval (p : ℤ)).natAbs.minFac := by
  have pass {a B : ℕ} (ha : a.Prime) :
      (∀ q : ℕ, q.Prime → q ≤ B → (2*n ∣ q-1 ∨ (q ∣ n ∧ ∀ s : ℕ, s.Prime → s ∣ n → s ≤ q)) →
        orderOf (a : ZMod q) ≠ n / q ^ n.factorization q) ↔
      B < ((cyclotomic n ℤ).eval (a : ℤ)).natAbs.minFac := by
    rw [sieve ho hn]
    constructor
    · intro ok
      exact lt_of_not_ge fun le => ok _ (Nat.minFac_prime (value hn ha).1.ne') le
        (Nat.minFac_dvd _)
    · intro h q hq le dv
      exact h.not_ge ((Nat.minFac_le_of_dvd hq.two_le dv).trans le)
  constructor
  · rintro ⟨B, rfl⟩ a ha lt
    have hi := (pass hp).mp (hP B).1.2
    by_contra! ge
    exact lt.not_ge ((hP B).2 ⟨ha, (pass ha).mpr (hi.trans_le ge)⟩)
  · intro better
    let r := ((cyclotomic n ℤ).eval (p : ℤ)).natAbs.minFac
    have pos : 0 < r := Nat.minFac_pos _
    have le : P (r-1) ≤ p := (hP (r-1)).2
      ⟨hp, (pass hp).mpr (Nat.sub_lt pos (by decide))⟩
    refine ⟨r-1, le.antisymm (le_of_not_gt ?_)⟩
    intro lt
    obtain ⟨ha, ok⟩ := (hP (r-1)).1
    have lo := (pass ha).mp ok
    have hi := better _ ha lt
    exact (Nat.not_lt_of_ge (Nat.le_sub_one_of_lt hi)) lo

/-- Every prime-valued input appears, since its output is larger than
every previous value and hence every previous least prime factor. -/
theorem allInputs (ho : Odd n) (hn : 1 < n) {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (eq : (cyclotomic n ℤ).eval (p : ℤ) = (r : ℤ)) :
    P (r-1) = p ∧ p < P r := by
  have mr : ((cyclotomic n ℤ).eval (p : ℤ)).natAbs.minFac = r := by
    rw [eq, Int.natAbs_natCast, hr.minFac_eq]
  have found : ∃ B, P B = p := by
    apply (record hP ho hn hp).mpr
    intro a ha lt
    have g := strictValues (Nat.zero_lt_of_lt hn) ha.one_lt lt
    rw [eq, Int.natAbs_natCast] at g
    rw [mr]
    exact lt_of_le_of_lt (Nat.minFac_le (Nat.zero_lt_of_lt (value hn ha).1)) g
  obtain ⟨B, h⟩ := found
  have hj := nextJump hP ho hn B
  dsimp only at hj
  rw [h, mr] at hj
  exact hj.2

/-- The graph of prime-valued inputs is exactly the graph obtained by
reading off the input immediately before each successful jump. -/
theorem graph (ho : Odd n) (hn : 1 < n) (p r : ℕ) :
    (p.Prime ∧ r.Prime ∧ (cyclotomic n ℤ).eval (p : ℤ) = (r : ℤ)) ↔
    (P (r-1) = p ∧ P (r-1) < P r ∧
      (if P (r-1) = 2 then ((cyclotomic n ℤ).eval 2).natAbs
       else (P (r-1)+1)^n.totient) < r^2) := by
  constructor
  · rintro ⟨hp, hr, eq⟩
    obtain ⟨e, gt⟩ := allInputs hP ho hn hp hr eq
    have jump := e.trans_lt gt
    exact ⟨e, jump, (jumpTest hP ho hn jump).2.mpr (by rwa [e])⟩
  · rintro ⟨rfl, jump, test⟩
    obtain ⟨hr, iff⟩ := jumpTest hP ho hn jump
    exact ⟨(hP (r-1)).1.1, hr, iff.mp test⟩

end

section
variable {n : ℕ} {C : ℕ → ℕ}
    (hc : C = fun x : ℕ => if x = 2 then ((cyclotomic n ℤ).eval 2).natAbs.sqrt
        else (x+1)^(n.totient/2))
include hc

lemma costSquare (ho : Odd n) (hn : 1 < n) {p : ℕ} (hp : p ≠ 2) :
    C p ^ 2 = (p+1)^n.totient := by
  have h := Nat.odd_iff.mp ho
  obtain ⟨m, hm⟩ := Nat.totient_even (by omega : 2 < n)
  rw [hc]
  simp only [if_neg hp, ← pow_mul]
  rw [show n.totient / 2 * 2 = n.totient by omega]

theorem costMono (ho : Odd n) (hn : 1 < n) {x y : ℕ} (hx : 2 ≤ x) (hxy : x ≤ y) : C x ≤ C y := by
  rcases hxy.eq_or_lt with rfl | lt
  · exact le_rfl
  · have ne : y ≠ 2 := by omega
    by_cases eq : x = 2
    · subst x
      have upper := (value hn Nat.prime_two).2.2
      norm_num at upper
      have bound := upper.trans (Nat.pow_le_pow_left (show 3 ≤ y+1 by omega) n.totient)
      rw [← costSquare hc ho hn ne] at bound
      have s := Nat.sqrt_le_sqrt bound
      rw [Nat.sqrt_eq'] at s
      simpa only [hc, if_pos rfl] using s
    · rw [hc]
      simp only [if_neg eq, if_neg ne]
      exact Nat.pow_le_pow_left (by omega) _

lemma cost_lt_value (ho : Odd n) (hn : 1 < n) {p : ℕ} (hp : p.Prime) :
    C p < ((cyclotomic n ℤ).eval (p : ℤ)).natAbs := by
  by_cases e : p = 2
  · subst p
    simpa [hc] using Nat.sqrt_lt_self (value hn Nat.prime_two).1
  · have h := (sandwiched hn hp).2
    rw [if_neg e, ← costSquare hc ho hn e] at h
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h

variable {P : ℕ → ℕ} (hP : ∀ B : ℕ, IsLeast
      {p : ℕ | p.Prime ∧ ∀ q : ℕ, q.Prime → q ≤ B →
      (2*n ∣ q-1 ∨ (q ∣ n ∧ ∀ s : ℕ, s.Prime → s ∣ n → s ≤ q)) →
      orderOf (p : ZMod q) ≠ n / q ^ n.factorization q} (P B))
include hP

/-- A single non-increase gives a prime value at the returned input. -/
theorem hit (ho : Odd n) (hn : 1 < n) {x : ℕ} (stop : P (C x) ≤ x) :
    ∃ r : ℕ, r.Prime ∧ (cyclotomic n ℤ).eval (P (C x) : ℤ) = (r : ℤ) := by
  obtain ⟨hp, pass⟩ := (hP (C x)).1
  have bound := costMono hc ho hn hp.two_le stop
  apply witness (r := C x + 1) ho hn hp (by simpa using pass)
  split
  · rename_i e
    rw [e, hc] at bound
    dsimp only at bound
    apply Nat.sqrt_lt'.mp
    rw [hc]
    exact Nat.lt_succ_of_le bound
  · rename_i e
    rw [← costSquare hc ho hn e]
    exact Nat.pow_lt_pow_left (Nat.lt_succ_of_le bound) (by decide)

/-- Every prime output supplies an upper bound for the iteration. -/
theorem barrier (ho : Odd n) (hn : 1 < n) {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (eq : (cyclotomic n ℤ).eval (p : ℤ) = (r : ℤ)) : P (C p) ≤ p := by
  have lt := cost_lt_value hc ho hn hp
  rw [eq, Int.natAbs_natCast] at lt
  exact (increasing hP (Nat.le_sub_one_of_lt lt)).trans_eq (allInputs hP ho hn hp hr eq).1

/-- Iterate the sieve from 2. Every iterate is a prime and the
sequence is nondecreasing. -/
theorem trajectory (ho : Odd n) (hn : 1 < n) (t : ℕ) :
    let x := (P ∘ C)^[t] 2
    x.Prime ∧ x ≤ P (C x) := by
  induction t with
  | zero => exact ⟨Nat.prime_two, (hP _).1.1.two_le⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(hP _).1.1, increasing hP (costMono hc ho hn ih.1.two_le ih.2)⟩

theorem bounded (ho : Odd n) (hn : 1 < n) {x : ℕ} (hx : 2 ≤ x)
    (stop : P (C x) ≤ x) (t : ℕ) : (P ∘ C)^[t] 2 ≤ x := by
  induction t with
  | zero => exact hx
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact (increasing hP (costMono hc ho hn (trajectory hc hP ho hn t).1.two_le ih)).trans stop

/-- At every time t the sequence has either reached a fixed point
or advanced by at least t. A fixed point stays fixed. -/
theorem progress (ho : Odd n) (hn : 1 < n) (t : ℕ) :
    let x := (P ∘ C)^[t] 2
    P (C x) = x ∨ t+2 ≤ x := by
  induction t with
  | zero => exact Or.inr le_rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    let x := (P ∘ C)^[t] 2
    change P (C (P (C x))) = P (C x) ∨ t+1+2 ≤ P (C x)
    have le : x ≤ P (C x) := (trajectory hc hP ho hn t).2
    rcases le.eq_or_lt with eq|lt
    · left
      exact congrArg (P ∘ C) eq.symm
    · right
      have step : t+2 ≤ x := ih.resolve_left lt.ne'
      omega

/-- Once stationary the iterate equals the least input in the OEIS
definition, even if one started with a bound from a later solution. -/
theorem first (ho : Odd n) (hn : 1 < n) (t : ℕ)
    (fixed : P (C ((P ∘ C)^[t] 2)) = (P ∘ C)^[t] 2) :
    IsLeast {p : ℕ | p.Prime ∧ ∃ r : ℕ, r.Prime ∧
      (cyclotomic n ℤ).eval (p : ℤ) = (r : ℤ)} ((P ∘ C)^[t] 2) := by
  refine ⟨⟨(trajectory hc hP ho hn t).1, ?_⟩, ?_⟩
  · have h := hit hc hP ho hn fixed.le
    rwa [fixed] at h
  · rintro p ⟨hp, r, hr, eq⟩
    exact bounded hc hP ho hn hp.two_le (barrier hc hP ho hn hp hr eq) t

/-- An upper bound X as in H2 suffices to stop within X-2 iterations. -/
theorem deadline (ho : Odd n) (hn : 1 < n) {X : ℕ} (hx : 2 ≤ X)
    (stop : P (C X) ≤ X) :
    P (C ((P ∘ C)^[X-2] 2)) = (P ∘ C)^[X-2] 2 := by
  rcases progress hc hP ho hn (X-2) with h|h
  · exact h
  · apply le_antisymm _ (trajectory hc hP ho hn (X-2)).2
    apply le_trans _ (show X ≤ (P ∘ C)^[X-2] 2 by simpa [Nat.sub_add_cancel hx] using h)
    have b := bounded hc hP ho hn hx stop (X-2+1)
    rw [Function.iterate_succ_apply'] at b
    exact b

end

theorem main : H1 → H2 → OMA.R_oeis_a252503_R1.H2 := by
  intro localSieve size n he hn _
  rcases (show 1 ≤ n by omega).eq_or_lt with h|h
  · subst n
    exact ⟨3, 2, Nat.prime_three, Nat.prime_two, by norm_num [cyclotomic_one]⟩
  have ho : Odd n := Nat.odd_iff.mpr (by omega)
  obtain ⟨P, hP⟩ := localSieve n ho h
  obtain ⟨x, _, stop⟩ := size n ho h P hP
  let C := fun x : ℕ => if x = 2 then ((cyclotomic n ℤ).eval 2).natAbs.sqrt
        else (x+1)^(n.totient/2)
  obtain ⟨r, hr, eq⟩ := hit (C := C) rfl hP ho h (x := x) stop
  exact ⟨P (C x), r, (hP _).1.1, hr, eq⟩

theorem equivalence : OMA.R_oeis_a252503_R1.H2 ↔ H2 := by
  refine ⟨?_, main least⟩
  intro h n ho hn P hP
  have rem := Nat.odd_iff.mp ho
  have allowed (k : ℕ) (hk : 5 < k) : n ≠ 2^k := by
    intro e
    have d : 2 ∣ n := e.symm ▸ dvd_pow_self 2 (by omega : k ≠ 0)
    omega
  obtain ⟨p, r, hp, hr, eq⟩ := h n (by omega) (by omega) allowed
  exact ⟨p, hp.two_le, barrier rfl hP ho hn hp hr eq⟩

end OMA.R_oeis_a252503_R1_H2_R1
