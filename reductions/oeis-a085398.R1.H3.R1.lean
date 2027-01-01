import OMAReductions.R_oeis_a085398_R1
import Mathlib

/-!
# A085398: a finite inclusion-exclusion criterion for mixed indices

The full periods of all intersections of the order conditions are
explicit. Only their incomplete final periods require a count. Products
of moduli larger than the largest possible value may be discarded.
-/

-- Credit: @kumagi
-- Source: https://oeis.org/A085398
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/424659
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/424753
namespace OMA.R_oeis_a085398_R1_H3_R1
open Polynomial Finset

/-- Number of simultaneous obstructions in an initial interval. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ∀ T : Finset ℕ,
    (∀ q ∈ T, q.Prime ∧ n / q ^ n.factorization q ∣ q-1) → ∀ L : ℕ,
    let M := ∏ q ∈ T, q
    let R := ∏ q ∈ T, (n / q ^ n.factorization q).totient
    let hit := fun x : ℕ => ∀ q ∈ T, orderOf (x : ZMod q) = n / q ^ n.factorization q
    Nat.count hit L = L / M * R + Nat.count hit (L % M)

/-- Positivity after removing the two automatic survivors 0 and 1.
The sum includes the empty subset. -/
def H2 : Prop := ∀ n : ℕ, 22 < n → ¬ IsPrimePow n →
    ∃ X : ℕ, 2 ≤ X ∧
    let B := if X = 2 then ((cyclotomic n ℤ).eval 2).natAbs.sqrt
             else (X+1)^(n.totient/2)
    let S := (range (B+1)).filter fun q => q.Prime ∧ n / q ^ n.factorization q ∣ q-1
    2 < ∑ T ∈ S.powerset with (∏ q ∈ T, q) ≤ (X+1)^n.totient,
      let M := ∏ q ∈ T, q
      let R := ∏ q ∈ T, (n / q ^ n.factorization q).totient
      let hit := fun x : ℕ => ∀ q ∈ T, orderOf (x : ZMod q) = n / q ^ n.factorization q
      (-1 : ℤ)^T.card * (((X+1) / M * R + Nat.count hit ((X+1) % M) : ℕ) : ℤ)

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/419997
lemma localCount {n q : ℕ} (hn : 0 < n) [hq : Fact q.Prime]
    (hd : n / q ^ n.factorization q ∣ q-1) :
    Fintype.card {x : ZMod q // orderOf (x : ZMod q) = n / q ^ n.factorization q} =
    (n / q ^ n.factorization q).totient := by
  let m := n / q ^ n.factorization q
  have pos : 0 < m := Nat.ordCompl_pos q hn.ne'
  have e : (univ.filter fun x : ZMod q => orderOf x = m) =
      primitiveRoots m (ZMod q) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_primitiveRoots pos]
    exact ⟨fun h => h ▸ IsPrimitiveRoot.orderOf x, fun h => h.eq_orderOf.symm⟩
  rw [Fintype.card_subtype, e]
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod q)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
  have hg' : IsPrimitiveRoot (g : ZMod q) (q - 1) :=
    IsPrimitiveRoot.coe_units_iff.mpr (hg ▸ IsPrimitiveRoot.orderOf g)
  have hr := hg'.pow (Nat.sub_pos_of_lt hq.out.one_lt) (Nat.div_mul_cancel hd).symm
  exact hr.card_primitiveRoots

lemma residueCard {M : ℕ} [NeZero M] (f : ℕ → Prop) [DecidablePred f] :
    Nat.count f M = Fintype.card {x : ZMod M // f x.val} := by
  rw [Nat.count_eq_card_filter_range, Fintype.card_subtype]
  apply card_bij (fun (x : ℕ) _ => (x : ZMod M))
  · intro x hx
    obtain ⟨lt, ok⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _, by rwa [ZMod.val_natCast_of_lt (mem_range.mp lt)]⟩
  · intro x hx y hy e
    have eq := congrArg ZMod.val e
    rwa [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hx).1),
      ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hy).1)] at eq
  · intro y hy
    exact ⟨y.val, mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt y), (mem_filter.mp hy).2⟩,
      ZMod.natCast_zmod_val y⟩

theorem complete {n : ℕ} (hn : 0 < n) (T : Finset ℕ)
    (ht : ∀ q ∈ T, q.Prime ∧ n / q ^ n.factorization q ∣ q-1) :
    Nat.count (fun x : ℕ => ∀ q ∈ T, orderOf (x : ZMod q) = n / q ^ n.factorization q) (∏ q ∈ T, q) =
      ∏ q ∈ T, (n / q ^ n.factorization q).totient := by
  classical
  let a : T → ℕ := fun q => q.val
  have prime (q : T) : (a q).Prime := (ht q q.property).1
  have fact (q : T) : Fact (a q).Prime := ⟨prime q⟩
  have nz (q : T) : NeZero (a q) := ⟨(prime q).ne_zero⟩
  have co : Pairwise (Function.onFun Nat.Coprime a) := by
    intro i j ne
    exact (Nat.coprime_primes (prime i) (prime j)).mpr (fun h => ne (Subtype.ext h))
  let M := ∏ q, a q
  have : NeZero M := ⟨(prod_pos fun q _ => (prime q).pos).ne'⟩
  have em : (∏ q ∈ T, q) = M := prod_subtype T (fun _ => Iff.rfl) id
  rw [em, residueCard]
  let F := fun (q : T) (x : ZMod (a q)) =>
    orderOf x = n / (a q) ^ n.factorization (a q)
  let E := ZMod.prodEquivPi a co
  have project (x : ZMod M) (q : T) : E x q = (x.val : ZMod (a q)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
    rfl
  have test (x : ZMod M) :
      (∀ q ∈ T, orderOf (x.val : ZMod q) = n / q ^ n.factorization q) ↔
      ∀ q : T, F q (E x q) := by
    simp only [project, F, a, Subtype.forall]
  rw [Fintype.card_congr (Equiv.subtypeEquiv (q := fun y => ∀ i : T, F i (y i)) E.toEquiv test),
      Fintype.card_congr (Equiv.subtypePiEquivPi (p := F)), Fintype.card_pi,
      prod_subtype T (fun _ => Iff.rfl) (fun q => (n / q ^ n.factorization q).totient)]
  apply prod_congr rfl
  intro q _
  exact localCount (q := a q) hn (ht q q.property).2

lemma splitPeriod (f : ℕ → Prop) [DecidablePred f] (M : ℕ)
    (per : ∀ x, f (M+x) ↔ f x) (L : ℕ) :
    Nat.count f L = L / M * Nat.count f M + Nat.count f (L % M) := by
  have step (b : ℕ) : Nat.count f (M+b) = Nat.count f M + Nat.count f b := by
    rw [Nat.count_add, Nat.count_eq_card_filter_range (fun k => f (M+k)),
      Nat.count_eq_card_filter_range f b]
    simp_rw [per]
  have iter (k b : ℕ) :
      Nat.count f (k*M+b) = k * Nat.count f M + Nat.count f b := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, add_comm (k*M), add_assoc, step, ih, Nat.succ_mul]
      omega
  have h := iter (L/M) (L%M)
  rwa [mul_comm (L/M) M, add_comm (M*(L/M)), Nat.mod_add_div] at h

theorem periods : H1 := by
  intro n hn T ht L
  let M := ∏ q ∈ T, q
  have per (x : ℕ) (q : ℕ) (hq : q ∈ T) :
      ((M+x : ℕ) : ZMod q) = (x : ZMod q) := by
    have h : q ∣ M := dvd_prod_of_mem (fun i => i) hq
    rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr h, zero_add]
  dsimp only
  rw [splitPeriod _ M _ L, complete hn T ht]
  intro x
  exact forall_congr' fun q => forall_congr' fun h => by rw [per x q h]

lemma expandSieve (S : Finset ℕ) (L : ℕ) (f : ℕ → ℕ → Prop) [∀ x q, Decidable (f x q)] :
    (Nat.count (fun x => ∀ q ∈ S, ¬f x q) L : ℤ) =
      ∑ T ∈ S.powerset, (-1 : ℤ)^T.card * (Nat.count (fun x => ∀ q ∈ T, f x q) L : ℤ) := by
  have one (x : ℕ) :
      (if ∀ q ∈ S, ¬f x q then (1 : ℤ) else 0) =
        ∑ T ∈ S.powerset, (-1 : ℤ)^T.card * (if ∀ q ∈ T, f x q then 1 else 0) := by
    have h := prod_sub (fun _ => (1 : ℤ)) (fun q => if f x q then 1 else 0) S
    have e (q : ℕ) : (1 : ℤ) - (if f x q then 1 else 0) = if ¬ f x q then 1 else 0 := by
      by_cases t : f x q <;> simp [t]
    simpa only [e, prod_boole, prod_const_one, mul_one] using h
  simp_rw [Nat.count_eq_card_filter_range, ← sum_boole, one, mul_sum]
  rw [sum_comm]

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

lemma value {n p : ℕ} (hn : 1 < n) (hp : 1 < p) :
    let Q := ((cyclotomic n ℤ).eval (p : ℤ)).natAbs
    1 < Q ∧ (Q : ℤ) = (cyclotomic n ℤ).eval (p : ℤ) ∧ Q ≤ (p+1)^n.totient := by
  have one : 1 < (p : ℤ) := by exact_mod_cast hp
  have eq := Int.natAbs_of_nonneg (cyclotomic_pos' n one).le
  refine ⟨lt_of_le_of_lt (by omega : 1 ≤ p-1)
    (sub_one_lt_natAbs_cyclotomic_eval hn hp.ne'), eq, ?_⟩
  have h := cyclotomic_eval_le_add_one_pow_totient
    (show 1 < (p : ℝ) by exact_mod_cast hp) n
  have hmap := cyclotomic.eval_apply (p : ℤ) n (Int.castRingHom ℝ)
  simp only [Int.coe_castRingHom, Int.cast_natCast] at hmap
  rw [hmap, ← eq, Int.cast_natCast] at h
  exact_mod_cast h

lemma sandwiched {n p : ℕ} (hn : 1 < n) (hp : 1 < p) :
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
    have h3 : 3 ≤ p := by omega
    have a : p+1 ≤ (p-1)^2 := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h3
      rw [show 3+j-1 = 2+j by omega]
      nlinarith
    refine ⟨up, lt_of_le_of_lt (Nat.pow_le_pow_left a _) ?_⟩
    rw [← pow_mul, mul_comm, pow_mul]
    exact Nat.pow_lt_pow_left (sub_one_pow_totient_lt_natAbs_cyclotomic_eval hn hp.ne')
      (by decide)

lemma automatic {n q : ℕ} (hn : 1 < n) (mix : ¬ IsPrimePow n) (hq : q.Prime)
    {x : ℕ} (hx : x < 2) : ¬orderOf (x : ZMod q) = n / q ^ n.factorization q := by
  have : Fact q.Prime := ⟨hq⟩
  interval_cases x
  · rw [Nat.cast_zero, orderOf_zero]
    exact (Nat.ordCompl_pos q (by omega : n ≠ 0)).ne
  · rw [Nat.cast_one, orderOf_one]
    intro e
    have prod := Nat.ordProj_mul_ordCompl_eq_self n q
    rw [← e, mul_one] at prod
    have pos : 0 < n.factorization q := by
      by_contra! h
      rw [show n.factorization q = 0 by omega, pow_zero] at prod
      omega
    exact mix ((isPrimePow_nat_iff n).mpr ⟨q, _, hq, pos, prod⟩)

lemma simultaneous {T : Finset ℕ} {N : ℕ}
    (ht : ∀ q ∈ T, q.Prime ∧ q ∣ N) : (∏ q ∈ T, q) ∣ N := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha]
    have h := ht a (mem_insert_self _ _)
    have hs : ∀ q ∈ s, q.Prime ∧ q ∣ N := fun q hq => ht q (mem_insert_of_mem hq)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ h.2 (ih hs)
    apply Nat.Coprime.prod_right
    intro q hq
    exact (Nat.coprime_primes h.1 (hs q hq).1).mpr (by rintro rfl; contradiction)

/-- A simultaneous hit cannot occur beyond this product threshold. -/
theorem truncate {n X : ℕ} (hn : 1 < n) (mix : ¬ IsPrimePow n)
    {T : Finset ℕ} (ht : ∀ q ∈ T, q.Prime)
    (large : (X+1)^n.totient < ∏ q ∈ T, q) :
    Nat.count (fun x : ℕ => ∀ q ∈ T, orderOf (x : ZMod q) = n / q ^ n.factorization q) (X+1) = 0 := by
  rw [Nat.count_eq_card_filter_range, card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨lt, hits⟩ := mem_filter.mp hx
  have le : x ≤ X := Nat.le_of_lt_succ (mem_range.mp lt)
  have big : 1 < x := by
    by_contra! h
    have en : T.Nonempty := by
      by_contra! empty
      rw [empty, prod_empty] at large
      exact large.not_ge (Nat.one_le_pow _ _ (by omega))
    obtain ⟨q,hq⟩ := en
    exact automatic hn mix (ht q hq) (by omega : x < 2) (hits q hq)
  have d : (∏ q ∈ T, q) ∣ ((cyclotomic n ℤ).eval (x : ℤ)).natAbs := by
    apply simultaneous
    exact fun q hq => ⟨ht q hq, (factor_iff (Nat.zero_lt_of_lt hn) (ht q hq)).mpr (hits q hq)⟩
  obtain ⟨b, _, up⟩ := value hn big
  exact large.not_ge ((Nat.le_of_dvd (Nat.zero_lt_of_lt b) d).trans
    (up.trans (Nat.pow_le_pow_left (by omega) _)))

/-- Full inclusion-exclusion, with all complete periods and empty
intersections beyond the size cutoff removed from the computation. -/
theorem identity (blocks : H1) {n X : ℕ} (hn : 1 < n) (mix : ¬ IsPrimePow n)
    {S : Finset ℕ} (hs : ∀ q ∈ S, q.Prime ∧ n / q ^ n.factorization q ∣ q-1) :
    (Nat.count (fun x : ℕ => ∀ q ∈ S, ¬orderOf (x : ZMod q) = n / q ^ n.factorization q) (X+1) : ℤ) =
      ∑ T ∈ S.powerset with (∏ q ∈ T, q) ≤ (X+1)^n.totient,
      let M := ∏ q ∈ T, q
      let R := ∏ q ∈ T, (n / q ^ n.factorization q).totient
      let hit := fun x : ℕ => ∀ q ∈ T, orderOf (x : ZMod q) = n / q ^ n.factorization q
      (-1 : ℤ)^T.card * (((X+1) / M * R + Nat.count hit ((X+1) % M) : ℕ) : ℤ) := by
  rw [expandSieve S (X+1) (fun x q : ℕ => orderOf (x : ZMod q) = n / q ^ n.factorization q), sum_filter]
  apply sum_congr rfl
  intro T hT
  have sub := mem_powerset.mp hT
  split
  · rw [blocks n (Nat.zero_lt_of_lt hn) T (fun q hq => hs q (sub hq)) (X+1)]
  · rename_i big
    rw [truncate hn mix (fun q hq => (hs q (sub hq)).1) (lt_of_not_ge big)]
    simp

lemma nontrivial {n X : ℕ} (hn : 1 < n) (mix : ¬ IsPrimePow n)
    (hx : 2 ≤ X) {S : Finset ℕ} (hs : ∀ q ∈ S, q.Prime) :
    2 < (Nat.count (fun x : ℕ => ∀ q ∈ S, ¬orderOf (x : ZMod q) = n / q ^ n.factorization q) (X+1) : ℤ) ↔
    ∃ x : ℕ, 1 < x ∧ x ≤ X ∧ ∀ q ∈ S, ¬orderOf (x : ZMod q) = n / q ^ n.factorization q := by
  let A := (range (X+1)).filter fun x : ℕ => ∀ q ∈ S, ¬orderOf (x : ZMod q) = n / q ^ n.factorization q
  have sub : range 2 ⊆ A := by
    intro x h
    have lt := mem_range.mp h
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), fun q hq => automatic hn mix (hs q hq) lt⟩
  rw [Nat.count_eq_card_filter_range]
  change 2 < (A.card : ℤ) ↔ _
  constructor
  · intro large
    have ex : ¬A ⊆ range 2 := by
      intro h
      have := card_le_card h
      rw [card_range] at this
      omega
    obtain ⟨x, inA, out⟩ := not_subset.mp ex
    obtain ⟨l, g⟩ := mem_filter.mp inA
    rw [mem_range] at l out
    exact ⟨x, by omega, by omega, g⟩
  · rintro ⟨x, h, l, g⟩
    have strict : range 2 ⊂ A :=
      ⟨sub, fun rev => (mem_range.mp (rev (mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le l), g⟩ : x ∈ A))).not_ge h⟩
    have := card_lt_card strict
    rw [card_range] at this
    omega

/-- The contribution of one intersection differs from its full-period
average by at most the number of simultaneous roots in one period. -/
lemma partialError {n : ℕ} (hn : 0 < n) (T : Finset ℕ)
    (ht : ∀ q ∈ T, q.Prime ∧ n / q ^ n.factorization q ∣ q-1) (L : ℕ) :
    |(Nat.count (fun x : ℕ => ∀ q ∈ T, orderOf (x : ZMod q) = n / q ^ n.factorization q) L : ℚ) -
      L * ∏ q ∈ T, ((n / q ^ n.factorization q).totient : ℚ) / q| ≤
      ∏ q ∈ T, ((n / q ^ n.factorization q).totient : ℚ) := by
  let M := ∏ q ∈ T, q
  let R := ∏ q ∈ T, (n / q ^ n.factorization q).totient
  let f := fun x : ℕ => ∀ q ∈ T, orderOf (x : ZMod q) = n / q ^ n.factorization q
  have hm : 0 < M := prod_pos fun q hq => (ht q hq).1.pos
  have h : Nat.count f (L % M) ≤ R := by
    have eq : Nat.count f M = R := complete hn T ht
    rw [← eq, Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    exact card_le_card (filter_subset_filter f (range_mono (Nat.mod_lt L hm).le))
  rw [prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod]
  change |(Nat.count f L : ℚ) - L * ((R : ℚ) / M)| ≤ R
  have eq : Nat.count f L = L/M * R + Nat.count f (L%M) := periods n hn T ht L
  have dec : (L : ℚ) = ↑(L%M) + (M : ℚ) * ↑(L/M) := by exact_mod_cast (Nat.mod_add_div L M).symm
  have pos : 0 < (M : ℚ) := by exact_mod_cast hm
  have err : |(Nat.count f L : ℚ) - L * ((R : ℚ) / M)| =
      |(Nat.count f (L%M) : ℚ) - (L%M : ℕ) * ((R : ℚ) / M)| := by
    congr 1
    rw [eq, Nat.cast_add, Nat.cast_mul, dec]
    field_simp
    ring
  rw [err]
  have a : (Nat.count f (L%M) : ℚ) ≤ R := by exact_mod_cast h
  have b : ((L%M : ℕ) : ℚ) ≤ M := by exact_mod_cast (Nat.mod_lt L hm).le
  have c := mul_le_mul_of_nonneg_right b (show 0 ≤ (R : ℚ) / M by positivity)
  rw [mul_div_cancel₀ _ pos.ne'] at c
  exact abs_sub_le_iff.mpr ⟨by exact (sub_le_self _ (by positivity)).trans a,
    by exact (sub_le_self _ (by positivity)).trans c⟩

/-- Uniform in the length L, including lengths shorter than every
sieving prime. Each local density includes primes dividing n. -/
theorem discrepancy {n : ℕ} (hn : 0 < n) (S : Finset ℕ)
    (hs : ∀ q ∈ S, q.Prime ∧ n / q ^ n.factorization q ∣ q-1) (L : ℕ) :
    |(Nat.count (fun x : ℕ => ∀ q ∈ S, ¬orderOf (x : ZMod q) = n / q ^ n.factorization q) L : ℚ) -
      L * ∏ q ∈ S, (1 - ((n / q ^ n.factorization q).totient : ℚ) / q)| ≤
      ∏ q ∈ S, (1 + ((n / q ^ n.factorization q).totient : ℚ)) := by
  let r := fun q : ℕ => ((n / q ^ n.factorization q).totient : ℚ)
  let f := fun x q : ℕ => orderOf (x : ZMod q) = n / q ^ n.factorization q
  have incl : (Nat.count (fun x => ∀ q ∈ S, ¬f x q) L : ℚ) =
      ∑ T ∈ S.powerset, (-1 : ℚ)^T.card * (Nat.count (fun x => ∀ q ∈ T, f x q) L : ℚ) := by
    exact_mod_cast expandSieve S L f
  have flip : (∏ q ∈ S, (1 + r q)) = ∏ q ∈ S, (r q + 1) :=
    prod_congr rfl fun q _ => add_comm _ _
  rw [incl, prod_sub (fun _ => (1 : ℚ)) (fun q => r q / q), mul_sum,
    ← sum_sub_distrib, flip, prod_add r (fun _ => (1 : ℚ))]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro T hT
  simp only [prod_const_one, mul_one]
  rw [mul_left_comm (L : ℚ), ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact partialError hn T (fun q hq => hs q (mem_powerset.mp hT hq)) L

section
variable {n X B : ℕ} (hn : 22 < n) (hx : 2 ≤ X)
  (hb : B = if X = 2 then ((cyclotomic n ℤ).eval 2).natAbs.sqrt
             else (X+1)^(n.totient/2))
include hn hb

lemma largeSquare (h : X ≠ 2) : B^2 = (X+1)^n.totient := by
  obtain ⟨m, hm⟩ := Nat.totient_even (by omega : 2 < n)
  rw [hb, if_neg h, ← pow_mul, show n.totient / 2 * 2 = n.totient by omega]

lemma outputBound {x : ℕ} (lo : 1 < x) (hi : x ≤ X) :
    ((cyclotomic n ℤ).eval (x : ℤ)).natAbs < (B+1)^2 := by
  by_cases e : X = 2
  · have eq : x = 2 := by omega
    rw [hb, if_pos e, eq, Nat.cast_ofNat]
    exact Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
  · have u := (value (by omega : 1 < n) lo).2.2
    apply lt_of_le_of_lt (u.trans (Nat.pow_le_pow_left (Nat.succ_le_succ hi) _))
    rw [← largeSquare hn hb e]
    exact Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide)

include hx in
lemma endpoint : B < ((cyclotomic n ℤ).eval (X : ℤ)).natAbs := by
  by_cases e : X = 2
  · subst X
    rw [hb, if_pos rfl]
    exact Nat.sqrt_lt_self (value (by omega : 1 < n) (by decide : 1 < 2)).1
  · have h := (sandwiched (by omega : 1 < n) hx).2
    rw [if_neg e, ← largeSquare hn hb e] at h
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h

/-- The surviving bases above 1 correspond precisely to prime values
above B. Smaller prime values may already have been sieved out. -/
theorem survivors {x : ℕ} (lo : 1 < x) (hi : x ≤ X) :
    let S := (range (B+1)).filter fun q => q.Prime ∧ n / q ^ n.factorization q ∣ q-1
    (∀ q ∈ S, ¬orderOf (x : ZMod q) = n / q ^ n.factorization q) ↔
      Prime ((cyclotomic n ℤ).eval (x : ℤ)) ∧ B < ((cyclotomic n ℤ).eval (x : ℤ)).natAbs := by
  let Q := ((cyclotomic n ℤ).eval (x : ℤ)).natAbs
  have pos := (value (by omega : 1 < n) lo).1
  have hn0 := Nat.zero_lt_of_lt hn
  dsimp only
  rw [Int.prime_iff_natAbs_prime]
  constructor
  · intro ok
    have h : B < Q.minFac := by
      by_contra! le
      have prime : Q.minFac.Prime := Nat.minFac_prime pos.ne'
      have dv := Nat.minFac_dvd Q
      exact ok _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le le), prime,
        eligible hn0 prime (p := x) dv⟩) ((factor_iff hn0 prime).mp dv)
    have prime : Q.Prime := by
      by_contra bad
      have low := (Nat.pow_le_pow_left h 2).trans (Nat.minFac_sq_le_self
        (Nat.zero_lt_of_lt pos) bad)
      exact (outputBound hn hb lo hi).not_ge low
    rw [prime.minFac_eq] at h
    exact ⟨prime, h⟩
  · rintro ⟨prime, big⟩ q hq eq
    obtain ⟨lim, hq, _⟩ := mem_filter.mp hq
    have hit := (factor_iff hn0 hq).mpr eq
    have same := (Nat.prime_dvd_prime_iff_eq hq prime).mp hit
    exact (Nat.le_of_lt_succ (mem_range.mp lim)).not_gt (same.symm ▸ big)

include hx in
/-- Exact short interval criterion. -/
theorem test (blocks : H1) (mix : ¬IsPrimePow n) :
    let S := (range (B+1)).filter fun q => q.Prime ∧ n / q ^ n.factorization q ∣ q-1
    (2 < ∑ T ∈ S.powerset with (∏ q ∈ T, q) ≤ (X+1)^n.totient,
      let M := ∏ q ∈ T, q
      let R := ∏ q ∈ T, (n / q ^ n.factorization q).totient
      let hit := fun x : ℕ => ∀ q ∈ T, orderOf (x : ZMod q) = n / q ^ n.factorization q
      (-1 : ℤ)^T.card * (((X+1) / M * R + Nat.count hit ((X+1) % M) : ℕ) : ℤ)) ↔
    ∃ x : ℕ, 1 < x ∧ x ≤ X ∧ Prime ((cyclotomic n ℤ).eval (x : ℤ)) ∧
      B < ((cyclotomic n ℤ).eval (x : ℤ)).natAbs := by
  let S := (range (B+1)).filter fun q => q.Prime ∧ n / q ^ n.factorization q ∣ q-1
  have hs : ∀ q ∈ S, q.Prime ∧ n / q ^ n.factorization q ∣ q-1 := fun _ h => (mem_filter.mp h).2
  have pos : 1 < n := by omega
  dsimp only
  rw [← identity (X := X) blocks pos mix hs, nontrivial pos mix hx (fun q hq => (hs q hq).1)]
  exact exists_congr fun x => and_congr_right fun lo => and_congr_right fun hi =>
    survivors hn hb lo hi

include hx in
/-- At the least successful base the signed sum is exactly three.
The only survivors are 0, 1 and the base itself. -/
theorem firstCount (mix : ¬ IsPrimePow n)
    (first : IsLeast {x : ℕ | 1 < x ∧ Prime ((cyclotomic n ℤ).eval (x : ℤ))} X) :
    let S := (range (B+1)).filter fun q => q.Prime ∧ n / q ^ n.factorization q ∣ q-1
    (∑ T ∈ S.powerset with (∏ q ∈ T, q) ≤ (X+1)^n.totient,
      let M := ∏ q ∈ T, q
      let R := ∏ q ∈ T, (n / q ^ n.factorization q).totient
      let hit := fun x : ℕ => ∀ q ∈ T, orderOf (x : ZMod q) = n / q ^ n.factorization q
      (-1 : ℤ)^T.card * (((X+1) / M * R + Nat.count hit ((X+1) % M) : ℕ) : ℤ)) = 3 := by
  let S := (range (B+1)).filter fun q => q.Prime ∧ n / q ^ n.factorization q ∣ q-1
  have hs : ∀ q ∈ S, q.Prime ∧ n / q ^ n.factorization q ∣ q-1 := fun _ h => (mem_filter.mp h).2
  have pos : 1 < n := by omega
  dsimp only
  rw [← identity (X := X) periods pos mix hs, Nat.count_eq_card_filter_range]
  have eq : ((range (X+1)).filter fun x : ℕ => ∀ q ∈ S, ¬orderOf (x : ZMod q) = n / q ^ n.factorization q) =
      insert X (range 2) := by
    ext x
    rw [mem_filter, mem_insert, mem_range, mem_range]
    constructor
    · rintro ⟨l, h⟩
      by_cases lo : 1 < x
      · have cert := (survivors hn hb lo (Nat.le_of_lt_succ l)).mp h
        have le := first.2 (show x ∈ {x : ℕ | 1 < x ∧ Prime ((cyclotomic n ℤ).eval (x : ℤ))}
          from ⟨lo, cert.1⟩)
        exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · rintro (rfl|lo)
      · exact ⟨by omega, (survivors hn hb hx le_rfl).mpr ⟨first.1.2, endpoint hn hx hb⟩⟩
      · exact ⟨by omega, fun q hq => automatic pos mix (hs q hq).1 lo⟩
  rw [eq, card_insert_of_notMem (by rw [mem_range]; omega : X ∉ range 2), card_range]
  norm_num

end

theorem main : H1 → H2 → OMA.R_oeis_a085398_R1.H3 := by
  intro blocks condition n hn mix
  obtain ⟨X,hx,good⟩ := condition n hn mix
  obtain ⟨x,lo,_,prime,_⟩ := (test hn hx rfl blocks mix).mp good
  exact ⟨x,lo,prime⟩

theorem equivalence : OMA.R_oeis_a085398_R1.H3 ↔ H2 := by
  refine ⟨?_, main periods⟩
  intro h n hn mix
  obtain ⟨x,lo,prime⟩ := h n hn mix
  refine ⟨x,lo,(test hn lo rfl periods mix).mpr ?_⟩
  exact ⟨x,lo,le_rfl,prime,endpoint hn lo rfl⟩

end OMA.R_oeis_a085398_R1_H3_R1
