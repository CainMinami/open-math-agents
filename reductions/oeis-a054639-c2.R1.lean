import OMAStatements.S_oeis_a054639_c2

-- Reduction oeis-a054639-c2.R1 of A054639: Queneau numbers: numbers n such that the Queneau-Daniel permutation {1, 2, 3, ..., n} -> {n, 1, n-1, 2, n-2, 3, ...} is of order n
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a054639_c2_R1

open Filter Finset
open OMA.S_oeis_a054639_c2
open scoped Classical

/- The two analytic inputs are modeled on M. Bhargava, Hexagon 2610.00228v1,
   https://hexagonmath.org/pdf/2610.00228v1, sections 2, 9 and 10.
   In both counts m < X and X < 2m+1 put the prime in (X, 2X]. -/

-- Count factorizations m = q*r with r small and free of primes up to t².
-- In (33)-(34) take the progression 3 mod 8, c = 2, epsilon at most 1/B and
-- Y = t². For fixed B a lower bound proportional to 1/log Y suffices.
def H1 : Prop :=
  ∀ B T : ℕ, 4 ≤ B → ∃ t : ℕ, T ≤ t ∧ ∀ᶠ X : ℕ in atTop,
    (X : ℝ) ≤ 4 * (t : ℝ) *
      (Nat.count (fun m : ℕ => X < 2*m+1 ∧ (2*m+1).Prime ∧
        ∃ q r : ℕ, q.Prime ∧ m = q*r ∧ r^B ≤ X ∧
          ∀ l : ℕ, l.Prime → l ∣ r → t^2 < l) X : ℝ) * Real.log X

-- Bound one splitting condition at a time. For odd l dividing m the exponent
-- test is 2^((p-1)/l) = 1 mod p. The field in Lemma 7 and (36) has degree
-- l(l-1). Taking B large controls the error uniformly in l.
def H2 : Prop :=
  ∃ B C : ℕ, 4 ≤ B ∧ ∀ᶠ X : ℕ in atTop,
    ∀ l : ℕ, l.Prime → 3 ≤ l → l^B ≤ X →
      (l : ℝ) * ((l : ℝ)-1) *
        (Nat.count (fun m : ℕ => X < 2*m+1 ∧ (2*m+1).Prime ∧
          l ∣ m ∧ (4 : ZMod (2*m+1))^(m/l) = 1) X : ℝ) *
          Real.log X ≤ (C : ℝ) * X

-- The signed doubling description is classical (see P. R. J. Asveld,
-- Queneau Numbers, 2013, and the observations by @isaiahadams7 and
-- @perturbedmuffin on the board). Here each position is indexed from zero.
lemma qStep (n : ℕ) (i : Fin n) :
    2 * (((queneauStep n i).val + 1 : ℕ) : ZMod (2*n+1)) = ↑(i.val + 1 : ℕ) ∨
    2 * (((queneauStep n i).val + 1 : ℕ) : ZMod (2*n+1)) = -↑(i.val + 1 : ℕ) := by
  unfold queneauStep
  split
  · right
    rw [eq_neg_iff_add_eq_zero]
    have h : ((2 * (n - 1 - i.val / 2 + 1) + (i.val+1) : ℕ) : ZMod (2*n+1)) = 0 := by
      rw [show 2 * (n - 1 - i.val / 2 + 1) + (i.val+1) = 2*n+1 by omega]
      exact ZMod.natCast_self _
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h
  · left
    have h := congrArg (fun x : ℕ => (x : ZMod (2*n+1)))
      (show 2 * (i.val / 2 + 1) = i.val+1 by omega)
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h

lemma qIter (n k : ℕ) (i : Fin n) :
    2^k * ((((queneauStep n)^[k] i).val + 1 : ℕ) : ZMod (2*n+1)) = ↑(i.val + 1 : ℕ) ∨
    2^k * ((((queneauStep n)^[k] i).val + 1 : ℕ) : ZMod (2*n+1)) = -↑(i.val + 1 : ℕ) := by
  induction k with
  | zero => left; simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ, mul_assoc]
    rcases qStep n ((queneauStep n)^[k] i) with h | h
    · rw [h]
      exact ih
    · rw [h, mul_neg]
      exact ih.elim (fun e => .inr (by rw [e])) (fun e => .inl (by rw [e, neg_neg]))

lemma qUnique {n : ℕ} {i j : Fin n}
    (h : ((j.val+1 : ℕ) : ZMod (2*n+1)) = ↑(i.val+1 : ℕ) ∨
      ((j.val+1 : ℕ) : ZMod (2*n+1)) = -↑(i.val+1 : ℕ)) : j = i := by
  rcases h with h | h
  · have e := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at e
    exact Fin.ext (by omega)
  · rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd (by omega) h
    omega

lemma qFix {n k : ℕ}
    (h : (2 : ZMod (2*n+1))^k = 1 ∨ (2 : ZMod (2*n+1))^k = -1) :
    ∀ i : Fin n, (queneauStep n)^[k] i = i := by
  intro i
  apply qUnique
  have hh := qIter n k i
  rcases h with h | h
  · rwa [h, one_mul] at hh
  · rw [h, neg_one_mul] at hh
    exact hh.elim (fun e => .inr (neg_eq_iff_eq_neg.mp e)) (fun e => .inl (neg_inj.mp e))

lemma qFirst {n k : ℕ} (hn : 0 < n)
    (h : (queneauStep n)^[k] ⟨0, hn⟩ = ⟨0, hn⟩) :
    (2 : ZMod (2*n+1))^k = 1 ∨ (2 : ZMod (2*n+1))^k = -1 := by
  have hh := qIter n k ⟨0, hn⟩
  rw [h] at hh
  simpa using hh

-- Any return of position 1 fixes every position by qFirst and qFix.
-- Thus the full order forces the orbit of 1 to visit every position.
lemma qOrbit {n : ℕ} (hq : IsQueneau n) :
    Function.Surjective (fun k : Fin n => (queneauStep n)^[k.val] ⟨0, hq.1⟩) := by
  apply Finite.injective_iff_surjective.mp
  intro i j
  wlog hij : i.val ≤ j.val generalizing i j
  · exact fun h => (@this j i (by omega) h.symm).symm
  intro e
  by_contra hne
  have hl : i.val < j.val := lt_of_le_of_ne hij (fun h => hne (Fin.ext h))
  let z : Fin n := ⟨0,hq.1⟩
  have hh : (queneauStep n)^[j.val-i.val] z = z := by
    have hh := congrArg ((queneauStep n)^[n-i.val]) e
    change (queneauStep n)^[n-i.val] ((queneauStep n)^[i.val] z) =
      (queneauStep n)^[n-i.val] ((queneauStep n)^[j.val] z) at hh
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      show n-i.val+i.val = n by omega, show n-i.val+j.val = j.val-i.val+n by omega,
      Function.iterate_add_apply, hq.2.2 z] at hh
    exact hh.symm
  obtain ⟨i,hi⟩ := hq.2.1 (j.val-i.val) (by omega) (by omega)
  exact hi (qFix (qFirst hq.1 hh) i)

-- Along this orbit every label is a unit. A proper nontrivial divisor of
-- 2n+1 would be a label at most n, contradicting this.
lemma qPrime {n : ℕ} (hq : IsQueneau n) : (2*n+1).Prime := by
  have hn := hq.1
  refine Nat.prime_def_lt'.mpr ⟨by omega, ?_⟩
  intro d hd hlt hdv
  have hd' : d ≤ n := by
    obtain ⟨b,hb⟩ := hdv
    have : 2 ≤ b := by
      by_contra! h
      interval_cases b <;> simp_all
    have h := Nat.mul_le_mul_left d this
    omega
  obtain ⟨k,hk⟩ := qOrbit hq ⟨d-1,by omega⟩
  have h := qIter n k.val ⟨0,hn⟩
  change (queneauStep n)^[k.val] ⟨0,hn⟩ = ⟨d-1,by omega⟩ at hk
  rw [hk] at h
  simp only [Nat.sub_add_cancel (by omega : 1 ≤ d), zero_add, Nat.cast_one] at h
  have hu : IsUnit ((2 : ZMod (2*n+1)) ^ k.val * d) := by
    rcases h with h | h <;> rw [h] <;> simp
  have hcp := (ZMod.isUnit_iff_coprime _ _).mp (isUnit_of_mul_isUnit_right hu)
  have := Nat.eq_one_of_dvd_coprimes hcp (dvd_refl d) hdv
  omega

lemma qFermat {n : ℕ} (hp : (2*n+1).Prime) :
    (4 : ZMod (2*n+1))^n = 1 := by
  let : Fact (2*n+1).Prime := ⟨hp⟩
  have hn := hp.two_le
  have h2 : (2 : ZMod (2*n+1)) ≠ 0 := by
    change ((2 : ℕ) : ZMod (2*n+1)) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  simpa only [Nat.add_sub_cancel, pow_mul, show (2 : ZMod (2*n+1))^2 = 4 by norm_num]
    using ZMod.pow_card_sub_one_eq_one h2

lemma qFixFour {n k : ℕ} (hp : (2*n+1).Prime)
    (hk : (4 : ZMod (2*n+1))^k = 1) : ∀ i : Fin n, (queneauStep n)^[k] i = i := by
  let : Fact (2*n+1).Prime := ⟨hp⟩
  apply qFix
  apply sq_eq_one_iff.mp
  rwa [← pow_mul, mul_comm k 2, pow_mul, show (2 : ZMod (2*n+1))^2 = 4 by norm_num]

-- If 4 has order below n, some prime l dividing n cuts down the exponent
-- to n/l. A single failed return at position 1 witnesses nonidentity.
lemma qSufficient {n : ℕ} (hp : (2*n+1).Prime)
    (h : ∀ l : ℕ, l.Prime → l ∣ n → (4 : ZMod (2*n+1))^(n/l) ≠ 1) :
    IsQueneau n := by
  have hn : 0 < n := by have := hp.two_le; omega
  refine ⟨hn, ?_, qFixFour hp (qFermat hp)⟩
  intro k hk hkn
  refine ⟨⟨0,hn⟩, ?_⟩
  intro he
  have hh : ((2 : ZMod (2*n+1))^k)^2 = 1 := by
    rcases qFirst hn he with h | h <;> rw [h] <;> simp
  rw [← pow_mul, mul_comm k 2, pow_mul, show (2 : ZMod (2*n+1))^2 = 4 by norm_num] at hh
  let d := orderOf (4 : ZMod (2*n+1))
  have hd : d ∣ n := orderOf_dvd_iff_pow_eq_one.mpr (qFermat hp)
  have hd' : d ≤ k := Nat.le_of_dvd hk (orderOf_dvd_iff_pow_eq_one.mpr hh)
  have hdne : n/d ≠ 1 := by
    intro e
    have hmul := Nat.mul_div_cancel' hd
    rw [e,mul_one] at hmul
    omega
  obtain ⟨l,hl,hld⟩ := Nat.exists_prime_and_dvd hdne
  have hln := hld.trans (Nat.div_dvd_of_dvd hd)
  apply h l hl hln
  apply orderOf_dvd_iff_pow_eq_one.mp
  rw [Nat.dvd_div_iff_mul_dvd hln, mul_comm]
  exact (Nat.dvd_div_iff_mul_dvd hd).mp hld

-- A failure at q forces 2m+1 to divide 4^r - 1. This integer has at most
-- 2r distinct prime factors, so all such failures cost at most 2 sqrt X.
lemma qFactors (r : ℕ) (hr : 0 < r) : (4^r - 1).primeFactors.card ≤ 2*r := by
  have h4 : 1 < (4 : ℕ)^r := one_lt_pow₀ (by decide) hr.ne'
  have hp : 0 < 4^r - 1 := by omega
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = ∏ _p ∈ (4^r-1 : ℕ).primeFactors, (2 : ℕ) := (prod_const _).symm
    _ ≤ ∏ p ∈ (4^r-1 : ℕ).primeFactors, p :=
      prod_le_prod' fun p h => (Nat.mem_primeFactors.mp h).1.two_le
    _ ≤ 4^r-1 := Nat.le_of_dvd hp (Nat.prod_primeFactors_dvd _)
    _ ≤ 4^r := Nat.sub_le _ _
    _ = 2^(2*r) := by rw [pow_mul]; norm_num

lemma qFactorMem {m r : ℕ} (hp : (2*m+1).Prime) (hr : 0 < r)
    (he : (4 : ZMod (2*m+1))^r = 1) :
    2*m+1 ∈ (4^r-1 : ℕ).primeFactors := by
  have h4 : 1 < (4 : ℕ)^r := one_lt_pow₀ (by decide) hr.ne'
  refine Nat.mem_primeFactors.mpr ⟨hp, ?_, by omega⟩
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_sub h4.le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, he, sub_self]

lemma qLargeBound (X : ℕ) :
    ((Icc 1 X.sqrt.sqrt).biUnion (fun r => (4^r-1 : ℕ).primeFactors)).card ≤ 2*X.sqrt := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _r ∈ Icc 1 X.sqrt.sqrt, 2*X.sqrt.sqrt := by
      exact sum_le_sum fun r hr => (qFactors r (mem_Icc.mp hr).1).trans
        (Nat.mul_le_mul_left 2 (mem_Icc.mp hr).2)
    _ = 2*(X.sqrt.sqrt*X.sqrt.sqrt) := by
      rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
      ring
    _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.sqrt_le _)

-- Every candidate outside the Queneau set and the small-prime exceptions
-- injects into the union of prime divisors just bounded.
lemma qCover (B t X : ℕ) (hB : 4 ≤ B) :
    Nat.count (fun m : ℕ => X < 2*m+1 ∧ (2*m+1).Prime ∧
        ∃ q r : ℕ, q.Prime ∧ m = q*r ∧ r^B ≤ X ∧
          ∀ l : ℕ, l.Prime → l ∣ r → t^2 < l) X ≤
      Nat.count IsQueneau X +
      Nat.count (fun m : ℕ => X < 2*m+1 ∧ (2*m+1).Prime ∧
        ∃ l : ℕ, l.Prime ∧ l ∣ m ∧ t^2 < l ∧ l^B ≤ X ∧
          (4 : ZMod (2*m+1))^(m/l) = 1) X + 2*X.sqrt := by
  let A := (range X).filter (fun m : ℕ => X < 2*m+1 ∧ (2*m+1).Prime ∧
        ∃ q r : ℕ, q.Prime ∧ m = q*r ∧ r^B ≤ X ∧
          ∀ l : ℕ, l.Prime → l ∣ r → t^2 < l)
  let C := (range X).filter IsQueneau
  let D := (range X).filter (fun m : ℕ => X < 2*m+1 ∧ (2*m+1).Prime ∧
        ∃ l : ℕ, l.Prime ∧ l ∣ m ∧ t^2 < l ∧ l^B ≤ X ∧
          (4 : ZMod (2*m+1))^(m/l) = 1)
  let E := (Icc 1 X.sqrt.sqrt).biUnion (fun r => (4^r-1 : ℕ).primeFactors)
  simp only [Nat.count_eq_card_filter_range]
  change A.card ≤ C.card + D.card + 2*X.sqrt
  have he : (A \ (C ∪ D)).card ≤ E.card := by
    refine card_le_card_of_injOn (fun m : ℕ => 2*m+1) ?_ ?_
    · intro m hm
      obtain ⟨ha,hnot⟩ := mem_sdiff.mp hm
      obtain ⟨hmx,hdy,hp,q,r,hq,hmq,hr,hrough⟩ := mem_filter.mp ha
      have hmpos : 0 < m := by have := hp.two_le; omega
      have hrpos : 0 < r := by
        by_contra! hh
        rw [show r = 0 by omega, mul_zero] at hmq
        omega
      have hnq : ¬IsQueneau m := fun hh => hnot (mem_union.mpr (.inl (mem_filter.mpr ⟨hmx,hh⟩)))
      have hfail := mt (qSufficient hp) hnq
      push Not at hfail
      obtain ⟨l,hl,hlm,hpow⟩ := hfail
      rcases hl.dvd_mul.mp (hmq ▸ hlm : l ∣ q*r) with h | h
      · have hlq := (hq.eq_one_or_self_of_dvd l h).resolve_left hl.ne_one
        rw [hlq, Nat.div_eq_of_eq_mul_right hq.pos hmq] at hpow
        have hr4 := (Nat.pow_le_pow_right hrpos hB).trans hr
        have hroot : r ≤ X.sqrt.sqrt := by
          rw [Nat.le_sqrt, Nat.le_sqrt]
          rw [show r*r*(r*r) = r^4 by ring]
          exact hr4
        exact mem_biUnion.mpr ⟨r, mem_Icc.mpr ⟨hrpos,hroot⟩, qFactorMem hp hrpos hpow⟩
      · exfalso
        apply hnot
        apply mem_union.mpr
        right
        exact mem_filter.mpr ⟨hmx, hdy, hp, l, hl, hlm, hrough l hl h,
          (Nat.pow_le_pow_left (Nat.le_of_dvd hrpos h) B).trans hr, hpow⟩
    · intro i _ j _ hij
      dsimp at hij
      omega
  have hsub : A ⊆ (C ∪ D) ∪ (A \ (C ∪ D)) := by
    intro m hm
    by_cases h : m ∈ C ∪ D
    · exact mem_union.mpr (.inl h)
    · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hm,h⟩))
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (he.trans (qLargeBound X))))

lemma qCountUpper (X : ℕ) :
    Nat.count IsQueneau X ≤ Nat.primeCounting (2*X) := by
  unfold Nat.primeCounting Nat.primeCounting'
  simp only [Nat.count_eq_card_filter_range]
  refine card_le_card_of_injOn (fun m => 2*m+1) ?_ ?_
  · intro m hm
    obtain ⟨hmx,h⟩ := mem_filter.mp hm
    replace hmx := mem_range.mp hmx
    exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega), qPrime h⟩
  · intro i _ j _ hij
    dsimp at hij
    omega

-- Summing over l > t² costs at most 1/t² via 1/(l-1) - 1/l.
lemma qTelescope (a b Y W : ℝ) (ha : 0 < a) (hb : b = a+1)
    (h : b * (b-1) * Y ≤ W) : Y ≤ W/a - W/b := by
  subst b
  have he : W/a - W/(a+1) = W/((a+1)*a) := by
    field_simp
    ring
  rw [he, le_div_iff₀ (by positivity)]
  linarith only [h]

lemma qSmall (h : H2) :
    ∃ B : ℕ, 4 ≤ B ∧ ∀ᶠ t : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
      8 * (t : ℝ) *
        (Nat.count (fun m : ℕ => X < 2*m+1 ∧ (2*m+1).Prime ∧
        ∃ l : ℕ, l.Prime ∧ l ∣ m ∧ t^2 < l ∧ l^B ≤ X ∧
          (4 : ZMod (2*m+1))^(m/l) = 1) X : ℝ) * Real.log X ≤ X := by
  obtain ⟨B,C,hB,hpt⟩ := h
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_ge_atTop (8*C+2)] with t ht
  filter_upwards [hpt, eventually_ge_atTop 1] with X hX hx
  have hlog := Real.log_nonneg (by exact_mod_cast hx : (1 : ℝ) ≤ X)
  let k := t^2
  have hk : 2 ≤ k := by dsimp [k]; nlinarith
  let S := fun l : ℕ => (range X).filter (fun m : ℕ => X < 2*m+1 ∧ (2*m+1).Prime ∧
    l ∣ m ∧ (4 : ZMod (2*m+1))^(m/l) = 1)
  let F := fun j : ℕ =>
    if (k+j+1).Prime ∧ (k+j+1)^B ≤ X then S (k+j+1) else ∅
  have hterm : ∀ j : ℕ, ((F j).card : ℝ) * Real.log X ≤
      (C : ℝ)*X/((k+j : ℕ) : ℝ) - (C : ℝ)*X/((k+j+1 : ℕ) : ℝ) := by
    intro j
    apply qTelescope (ha := by exact_mod_cast (show 0 < k+j by omega)) (hb := by push_cast; ring)
    dsimp only [F]
    split
    · rename_i he
      rw [← mul_assoc]
      have hh := hX (k+j+1) he.1 (by omega) he.2
      rw [Nat.count_eq_card_filter_range] at hh
      exact hh
    · simp only [card_empty, Nat.cast_zero, zero_mul, mul_zero]
      positivity
  have hsum : ∀ N : ℕ, ∑ j ∈ range N, ((F j).card : ℝ) * Real.log X ≤
      (C : ℝ)*X/k - (C : ℝ)*X/((k+N : ℕ) : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, ← Nat.add_assoc]
      linarith only [ih,hterm N]
  let D := (range X).filter (fun m : ℕ => X < 2*m+1 ∧ (2*m+1).Prime ∧
        ∃ l : ℕ, l.Prime ∧ l ∣ m ∧ t^2 < l ∧ l^B ≤ X ∧
          (4 : ZMod (2*m+1))^(m/l) = 1)
  have hsub : D ⊆ (range X).biUnion F := by
    intro m hm
    obtain ⟨hmx,hdy,hp,l,hl,hd,htl,hlB,he⟩ := mem_filter.mp hm
    have hml := mem_range.mp hmx
    have hpos : 0 < m := by have := hp.two_le; omega
    have hlm := Nat.le_of_dvd hpos hd
    change k < l at htl
    refine mem_biUnion.mpr ⟨l-(k+1), mem_range.mpr (by omega), ?_⟩
    dsimp only [F]
    rw [show k+(l-(k+1))+1 = l by omega, if_pos ⟨hl,hlB⟩]
    exact mem_filter.mpr ⟨hmx, hdy, hp, hd, he⟩
  have hc : (D.card : ℝ) ≤ ∑ j ∈ range X, ((F j).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have hs : (D.card : ℝ) * Real.log X ≤ (C : ℝ)*X/k := by
    apply (mul_le_mul_of_nonneg_right hc hlog).trans
    rw [Finset.sum_mul]
    exact (hsum X).trans (sub_le_self _ (by positivity))
  have ht' : 8 * (t : ℝ) * C ≤ k := by
    exact_mod_cast (show 8*t*C ≤ k by dsimp [k]; nlinarith)
  rw [Nat.count_eq_card_filter_range]
  change 8 * (t : ℝ) * (D.card : ℝ) * Real.log X ≤ X
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 8*(t : ℝ))).trans
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [← mul_div_assoc, div_le_iff₀ hk']
  linarith only [mul_le_mul_of_nonneg_right ht' (by positivity : (0 : ℝ) ≤ X)]

lemma qLogSmall (K : ℝ) (hK : 0 < K) :
    ∀ᶠ X : ℕ in atTop, K * Real.log X ≤ Real.sqrt X := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).def
    (show 0 < K⁻¹ by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with X hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← Real.sqrt_eq_rpow,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hx
  rw [mul_comm, ← le_div_iff₀ hK, div_eq_mul_inv, mul_comm]
  exact (le_abs_self _).trans hx

lemma qSqrtCast (X : ℕ) : (X.sqrt : ℝ) ≤ Real.sqrt X := by
  apply Real.le_sqrt (by positivity) (by positivity) |>.mpr
  rw [sq]
  exact_mod_cast Nat.sqrt_le X

-- Fix B first and then one sufficiently large t. The two losses can be
-- absorbed before X tends to infinity.
lemma qCountLower (h1 : H1) (h2 : H2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ X : ℕ in atTop,
      (X : ℝ) ≤ K * (Nat.count IsQueneau X : ℝ) * Real.log X := by
  obtain ⟨B,hB,hsmall⟩ := qSmall h2
  obtain ⟨T,hT⟩ := eventually_atTop.1 hsmall
  obtain ⟨t,htt,ha⟩ := h1 B (T+1) hB
  have ht : 1 ≤ t := by omega
  have hd := hT t (by omega)
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  refine ⟨16 * (t : ℝ), by linarith, ?_⟩
  filter_upwards [ha, hd, qLogSmall (32 * (t : ℝ)) (by linarith), eventually_ge_atTop 1]
    with X hax hdx hs hx
  let u := Nat.count (fun m : ℕ => X < 2*m+1 ∧ (2*m+1).Prime ∧
        ∃ q r : ℕ, q.Prime ∧ m = q*r ∧ r^B ≤ X ∧
          ∀ l : ℕ, l.Prime → l ∣ r → t^2 < l) X
  let v := Nat.count (fun m : ℕ => X < 2*m+1 ∧ (2*m+1).Prime ∧
        ∃ l : ℕ, l.Prime ∧ l ∣ m ∧ t^2 < l ∧ l^B ≤ X ∧
          (4 : ZMod (2*m+1))^(m/l) = 1) X
  change (X : ℝ) ≤ 4 * (t : ℝ) * (u : ℝ) * Real.log X at hax
  change 8 * (t : ℝ) * (v : ℝ) * Real.log X ≤ X at hdx
  have hcov : (u : ℝ) ≤ (Nat.count IsQueneau X : ℝ) + v + 2*(X.sqrt : ℝ) := by
    exact_mod_cast (show u ≤ Nat.count IsQueneau X + v + 2*X.sqrt from qCover B t X hB)
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hx)
  have hb : 32 * (t : ℝ) * Real.log X * (X.sqrt : ℝ) ≤ X := by
    calc
      _ ≤ Real.sqrt X * Real.sqrt X :=
        mul_le_mul hs (qSqrtCast X) (by positivity) (Real.sqrt_nonneg _)
      _ = (X : ℝ) := Real.mul_self_sqrt (by positivity)
  have hmul := mul_le_mul_of_nonneg_right hcov
    (show (0 : ℝ) ≤ 16*t*Real.log X by positivity)
  linarith only [hmul,hax,hdx,hb]

lemma qChebyshev :
    ∀ᶠ X : ℕ in atTop,
      (Nat.count IsQueneau X : ℝ) * Real.log (2*(X : ℝ)) ≤ 8 * (X : ℝ) := by
  have ht : Tendsto (fun X : ℕ => ((2*X : ℕ) : ℝ)) atTop atTop := by
    have h2 : Tendsto (fun X : ℕ => 2*X) atTop atTop :=
      tendsto_atTop_mono (f := id) (fun X => by dsimp; omega) tendsto_id
    exact tendsto_natCast_atTop_atTop.comp h2
  have hc := ht.eventually (Chebyshev.eventually_primeCounting_le (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hc, eventually_ge_atTop 1] with X h hx
  rw [Nat.floor_natCast, Nat.cast_mul, Nat.cast_ofNat] at h
  have hx' : (1 : ℝ) ≤ X := by exact_mod_cast hx
  have hlog : 0 < Real.log (2*(X : ℝ)) := Real.log_pos (by linarith)
  have hcount : (Nat.count IsQueneau X : ℝ) ≤ (Nat.primeCounting (2*X) : ℝ) := by
    exact_mod_cast qCountUpper X
  calc
    _ ≤ (Real.log 4 + 1) * (2 * (X : ℝ)) := (le_div_iff₀ hlog).mp (hcount.trans h)
    _ ≤ 4 * (2 * (X : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)])
        (by positivity)
    _ = _ := by ring

-- An eventual bound X ≤ Q(X)^2 gives both infinitude and the logarithm
-- comparison needed to invert the count at the exact nth term.
lemma qPowerBound (K : ℝ) (hK : 1 ≤ K)
    (h : ∀ᶠ X : ℕ in atTop, (X : ℝ) ≤ K * (Nat.count IsQueneau X : ℝ) * Real.log X) :
    ∀ᶠ X : ℕ in atTop, X ≤ (Nat.count IsQueneau X)^2 := by
  filter_upwards [h, qLogSmall K (by linarith), eventually_ge_atTop 1] with X hx hs hX
  have hX' : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hh : Real.sqrt X ≤ (Nat.count IsQueneau X : ℝ) := by
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.2 hX')
    rw [Real.mul_self_sqrt hX'.le]
    calc
      _ ≤ K * (Nat.count IsQueneau X : ℝ) * Real.log X := hx
      _ = (Nat.count IsQueneau X : ℝ) * (K * Real.log X) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  have hh' := pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2
  rw [Real.sq_sqrt hX'.le] at hh'
  exact_mod_cast hh'

lemma qInfinite
    (h : ∀ᶠ X : ℕ in atTop, X ≤ (Nat.count IsQueneau X)^2) :
    (Set.ofPred IsQueneau).Infinite := by
  intro hf
  obtain ⟨X,hx,hl⟩ := (h.and (eventually_gt_atTop (hf.toFinset.card^2))).exists
  exact hl.not_ge (hx.trans (Nat.pow_le_pow_left (Nat.count_le_card hf X) _))

-- Nat.count counts strictly below X. At a n it therefore equals n-1.
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a054639_c2.main := by
  intro h1 h2
  obtain ⟨K,hK,h⟩ := qCountLower h1 h2
  have hpow := qPowerBound K hK h
  have hi := qInfinite hpow
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and (hpow.and qChebyshev))
  refine ⟨1/16, 2*K, by norm_num, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (N+2)] with n hn
  have hna : n-1 ≤ a n := Nat.le_nth (fun hf => (hi hf).elim)
  have hcnt : Nat.count IsQueneau (a n) = n-1 := Nat.count_nth_of_infinite hi _
  obtain ⟨hl, hu, hc⟩ := hN (a n) (by omega)
  rw [hcnt] at hl hu hc
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have ha : (0 : ℝ) < a n := by exact_mod_cast (show 0 < a n by omega)
  have hna' : (n : ℝ) ≤ 2 * (a n : ℝ) := by exact_mod_cast (show n ≤ 2*a n by omega)
  have hsub : ((n-1 : ℕ) : ℝ) = n-1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hsub] at hl hc
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  constructor
  · have hl1 := Real.log_le_log (by linarith : (0 : ℝ) < n) hna'
    have hcmp := mul_le_mul (show (n : ℝ)/2 ≤ n-1 by linarith) hl1 hlog (by linarith)
    linarith only [hcmp,hc]
  · have hsq : (a n : ℝ) ≤ (n : ℝ)^2 := by
      exact_mod_cast hu.trans (Nat.pow_le_pow_left (Nat.sub_le n 1) 2)
    have hl2 := Real.log_le_log ha hsq
    rw [Real.log_pow, Nat.cast_ofNat] at hl2
    have hkn : 0 ≤ K * ((n : ℝ)-1) := mul_nonneg (by linarith) (by linarith)
    calc
      _ ≤ K * ((n : ℝ)-1) * Real.log (a n) := hl
      _ ≤ K * ((n : ℝ)-1) * (2*Real.log n) := mul_le_mul_of_nonneg_left hl2 hkn
      _ ≤ K * (n : ℝ) * (2*Real.log n) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
          (by positivity)
      _ = _ := by ring

end OMA.R_oeis_a054639_c2_R1
