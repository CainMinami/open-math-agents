import OMAStatements.S_oeis_a242754

-- Reduction oeis-a242754.R1 of A242754: Positive integers k such that k*p == 1 (mod prime(k)) for some prime p < prime(k).
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a242754_R1

open Finset
open OMA.S_oeis_a242754 (pr T)

-- On the interval sqrt X < n ≤ X give each occurrence of the inverse
-- at k weight pr k - 1, the number of nonzero residues at that index.
-- Subtract N at every n to compare this sample with uniform counting.
-- All estimates here concern the actual finite sums.

-- Bound the discrepancy on multiples of small divisors.
def H1 : Prop :=
  ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
    let X := pr N
    let t := X.sqrt.sqrt
    let s := Ioc X.sqrt X
    let w := fun n : ℕ =>
      (∑ k ∈ Ioc N (2*N) with ((k : ZMod (pr k))⁻¹).val = n,
        ((pr k : ℤ) - 1)) - (N : ℤ)
    2 * (∑ d ∈ Icc 1 t, |∑ n ∈ s with d ∣ n, w n|) ≤ (N : ℤ) * ↑(N-X.sqrt)

-- For larger divisors j = d*p, require d ≤ t and p the least prime
-- factor of j. Only count products j*b with no prime below p dividing b.
def H2 : Prop :=
  ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧
    let X := pr N
    let t := X.sqrt.sqrt
    let s := Ioc X.sqrt X
    let w := fun n : ℕ =>
      (∑ k ∈ Ioc N (2*N) with ((k : ZMod (pr k))⁻¹).val = n,
        ((pr k : ℤ) - 1)) - (N : ℤ)
    2 * (∑ j ∈ Ioc t X.sqrt with j / j.minFac ≤ t,
      |∑ n ∈ s with j ∣ n ∧ j.minFac ≤ (n/j).minFac, w n|) < (N : ℤ) * ↑(N-X.sqrt)

-- The inverse used in the OEIS A242754 test is the unique possible witness.
lemma pr_bounds {k : ℕ} (hk : 0 < k) : (pr k).Prime ∧ k < pr k := by
  unfold pr
  have h : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have h2 := h.add_le_nat (k - 1) 0
  rw [Nat.nth_prime_zero_eq_two, add_zero] at h2
  refine ⟨Nat.prime_nth_prime _, ?_⟩
  omega

lemma residue_spec {k : ℕ} (hk : 0 < k) :
    let r := ((k : ZMod (pr k))⁻¹).val
    r < pr k ∧ k * r ≡ 1 [MOD pr k] := by
  obtain ⟨hp, hkp⟩ := pr_bounds hk
  have : NeZero (pr k) := ⟨hp.ne_zero⟩
  have hc := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk hkp)
  refine ⟨ZMod.val_lt _, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.mul_inv_eq_gcd,
    ZMod.val_natCast, Nat.mod_eq_of_lt hkp, hc.symm.gcd_eq_one]

lemma inverse_iff {k : ℕ} (hk : 0 < k) :
    T k ↔ ((k : ZMod (pr k))⁻¹).val.Prime := by
  obtain ⟨hlt, hm⟩ := residue_spec hk
  refine ⟨?_, fun hp => ⟨hk, _, hp, hlt, hm⟩⟩
  rintro ⟨_, p, hp, hpk, he⟩
  obtain ⟨hq,hkq⟩ := pr_bounds hk
  have hc := hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk hkq)
  have heq := ((he.trans hm.symm).cancel_left_of_coprime hc.gcd_eq_one).eq_of_lt_of_lt hpk hlt
  rwa [← heq]

lemma fac_after_mul {d p : ℕ} (hp : p.Prime) (hd : 0 < d)
    (hlt : d = 1 ∨ p < d.minFac) : (d*p).minFac = p := by
  rcases hlt with rfl | hlt
  · simpa using hp.minFac_eq
  have h : 1 < d*p := hp.one_lt.trans_le (Nat.le_mul_of_pos_left p hd)
  have hf := Nat.minFac_prime h.ne'
  refine le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_left _ _)) ?_
  rcases hf.dvd_mul.mp (Nat.minFac_dvd _) with h1 | h2
  · exact hlt.le.trans (Nat.minFac_le_of_dvd hf.two_le h1)
  · simpa only [hp.minFac_eq] using Nat.minFac_le_of_dvd hf.two_le h2

lemma fac_quotient {a : ℕ} (hd : a.minFac < a) :
    a.minFac ≤ (a / a.minFac).minFac := by
  have hf := Nat.minFac_dvd a
  have hq : a / a.minFac ≠ 1 := by
    intro he
    have := Nat.div_mul_cancel hf
    rw [he, one_mul] at this
    omega
  exact Nat.minFac_le_of_dvd (Nat.minFac_prime hq).two_le
    (dvd_trans (Nat.minFac_dvd _) (Nat.div_dvd_of_dvd hf))

-- For n divisible by d, the least prime of n/d is p precisely when
-- removing p leaves no smaller prime. The strict bound rules out a unit.
lemma fac_equiv {n d p : ℕ} (hd : d ∣ n) (hp : p.Prime) (hlt : d*p < n) :
    (n / d).minFac = p ↔ d*p ∣ n ∧ p ≤ (n / (d*p)).minFac := by
  have h : p < n/d := by
    by_contra! hle
    exact hlt.not_ge ((Nat.mul_div_cancel' hd).symm.le.trans (Nat.mul_le_mul_left _ hle))
  rw [← Nat.dvd_div_iff_mul_dvd hd, ← Nat.div_div_eq_div_mul]
  constructor
  · intro he
    rw [← he]
    exact ⟨Nat.minFac_dvd _, fac_quotient (he ▸ h)⟩
  · rintro ⟨hdiv,hle⟩
    have hf := Nat.minFac_prime (hp.one_lt.trans h).ne'
    refine le_antisymm (Nat.minFac_le_of_dvd hp.two_le hdiv) ?_
    have hh := Nat.minFac_dvd (n / d)
    have hv : (n / d).minFac ∣ p * (n / d / p) := by
      rw [Nat.mul_div_cancel' hdiv]
      exact hh
    rcases hf.dvd_mul.mp hv with h1|h2
    · simpa only [hp.minFac_eq] using Nat.minFac_le_of_dvd hf.two_le h1
    · exact hle.trans (Nat.minFac_le_of_dvd hf.two_le h2)

-- Partition the excluded multiples of d by the least prime p of n/d.
-- Each part occurs at j = d*p in the sum on the right. The absolute
-- values allow extra nonnegative terms such as repeated prime factors.
lemma sift_row (s : Finset ℕ) (w : ℕ → ℤ) {Y d Z : ℕ}
    (hs : ∀ n ∈ s, Y < n) (hd : 1 ≤ d) (hy : d ≤ Y)
    (hlim : d = 1 ∨ Z ≤ d.minFac)
    (hprod : ∀ p, p < Z → d*p ≤ Y) :
    |∑ n ∈ s with d ∣ n ∧ Z ≤ (n/d).minFac, w n| ≤
      |∑ n ∈ s with d ∣ n, w n| +
      ∑ j ∈ Ioc 1 Y with j / j.minFac = d,
        |∑ n ∈ s with j ∣ n ∧ j.minFac ≤ (n/j).minFac, w n| := by
  let A := s.filter fun n => d ∣ n
  let C := A.filter fun n => ¬ Z ≤ (n/d).minFac
  let P := (Ico 2 Z).filter Nat.Prime
  let f (j : ℕ) : ℤ := ∑ n ∈ s with j ∣ n ∧ j.minFac ≤ (n/j).minFac, w n
  have hpart : ∑ n ∈ s with d ∣ n ∧ Z ≤ (n/d).minFac, w n =
      (∑ n ∈ A, w n) - ∑ n ∈ C, w n := by
    apply eq_sub_iff_add_eq.mpr
    have hh := sum_filter_add_sum_filter_not A (fun n => Z ≤ (n/d).minFac) w
    dsimp only [A] at hh
    rw [filter_filter] at hh
    exact hh
  have hmap : ∀ n ∈ C, (n/d).minFac ∈ P := by
    intro n hn
    obtain ⟨hnA, hnZ⟩ := mem_filter.mp hn
    obtain ⟨hns, hdn⟩ := mem_filter.mp hnA
    have hne : n/d ≠ 1 := by
      intro he
      have hnY := hs n hns
      have hc := Nat.div_mul_cancel hdn
      rw [he, one_mul] at hc
      omega
    have hp := Nat.minFac_prime hne
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hp.two_le, lt_of_not_ge hnZ⟩, hp⟩
  have hmin : ∀ p ∈ P, (d*p).minFac = p := by
    intro p hp
    obtain ⟨hpZ,hpp⟩ := mem_filter.mp hp
    apply fac_after_mul hpp hd
    exact hlim.imp_right fun h => (mem_Ico.mp hpZ).2.trans_le h
  have hsum : (∑ n ∈ C, w n) = ∑ p ∈ P, f (d*p) := by
    rw [← sum_fiberwise_of_maps_to (g := fun n => (n/d).minFac) hmap w]
    apply sum_congr rfl
    intro p hp
    obtain ⟨hpZ,hpp⟩ := mem_filter.mp hp
    have hlt := (mem_Ico.mp hpZ).2
    unfold f
    rw [hmin p hp]
    apply sum_congr _ (fun _ _ => rfl)
    ext n
    simp only [C, A, mem_filter]
    constructor
    · rintro ⟨⟨⟨hn,hdn⟩,_⟩,he⟩
      exact ⟨hn, (fac_equiv hdn hpp ((hprod p hlt).trans_lt (hs n hn))).mp he⟩
    · rintro ⟨hn, hv, hq⟩
      have hdn : d ∣ n := dvd_trans (dvd_mul_right _ _) hv
      have he := (fac_equiv hdn hpp ((hprod p hlt).trans_lt (hs n hn))).mpr ⟨hv,hq⟩
      exact ⟨⟨⟨hn,hdn⟩, by omega⟩,he⟩
  have hsub : P.image (fun p => d*p) ⊆ (Ioc 1 Y).filter (fun j => j / j.minFac = d) := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    obtain ⟨hpZ,hpp⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpp.one_lt.trans_le
      (Nat.le_mul_of_pos_left _ hd), hprod _ (mem_Ico.mp hpZ).2⟩, ?_⟩
    rw [hmin p hp, Nat.mul_div_cancel _ hpp.pos]
  rw [hpart, hsum]
  apply (abs_sub _ _).trans
  apply add_le_add le_rfl
  apply (abs_sum_le_sum_abs _ _).trans
  have hinj : Set.InjOn (fun p => d*p) (P : Set ℕ) :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h
  have h := sum_le_sum_of_subset_of_nonneg (f := fun j => |f j|) hsub
    (fun _ _ _ => abs_nonneg _)
  rw [sum_image hinj] at h
  exact h

lemma prime_slice {X n : ℕ} (hn : n ∈ Ioc X.sqrt X) :
    X.sqrt + 1 ≤ n.minFac ↔ n.Prime := by
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hn
  constructor
  · intro h
    by_contra hp
    have hmin := Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self (by omega) hp).trans h2)
    omega
  · intro hp
    rw [hp.minFac_eq]
    exact h1

-- This sieve inequality holds for arbitrary signed weights. For d ≤ t,
-- every new divisor d*p stays below or at sqrt X since p < minFac d
-- when d > 1. The unique parent j/minFac j prevents double counting.
lemma prime_error {X t : ℕ} (ht : 1 ≤ t) (ht2 : t*t ≤ X.sqrt) (w : ℕ → ℤ) :
    let s := Ioc X.sqrt X
    |∑ n ∈ s with n.Prime, w n| ≤
      (∑ d ∈ Icc 1 t, |∑ n ∈ s with d ∣ n, w n|) +
       ∑ j ∈ Ioc t X.sqrt with j / j.minFac ≤ t,
        |∑ n ∈ s with j ∣ n ∧ j.minFac ≤ (n/j).minFac, w n| := by
  let s := Ioc X.sqrt X
  let T := Icc 1 t
  let J := Ioc 1 X.sqrt
  let V := (Ioc t X.sqrt).filter fun j => j / j.minFac ≤ t
  let F (j : ℕ) := |∑ n ∈ s with j ∣ n ∧ j.minFac ≤ (n/j).minFac, w n|
  let M (d : ℕ) := |∑ n ∈ s with d ∣ n, w n|
  let G (d : ℕ) := ∑ j ∈ J with j / j.minFac = d, F j
  let R := |∑ n ∈ s with n.Prime, w n|
  have hty : t ≤ X.sqrt := (Nat.le_mul_of_pos_right t ht).trans ht2
  have hs : ∀ n ∈ s, X.sqrt < n := fun _ h => (mem_Ioc.mp h).1
  have hroot : R ≤ M 1 + G 1 := by
    have h := sift_row s w hs (d := 1) (Z := X.sqrt+1)
      le_rfl (ht.trans hty) (Or.inl rfl) (by intro p hp; omega)
    have he : (s.filter fun n => 1 ∣ n ∧ X.sqrt+1 ≤ (n/1).minFac) =
        s.filter Nat.Prime := by
      ext n
      simp only [mem_filter, one_dvd, true_and, Nat.div_one]
      exact and_congr_right fun hn => prime_slice hn
    rw [he] at h
    exact h
  have hrest : (∑ d ∈ Ioc 1 t, F d) ≤ ∑ d ∈ Ioc 1 t, (M d + G d) := by
    apply sum_le_sum
    intro d hd
    obtain ⟨hd1,hdt⟩ := mem_Ioc.mp hd
    apply sift_row s w hs hd1.le (hdt.trans hty) (Or.inr le_rfl)
    intro p hp
    have hp' := hp.le.trans ((Nat.minFac_le (by omega)).trans hdt)
    exact (Nat.mul_le_mul hdt hp').trans ht2
  have hmain : R + ∑ d ∈ Ioc 1 t, F d ≤ (∑ d ∈ T, M d) + ∑ d ∈ T, G d := by
    rw [← sum_add_distrib]
    unfold T
    rw [← Ioc_insert_left ht, sum_insert (by simp)]
    exact add_le_add hroot hrest
  -- Sum by parent. The terms indexed by 1 < j ≤ t cancel.
  have htail : (∑ d ∈ T, G d) ≤ (∑ j ∈ Ioc 1 t, F j) + ∑ j ∈ V, F j := by
    have hd : Disjoint (Ioc 1 t) V := by
      rw [Finset.disjoint_left]
      intro j hj hv
      exact (mem_Ioc.mp hj).2.not_gt (mem_Ioc.mp (mem_filter.mp hv).1).1
    unfold G
    rw [sum_fiberwise_eq_sum_filter J T (fun j => j / j.minFac) F, ← sum_union hd]
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      obtain ⟨hj1,hjt⟩ := mem_filter.mp hj
      obtain ⟨h1,h2⟩ := mem_Ioc.mp hj1
      rcases le_or_gt j t with h | h
      · exact mem_union_left _ (mem_Ioc.mpr ⟨h1,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h,h2⟩, (mem_Icc.mp hjt).2⟩)
    · exact fun _ _ _ => abs_nonneg _
  change R ≤ (∑ d ∈ T, M d) + ∑ j ∈ V, F j
  linarith

-- Inject indices above sqrt X through N into primes in the slice.
lemma supply (N : ℕ) :
    N - (pr N).sqrt ≤ ((Ioc (pr N).sqrt (pr N)).filter Nat.Prime).card := by
  have h : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  rw [← Nat.card_Ioc]
  apply card_le_card_of_injOn pr
  · intro k hk
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hk
    obtain ⟨hp, hk'⟩ := pr_bounds (show 0 < k by omega)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h1.trans hk',
      h.monotone (Nat.sub_le_sub_right h2 1)⟩, hp⟩
  · intro a ha b hb hab
    have ha' := (mem_Ioc.mp ha).1
    have hb' := (mem_Ioc.mp hb).1
    have he : a - 1 = b - 1 := h.injective hab
    omega

-- Missing all witnesses forces the full negative weight on every prime.
lemma no_hits (N : ℕ) (hn : 0 < N)
    (hh : ∀ k ∈ Ioc N (2*N), ¬ T k) :
    let X := pr N
    let s := Ioc X.sqrt X
    let w := fun n : ℕ =>
      (∑ k ∈ Ioc N (2*N) with ((k : ZMod (pr k))⁻¹).val = n,
        ((pr k : ℤ) - 1)) - (N : ℤ)
    (N : ℤ) * ↑(N-X.sqrt) ≤ |∑ n ∈ s with n.Prime, w n| := by
  let X := pr N
  let s := Ioc X.sqrt X
  let w := fun n : ℕ =>
      (∑ k ∈ Ioc N (2*N) with ((k : ZMod (pr k))⁻¹).val = n,
        ((pr k : ℤ) - 1)) - (N : ℤ)
  have hw : ∀ n ∈ s.filter Nat.Prime, w n = -(N : ℤ) := by
    intro n h
    have hp := (mem_filter.mp h).2
    have hem : ((Ioc N (2*N)).filter fun k =>
        ((k : ZMod (pr k))⁻¹).val = n) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro k hk
      obtain ⟨hkk,hkn⟩ := mem_filter.mp hk
      apply hh k hkk
      exact (inverse_iff (hn.trans (mem_Ioc.mp hkk).1)).mpr (hkn.symm ▸ hp)
    unfold w
    rw [hem, sum_empty, zero_sub]
  change (N : ℤ) * ↑(N-X.sqrt) ≤ |∑ n ∈ s with n.Prime, w n|
  rw [sum_congr rfl hw, sum_const, nsmul_eq_mul, mul_neg, abs_neg,
    abs_of_nonneg (by positivity), mul_comm _ (N : ℤ)]
  exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (supply N)) (by positivity)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242754.main := by
  intro h1 h2
  obtain ⟨B, hb⟩ := h1
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨N, hN, hlarge⟩ := h2 (max B (a+1))
  have ha : a < N := by omega
  have hn : 0 < N := by omega
  have hsmall := hb N (by omega)
  let X := pr N
  let w := fun n : ℕ =>
      (∑ k ∈ Ioc N (2*N) with ((k : ZMod (pr k))⁻¹).val = n,
        ((pr k : ℤ) - 1)) - (N : ℤ)
  have hX : 1 ≤ X := (pr_bounds hn).1.pos
  have hs : 1 ≤ X.sqrt := Nat.le_sqrt.mpr hX
  have ht : 1 ≤ X.sqrt.sqrt := Nat.le_sqrt.mpr hs
  have herr := prime_error ht (Nat.sqrt_le X.sqrt) w
  by_contra he
  have hnop : ∀ k ∈ Ioc N (2*N), ¬ T k := by
    intro k hk hk'
    exact he ⟨k, hk', ha.trans (mem_Ioc.mp hk).1⟩
  have hmiss := no_hits N hn hnop
  dsimp only at hmiss hsmall hlarge herr
  unfold w X at herr
  linarith

end OMA.R_oeis_a242754_R1
