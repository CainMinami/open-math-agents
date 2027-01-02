import OMAStatements.S_oeis_a390352_c2

-- Reduction oeis-a390352-c2.R1 of A390352: Least positive integer m such that (2*n-1)*(prime(m)+prime(m+1)+prime(m+2)) = prime(k)+prime(k+1)+prime(k+2) for some k > 0.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a390352_c2_R1

-- A sifted lower bound. The translates may be composite and there are no
-- restrictions on the intervening integers. The offsets can vary with w.
-- The six affine forms use the gap parametrization discussed on the board
-- by @perturbedmuffin. No local admissibility claim for fixed gaps is used.
def H1 : Prop :=
  ∀ q : ℕ, 5 ≤ q → Odd q → ∀ N : ℕ,
    ∃ w Y a b c d e f : ℕ, ∃ T : Finset ℕ,
      N ≤ w ∧ w^2 ≤ Y ∧ 2^(w^4) ≤ Y^2 ∧
      a < b ∧ b < c ∧ c < 6*q*w^2 ∧ d < e ∧ e < f ∧ f < 6*q*w^2 ∧
      q*(a+b+c) = d+e+f ∧
      (∀ x ∈ T, Y^2 ≤ x ∧ x < 2*Y^2 ∧
        (∀ i ∈ ({a,b,c} : Finset ℕ), Y ≤ w*(x+i).minFac) ∧
        (∀ j ∈ ({d,e,f} : Finset ℕ), Y ≤ w*(q*x+j).minFac)) ∧
      (12*q+48)*Y^2 < T.card*w^25

-- An upper bound for seven prime values, with no constraint on their sums.
-- Adding a prime in a gap gives one such configuration.
def H2 : Prop :=
  ∀ q : ℕ, 5 ≤ q → Odd q → ∃ N : ℕ, ∀ w Y : ℕ, N ≤ w → w^2 ≤ Y → 2^(w^4) ≤ Y^2 →
    ∀ A B T : Finset ℕ, A.card + B.card = 7 →
      (∀ i ∈ A, i < 6*q*w^2) → (∀ j ∈ B, j < 6*q*w^2) →
      (∀ x ∈ T, Y^2 ≤ x ∧ x < 2*Y^2 ∧
        (∀ i ∈ A, (x+i).Prime) ∧ (∀ j ∈ B, (q*x+j).Prime)) →
      T.card*w^27 ≤ Y^2

-- An upper bound on a single residue class for six sifted values.
-- A composite survivor lies in one of these classes for its least factor.
def H3 : Prop :=
  ∀ q : ℕ, 5 ≤ q → Odd q → ∃ N : ℕ, ∀ w Y : ℕ, N ≤ w → w^2 ≤ Y → 2^(w^4) ≤ Y^2 →
    ∀ A B : Finset ℕ, A.card = 3 → B.card = 3 →
      (∀ i ∈ A, i < 6*q*w^2) → (∀ j ∈ B, j < 6*q*w^2) →
      ∀ p : ℕ, p.Prime → Y ≤ w*p → p ≤ w*Y → ∀ T : Finset ℕ,
      (∀ x ∈ T, ∀ y ∈ T, x % p = y % p) →
      (∀ x ∈ T, Y^2 ≤ x ∧ x < 2*Y^2 ∧
        (∀ i ∈ A, Y ≤ w*(x+i).minFac) ∧ (∀ j ∈ B, Y ≤ w*(q*x+j).minFac)) →
      T.card*w^23*p ≤ Y^2

-- The count starts above (12q+48) Y² / w²⁵. For each of the six positions,
-- the possible least factors lie between Y/w and wY. Chebyshev's estimate
-- and the residue bound together cost at most 8 Y² / w²⁵ per position.
-- At most 12q w² possible extra positions remain, each costing Y² / w²⁷.
-- This leaves a translate for which both triples are consecutive.
-- Estimate the possible least factors of a composite survivor.
lemma band_count {w Y : ℕ} (hw : 0 < w) (hyw : w^2 ≤ Y)
    (hscale : 2^(w^4) ≤ Y^2) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ Y ≤ w*p ∧ p ≤ w*Y) :
    P.card * w^3 ≤ 8 * Y := by
  have hsub : P ⊆ (Finset.Ioc 0 (w*Y)).filter Nat.Prime := by
    intro p hp
    obtain ⟨pr, _, hi⟩ := hP p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨pr.pos, hi⟩, pr⟩
  have step (p : ℕ) (hp : p ∈ P) :
      (w : ℝ)^4 * Real.log 2 ≤ 4 * Real.log p := by
    obtain ⟨pr, lo, _⟩ := hP p hp
    have hwp : w ≤ p := Nat.le_of_mul_le_mul_left
      (by rw [← pow_two]; exact hyw.trans lo) hw
    have hpp : 2^(w^4) ≤ p^4 := calc
      2^(w^4) ≤ Y^2 := hscale
      _ ≤ (p^2)^2 := Nat.pow_le_pow_left (by
        rw [pow_two]; exact lo.trans (Nat.mul_le_mul_right _ hwp)) 2
      _ = p^4 := by ring
    have hh : (2 : ℝ)^(w^4) ≤ (p : ℝ)^4 := by exact_mod_cast hpp
    have hl := Real.log_le_log (by positivity) hh
    rw [Real.log_pow, Real.log_pow] at hl
    push_cast at hl
    exact hl
  have ht : (∑ p ∈ P, Real.log p) ≤ Real.log 4 * (↑(w*Y : ℕ) : ℝ) := by
    apply le_trans _ (Chebyshev.theta_le_log4_mul_x (by positivity))
    unfold Chebyshev.theta
    rw [Nat.floor_natCast]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
    intro i hi _
    exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hi).2.one_le)
  have hs : (P.card : ℝ) * ((w : ℝ)^4 * Real.log 2) ≤
      4 * (Real.log 4 * (↑(w*Y : ℕ) : ℝ)) := calc
    _ = ∑ _p ∈ P, (w : ℝ)^4 * Real.log 2 := by simp
    _ ≤ ∑ p ∈ P, 4 * Real.log p := Finset.sum_le_sum step
    _ = 4 * ∑ p ∈ P, Real.log p := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by norm_num)
  have log4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  rw [log4] at hs
  push_cast at hs
  have hpos : 0 < (w : ℝ) * Real.log 2 :=
    mul_pos (by exact_mod_cast hw) (Real.log_pos (by norm_num))
  have hfin : (P.card : ℝ) * (w : ℝ)^3 ≤ 8 * (Y : ℝ) := by
    apply le_of_mul_le_mul_right _ hpos
    linarith only [hs]
  exact_mod_cast hfin

lemma cover_count (T I : Finset ℕ) (pieces : ℕ → Finset ℕ) (r cost : ℕ)
    (hcover : ∀ x ∈ T, ∃ i ∈ I, x ∈ pieces i)
    (hbound : ∀ i ∈ I, (pieces i).card * r ≤ cost) :
    T.card * r ≤ I.card * cost := by
  have sub : T ⊆ I.biUnion pieces := fun x hx => Finset.mem_biUnion.mpr (hcover x hx)
  calc
    _ ≤ (∑ i ∈ I, (pieces i).card) * r :=
      Nat.mul_le_mul_right r ((Finset.card_le_card sub).trans Finset.card_biUnion_le)
    _ = ∑ i ∈ I, (pieces i).card * r := Finset.sum_mul ..
    _ ≤ ∑ _i ∈ I, cost := Finset.sum_le_sum hbound
    _ = _ := by simp

lemma composite_cost {w Y m i : ℕ} (T : Finset ℕ)
    (hw : 0 < w) (hyw : w^2 ≤ Y) (hscale : 2^(w^4) ≤ Y^2)
    (hm : 0 < m) (hmw : m < w)
    (hslice : ∀ p : ℕ, p.Prime → Y ≤ w*p → p ≤ w*Y → ∀ U : Finset ℕ,
      U ⊆ T → (∀ x ∈ U, ∀ y ∈ U, x % p = y % p) → U.card*w^23*p ≤ Y^2)
    (hv : ∀ x ∈ T, 1 < m*x+i ∧ m*x+i ≤ (w*Y)^2 ∧ Y ≤ w*(m*x+i).minFac) :
    (T.filter (fun x => ¬ (m*x+i).Prime)).card * w^25 ≤ 8*Y^2 := by
  let P := (Finset.Icc 1 (w*Y)).filter (fun p => p.Prime ∧ Y ≤ w*p)
  have mem (p : ℕ) (hp : p ∈ P) : p.Prime ∧ Y ≤ w*p ∧ p ≤ w*Y :=
    ⟨(Finset.mem_filter.mp hp).2.1, (Finset.mem_filter.mp hp).2.2,
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩
  let fiber := fun p : ℕ => T.filter (fun x => p ∣ m*x+i)
  have hcov : ∀ x ∈ T.filter (fun x => ¬ (m*x+i).Prime), ∃ p ∈ P, x ∈ fiber p := by
    intro x hx
    obtain ⟨xt, np⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx1, hhi, hlo⟩ := hv x xt
    have pr := Nat.minFac_prime (show m*x+i ≠ 1 by omega)
    have up : (m*x+i).minFac ≤ w*Y := by
      have h := (Nat.minFac_sq_le_self (show 0 < m*x+i by omega) np).trans hhi
      by_contra! hlt
      rw [pow_two, pow_two] at h
      exact (Nat.mul_self_lt_mul_self hlt).not_ge h
    exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨pr.one_le, up⟩, pr, hlo⟩,
      Finset.mem_filter.mpr ⟨xt, Nat.minFac_dvd _⟩⟩
  have bound : ∀ p ∈ P, (fiber p).card * w^22 ≤ Y := by
    intro p hp
    obtain ⟨pr, lo, hi⟩ := mem p hp
    have hwp : w ≤ p := Nat.le_of_mul_le_mul_left
      (by rw [← pow_two]; exact hyw.trans lo) hw
    have cp : p.Coprime m := pr.coprime_iff_not_dvd.mpr
      (fun dv => (hmw.trans_le hwp).not_ge (Nat.le_of_dvd hm dv))
    have hc := hslice p pr lo hi (fiber p) (Finset.filter_subset _ _) (by
      intro x hx y hy
      have ax := Nat.modEq_zero_iff_dvd.mpr (Finset.mem_filter.mp hx).2
      have ay := Nat.modEq_zero_iff_dvd.mpr (Finset.mem_filter.mp hy).2
      exact Nat.ModEq.cancel_left_of_coprime cp
        (Nat.ModEq.add_right_cancel (Nat.ModEq.refl i) (ax.trans ay.symm)))
    have hY : 0 < Y := lt_of_lt_of_le (by positivity) hyw
    apply Nat.le_of_mul_le_mul_right _ hY
    calc
      _ ≤ (fiber p).card * w^22 * (w*p) := Nat.mul_le_mul_left _ lo
      _ = (fiber p).card * w^23 * p := by ring
      _ ≤ Y^2 := hc
      _ = _ := pow_two _
  have hh := cover_count _ P fiber _ _ hcov bound
  calc
    _ = (T.filter (fun x => ¬ (m*x+i).Prime)).card * w^22 * w^3 := by ring
    _ ≤ P.card * Y * w^3 := Nat.mul_le_mul_right _ hh
    _ = P.card * w^3 * Y := by ring
    _ ≤ 8 * Y * Y := Nat.mul_le_mul_right _ (band_count hw hyw hscale P mem)
    _ = _ := by ring

lemma form_size {w Y m q i x : ℕ} (hm : 0 < m) (hmq : m ≤ q) (hmw : 8*q ≤ w)
    (hy : w^2 ≤ Y) (hx : Y^2 ≤ x) (hx' : x < 2*Y^2)
    (hi : i < 6*q*w^2) : 1 < m*x+i ∧ m*x+i ≤ (w*Y)^2 := by
  have hw : 1 < w := by omega
  have hwy : w ≤ w^2 := by nlinarith
  have hY : Y ≤ Y^2 := by nlinarith
  have hmx := Nat.le_mul_of_pos_left x hm
  constructor
  · omega
  calc
    _ ≤ q*(2*Y^2)+6*q*Y^2 :=
      Nat.add_le_add (Nat.mul_le_mul hmq hx'.le)
        (hi.le.trans (Nat.mul_le_mul_left _ (hy.trans hY)))
    _ = (8*q)*Y^2 := by ring
    _ ≤ w^2*Y^2 := Nat.mul_le_mul_right _ (hmw.trans hwy)
    _ = _ := (mul_pow _ _ _).symm

lemma extra_cost {q w Y : ℕ} (A B G : Finset ℕ)
    (hw : 0 < w) (ca : A.card = 3) (cb : B.card = 3)
    (ha : ∀ i ∈ A, i < 6*q*w^2) (hb : ∀ i ∈ B, i < 6*q*w^2)
    (hg : ∀ x ∈ G, Y^2 ≤ x ∧ x < 2*Y^2 ∧
      (∀ i ∈ A, (x+i).Prime) ∧ (∀ j ∈ B, (q*x+j).Prime))
    (hseven : ∀ D E U : Finset ℕ, D.card + E.card = 7 →
      (∀ i ∈ D, i < 6*q*w^2) → (∀ j ∈ E, j < 6*q*w^2) →
      (∀ x ∈ U, Y^2 ≤ x ∧ x < 2*Y^2 ∧
        (∀ i ∈ D, (x+i).Prime) ∧ (∀ j ∈ E, (q*x+j).Prime)) →
      U.card*w^27 ≤ Y^2)
    (hbad : ∀ x ∈ G, ∃ i < 6*q*w^2,
      (i ∉ A ∧ (x+i).Prime) ∨ (i ∉ B ∧ (q*x+i).Prime)) :
    G.card*w^25 ≤ 12*q*Y^2 := by
  classical
  let S := fun i : ℕ => G.filter (fun x => i ∉ A ∧ (x+i).Prime)
  let R := fun i : ℕ => G.filter (fun x => i ∉ B ∧ (q*x+i).Prime)
  have bound : ∀ i ∈ Finset.range (6*q*w^2), (S i ∪ R i).card * w^27 ≤ 2*Y^2 := by
    intro i hi
    have hlt := Finset.mem_range.mp hi
    have left : (S i).card*w^27 ≤ Y^2 := by
      by_cases h : i ∈ A
      · simp [S, h]
      apply hseven (insert i A) B (S i) (by simp [h, ca, cb])
        (by simpa using And.intro hlt ha) hb
      intro x hx
      obtain ⟨xt, _, pr⟩ := Finset.mem_filter.mp hx
      obtain ⟨lo, up, l, r⟩ := hg x xt
      exact ⟨lo, up, by simpa using And.intro pr l, r⟩
    have right : (R i).card*w^27 ≤ Y^2 := by
      by_cases h : i ∈ B
      · simp [R, h]
      apply hseven A (insert i B) (R i) (by simp [h, ca, cb])
        ha (by simpa using And.intro hlt hb)
      intro x hx
      obtain ⟨xt, _, pr⟩ := Finset.mem_filter.mp hx
      obtain ⟨lo, up, l, r⟩ := hg x xt
      exact ⟨lo, up, l, by simpa using And.intro pr r⟩
    apply (Nat.mul_le_mul_right _ (Finset.card_union_le _ _)).trans
    rw [Nat.add_mul, two_mul]
    exact Nat.add_le_add left right
  have hcov : ∀ x ∈ G, ∃ i ∈ Finset.range (6*q*w^2), x ∈ S i ∪ R i := by
    intro x hx
    obtain ⟨i, hi, hor⟩ := hbad x hx
    exact ⟨i, Finset.mem_range.mpr hi, Finset.mem_union.mpr
      (hor.imp (fun h => Finset.mem_filter.mpr ⟨hx, h⟩)
        (fun h => Finset.mem_filter.mpr ⟨hx, h⟩))⟩
  have hc := cover_count G _ (fun i => S i ∪ R i) _ _ hcov bound
  rw [Finset.card_range] at hc
  apply Nat.le_of_mul_le_mul_right _ (show 0 < w^2 by positivity)
  calc
    _ = G.card * w^27 := by ring
    _ ≤ _ := hc
    _ = _ := by ring

lemma trim_composites {q w Y : ℕ} (A B T : Finset ℕ) (hq : 5 ≤ q) (hw : 8*q ≤ w)
    (hy : w^2 ≤ Y) (hs : 2^(w^4) ≤ Y^2)
    (ca : A.card = 3) (cb : B.card = 3)
    (ha : ∀ i ∈ A, i < 6*q*w^2) (hb : ∀ i ∈ B, i < 6*q*w^2)
    (ht : ∀ x ∈ T, Y^2 ≤ x ∧ x < 2*Y^2 ∧
      (∀ i ∈ A, Y ≤ w*(x+i).minFac) ∧ (∀ j ∈ B, Y ≤ w*(q*x+j).minFac))
    (hslice : ∀ p : ℕ, p.Prime → Y ≤ w*p → p ≤ w*Y → ∀ U : Finset ℕ,
      U ⊆ T → (∀ x ∈ U, ∀ y ∈ U, x % p = y % p) → U.card*w^23*p ≤ Y^2)
    (hlarge : (12*q+48)*Y^2 < T.card*w^25) :
    ∃ G : Finset ℕ, 12*q*Y^2 < G.card*w^25 ∧
      ∀ x ∈ G, Y^2 ≤ x ∧ x < 2*Y^2 ∧
        (∀ i ∈ A, (x+i).Prime) ∧ (∀ j ∈ B, (q*x+j).Prime) := by
  let C := fun m i : ℕ => T.filter (fun x => ¬ (m*x+i).Prime)
  have cost (m : ℕ) (hm : 0 < m) (hmq : m ≤ q) (D : Finset ℕ)
      (hd : ∀ i ∈ D, i < 6*q*w^2)
      (hr : ∀ x ∈ T, ∀ i ∈ D, Y ≤ w*(m*x+i).minFac) :
      (D.biUnion (C m)).card*w^25 ≤ D.card*(8*Y^2) := by
    apply cover_count _ D (C m) _ _ (fun _ hx => Finset.mem_biUnion.mp hx)
    intro i hi
    apply composite_cost T (by omega) hy hs hm (by omega) hslice
    intro x hx
    obtain ⟨l, u⟩ := form_size hm hmq hw hy (ht x hx).1 (ht x hx).2.1 (hd i hi)
    exact ⟨l, u, hr x hx i hi⟩
  have L := cost 1 (by decide) (by omega) A ha (by
    intro x hx
    simpa only [one_mul] using (ht x hx).2.2.1)
  have R := cost q (by omega) le_rfl B hb (fun x hx => (ht x hx).2.2.2)
  rw [ca] at L
  rw [cb] at R
  let U := A.biUnion (C 1) ∪ B.biUnion (C q)
  refine ⟨T \ U, ?_, ?_⟩
  · have h1 : T.card ≤ (T \ U).card + U.card := by
      apply le_trans _ (Finset.card_union_le (T \ U) U)
      exact Finset.card_le_card (by
        intro x hx
        by_cases h : x ∈ U <;> simp [h, hx])
    have h2 : U.card ≤ (A.biUnion (C 1)).card + (B.biUnion (C q)).card :=
      Finset.card_union_le _ _
    have h3 := Nat.mul_le_mul_right (w^25) (h1.trans (Nat.add_le_add_left h2 _))
    rw [Nat.add_mul, Nat.add_mul] at h3
    linarith only [hlarge, h3, L, R]
  · intro x hx
    obtain ⟨xt, hu⟩ := Finset.mem_sdiff.mp hx
    refine ⟨(ht x xt).1, (ht x xt).2.1, ?_, ?_⟩
    · intro i hi
      by_contra hn
      exact hu (Finset.mem_union.mpr (.inl (Finset.mem_biUnion.mpr
        ⟨i, hi, Finset.mem_filter.mpr ⟨xt, by simpa only [one_mul] using hn⟩⟩)))
    · intro i hi
      by_contra hn
      exact hu (Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr
        ⟨i, hi, Finset.mem_filter.mpr ⟨xt, hn⟩⟩)))

lemma count_gap {a b : ℕ} (ha : a.Prime) (hab : a < b)
    (hg : ∀ x : ℕ, a < x → x < b → ¬ x.Prime) :
    Nat.count Nat.Prime b = Nat.count Nat.Prime a + 1 := by
  induction b, hab using Nat.le_induction with
  | base => simp [Nat.count_succ, ha]
  | succ b h ih =>
    rw [Nat.count_succ, ih (by exact fun x ax xb => hg x ax (by omega))]
    simp [hg b h (by omega)]

lemma triple {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a < b) (hbc : b < c)
    (h₁ : ∀ x : ℕ, a < x → x < b → ¬ x.Prime)
    (h₂ : ∀ x : ℕ, b < x → x < c → ¬ x.Prime) :
    ∃ j, OMA.S_oeis_a390352_c2.sum3 j = a + b + c := by
  refine ⟨Nat.count Nat.Prime a, ?_⟩
  have e := count_gap ha hab h₁
  have f := count_gap hb hbc h₂
  have g : Nat.count Nat.Prime a + 2 = Nat.count Nat.Prime c := by omega
  unfold OMA.S_oeis_a390352_c2.sum3
  rw [g, ← e, Nat.nth_count (p := Nat.Prime) ha, Nat.nth_count (p := Nat.Prime) hb,
    Nat.nth_count (p := Nat.Prime) hc]

lemma two_triples {q x y : ℕ} (hx : ∃ j, OMA.S_oeis_a390352_c2.sum3 j = x) (hy : ∃ k, OMA.S_oeis_a390352_c2.sum3 k = y)
    (he : q * x = y) : ∃ j k, q * OMA.S_oeis_a390352_c2.sum3 j = OMA.S_oeis_a390352_c2.sum3 k := by
  obtain ⟨j, rfl⟩ := hx
  obtain ⟨k, rfl⟩ := hy
  exact ⟨j, k, he⟩

lemma three : ∃ j k, 3 * OMA.S_oeis_a390352_c2.sum3 j = OMA.S_oeis_a390352_c2.sum3 k := by
  apply two_triples (x := 53 + 59 + 61) (y := 167 + 173 + 179)
  · apply triple <;> first | (solve | norm_num) | (intro x h g; interval_cases x <;> norm_num)
  · apply triple <;> first | (solve | norm_num) | (intro x h g; interval_cases x <;> norm_num)
  · norm_num

lemma from_offsets {x a b c M : ℕ} (hab : a < b) (hbc : b < c) (hcm : c < M)
    (hp : ∀ i ∈ ({a,b,c} : Finset ℕ), (x+i).Prime)
    (hn : ∀ i < M, i ∉ ({a,b,c} : Finset ℕ) → ¬ (x+i).Prime) :
    ∃ j, OMA.S_oeis_a390352_c2.sum3 j = x+a + (x+b) + (x+c) := by
  apply triple (hp a (by simp)) (hp b (by simp)) (hp c (by simp)) (by omega) (by omega)
  · intro z h₁ h₂ h
    apply hn (z-x) (by omega) (by simp; omega)
    rwa [Nat.add_sub_of_le (show x ≤ z by omega)]
  · intro z h₁ h₂ h
    apply hn (z-x) (by omega) (by simp; omega)
    rwa [Nat.add_sub_of_le (show x ≤ z by omega)]

lemma big_odd (hl : H1) (h7 : H2) (hr : H3) (q : ℕ) (hq : 5 ≤ q) (ho : Odd q) :
    ∃ j k, q * OMA.S_oeis_a390352_c2.sum3 j = OMA.S_oeis_a390352_c2.sum3 k := by
  obtain ⟨N, ub⟩ := h7 q hq ho
  obtain ⟨K, sl⟩ := hr q hq ho
  obtain ⟨w, Y, a, b, c, d, e, f, T, hw, hy, hs, ab, bc, cc, de, ef, ff,
    he, ht, mass⟩ := hl q hq ho (N+K+8*q)
  let A : Finset ℕ := {a,b,c}
  let B : Finset ℕ := {d,e,f}
  have ca : A.card = 3 := by simp [A, ab.ne, bc.ne, (ab.trans bc).ne]
  have cb : B.card = 3 := by simp [B, de.ne, ef.ne, (de.trans ef).ne]
  have ha : ∀ i ∈ A, i < 6*q*w^2 := by simp [A]; omega
  have hb : ∀ i ∈ B, i < 6*q*w^2 := by simp [B]; omega
  have hsli := sl w Y (by omega) hy hs A B ca cb ha hb
  obtain ⟨G, large, hg⟩ := trim_composites A B T hq (by omega) hy hs ca cb ha hb ht
    (fun p pr lo hi U sub eq => hsli p pr lo hi U eq (fun x hx => ht x (sub hx))) mass
  by_contra hnone
  apply large.not_ge
  apply extra_cost A B G (by omega) ca cb ha hb hg (ub w Y (by omega) hy hs)
  intro x hx
  by_contra hno
  obtain ⟨_, _, left, right⟩ := hg x hx
  have l := from_offsets ab bc cc left (by
    intro i hi hn p
    exact hno ⟨i, hi, Or.inl ⟨hn, p⟩⟩)
  have r := from_offsets de ef ff right (by
    intro i hi hn p
    exact hno ⟨i, hi, Or.inr ⟨hn, p⟩⟩)
  apply hnone
  apply two_triples l r
  linear_combination he

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a390352_c2.main := by
  intro hl h7 hr
  intro n hn
  by_cases he : n = 1
  · subst n
    exact ⟨0, 0, by simp⟩
  by_cases ht : n = 2
  · subst n
    exact three
  exact big_odd hl h7 hr _ (by omega) ⟨n-1, by omega⟩

end OMA.R_oeis_a390352_c2_R1
