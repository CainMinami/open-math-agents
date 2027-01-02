import OMAReductions.R_mse_4815847_R2_H1_R1_H2_R1_H1_R1_H1_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d347b22b76f7dd3421da2761e979d8fea92dc2bf/proofs/mse-4815847.R2.H2.R1.H2.R1.H2.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/989ec9ae33ed7b8400ba458e1b2e5130619beb13/proofs/mse-4815847.R2.H2.R1.H2.R1.H1.R1.H2.lean
-- Credit: @sashaMSU for the reflected cut, slope-one case and even-size certificate.

-- Credit: @yi908478-oss
-- Adapted from @mattdax's proof for slopes in (1,2] (PR 373009).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/373009
-- See also the reduction in PR 315009 and the checkTree lemma from PR 249422.
-- Source: https://math.stackexchange.com/questions/4815847

/-!
# Excluding equal cuts with positive coefficients for even rows 304 through 602

Reflect columns by k ↦ r-k, obtaining a prefix cut with slope 1+a/b.
The last row alone exceeds half the total, so its prefix has width at most
N-2. The mass bound prunes small prefixes without a central-point hypothesis.

For d the floor of the slope, adjacent prefix widths differ by d or d+1
when moving backwards, truncated at zero. We test a relaxation in which
the choice may be made independently at each row.

The last two widths m, p suffice to determine at most two possible values
of d. We use a monotone frontier to enumerate their feasible pairs, then
descend with that fixed d. During a multi-column jump we discard a branch
as soon as twice the current prefix sum is below the residual target.
All transitions and cutoffs are justified before using the finite table.
-/

namespace SteepPascal

open Finset OMA.S_mse_4815847 OMA.R_mse_4815847_R2

private def reject (d : ℕ) : ℕ → ℕ → ℕ → Bool → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, t => t != 0
  | m+1, r, skip, pair, c, w, t =>
    if 2*w < t then true else
    let prev := c*(m+1)/(r-m)
    if 0 < skip then reject d m r (skip-1) pair prev (w-c) t
    else
      (!pair || reject d m r 0 false prev (w-c) t) &&
      (if t < w then true else
       if m+1 ≤ d then t != w else
       let u := c*(m+1)/r
       reject d m (r-1) (d-1) true u ((w+u-c-1)/2) (t-w))

private def branches (r m t : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => t != 0
  | p+1, u, v =>
    if 2*v < t then true else
    let j := m-(p+1)
    (decide (j < 1) || reject j (p+1) r 0 false u v t) &&
    (decide (j < 2) || reject (j-1) (p+1) r 0 false u v t) &&
    branches r m t p (u*(p+1)/(r-p)) (v-u)

private def frontier (N t : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel+1, m, p, c, w, u, v =>
    if N-1 ≤ m then true else
    if t < w+v then
      if p = 0 then true else
      frontier N t fuel m (p-1) c w (u*p/(N-p)) (v-u)
    else
      (decide (2*w < t) || branches (N-1) m (t-w) p u v) &&
      let c' := c*(N-m)/(m+1)
      frontier N t fuel (m+1) p c' (w+c') u v

private def test (N : ℕ) : Bool :=
  frontier N (2^N-N-1) (N+N) 0 (N-1) 1 0 1 (2^(N-1)-1)

private def Drops (f : ℕ → ℕ) (d N : ℕ) : Prop :=
  ∀ r < N, f r = f (r+1)-d ∨ f r = f (r+1)-(d+1)

private theorem geometry (N d : ℕ) (hN : 5 ≤ N) (hd : 1 ≤ d) (a b c : ℝ) (hb : b < 0)
    (h1 : 0 ≤ a + d*b) (h2 : a + (d+1:ℝ)*b ≤ 0)
    (hn : side a b c (N,N-1) < 0) :
    ∃ f : ℕ → ℕ, f N < N-1 ∧ (∀ r : ℕ, f r ≤ r) ∧
      (Drops f d N) ∧
      (∑ p ∈ (entries N).filter (fun p => 0 < side a b c p), Nat.choose p.1 p.2) =
        ∑ r ∈ range (N+1), ∑ k ∈ Icc 1 (f r), Nat.choose r k := by
  let s (r : ℕ) := (Ioo 0 r).filter fun k => 0 < side a b c (r,k)
  let f (r : ℕ) := (s r).sup id
  have rowCut (r k : ℕ) :
      (0 < k ∧ k < r) ∧ 0 < side a b c (r,k) ↔ 0 < k ∧ k ≤ f r := by
    constructor
    · intro h
      have hk : k ∈ s r := mem_filter.mpr ⟨mem_Ioo.mpr h.1, h.2⟩
      exact ⟨h.1.1, Finset.le_sup (f := id) hk⟩
    · rintro ⟨hk, hle⟩
      obtain ⟨j, hj, hkj⟩ := (Finset.le_sup_iff (s := s r) (f := id)
        (show (⊥ : ℕ) < k from hk)).mp hle
      change k ≤ j at hkj
      obtain ⟨hj', hs⟩ := mem_filter.mp hj
      refine ⟨⟨hk, hkj.trans_lt (mem_Ioo.mp hj').2⟩, ?_⟩
      have hmul : b * (j : ℝ) ≤ b * k :=
        mul_le_mul_of_nonpos_left (by exact_mod_cast hkj) hb.le
      simp only [side] at hs ⊢
      linarith only [hmul, hs]
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    exact (not_lt.mpr hn.le) ((rowCut N (N-1)).mpr ⟨by omega, h⟩).2
  · intro r
    exact Finset.sup_le_iff.mpr fun k hk => (mem_Ioo.mp (mem_filter.mp hk).1).2.le
  · intro r hrN
    have hforward : f r ≤ f (r+1)-d := by
      by_cases hr : 0 < f r
      · have hs := ((rowCut r (f r)).mpr ⟨hr, le_rfl⟩).2
        have hnext : 0 < side a b c (r+1, f r+d) := by
          simp only [side, Nat.cast_add, Nat.cast_one] at hs ⊢
          linarith only [hs, h1]
        have hslope : 0 ≤ a+b := by
          have hdb : (d : ℝ) ≥ 1 := by exact_mod_cast hd
          nlinarith only [h1,hdb,hb]
        have hcol : f r + d < r + 1 := by
          by_contra! bad
          have hh : ((r : ℝ)+1) ≤ (f r : ℝ)+d := by exact_mod_cast bad
          have hN' : (r : ℝ)+1 ≤ N := by exact_mod_cast (show r+1 ≤ N by omega)
          have hb' := mul_le_mul_of_nonpos_left hh hb.le
          have ha' := mul_le_mul_of_nonneg_left hN' hslope
          simp only [side, Nat.cast_add, Nat.cast_one] at hnext hn
          rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at hn
          linarith only [hnext, hn, hb', ha', hb]
        have := ((rowCut (r+1) (f r+d)).mp ⟨by omega, hnext⟩).2
        omega
      · omega
    have hbackward : f (r+1)-(d+1) ≤ f r := by
      by_cases hr : d+1 < f (r+1)
      · let k := f (r+1)-(d+1)
        obtain ⟨⟨_, hlt⟩, hs⟩ := (rowCut (r+1) (k+(d+1))).mpr ⟨by omega, by omega⟩
        have hprev : 0 < side a b c (r,k) := by
          simp only [side, Nat.cast_add, Nat.cast_one] at hs ⊢
          linarith only [hs, h2]
        exact ((rowCut r k).mp ⟨by omega, hprev⟩).2
      · omega
    omega
  · rw [sum_filter, sum_entries_rows]
    refine sum_congr rfl fun r _ => ?_
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [mem_filter, mem_Ioo, mem_Icc]
    exact rowCut r k


private def pref (r m : ℕ) : ℕ := ∑ i ∈ Icc 1 m, r.choose i

private lemma pref_zero (r : ℕ) : pref r 0 = 0 := by simp [pref]

private lemma pref_inc (r k : ℕ) : pref r (k+1) = pref r k + r.choose (k+1) :=
  by unfold pref; rw [Finset.sum_Icc_succ_top (by omega)]

private lemma pref_pascal (r k : ℕ) :
    pref (r+1) (k+1) = pref r k + pref r (k+1) + 1 := by
  induction k with
  | zero =>
    rw [pref_inc, pref_zero, pref_zero, pref_inc, pref_zero, Nat.choose_succ_succ',
      Nat.choose_zero_right]
    omega
  | succ k ih =>
    rw [pref_inc (r+1) (k+1), ih, Nat.choose_succ_succ' r (k+1), pref_inc r (k+1)]
    have := pref_inc r k
    omega

private lemma pref_prev (r m : ℕ) (hm : 0 < m) :
    2 * pref r (m-1) ≤ pref (r+1) m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Nat.succ_sub_one, pref_pascal, pref_inc]
  omega

private def mass (f : ℕ → ℕ) (r : ℕ) := ∑ j ∈ range (r+1), pref j (f j)
private lemma mass_succ (f : ℕ → ℕ) (r : ℕ) :
    mass f (r+1) = mass f r + pref (r+1) (f (r+1)) := sum_range_succ _ _

private lemma mass_le (f : ℕ → ℕ)
    {d N : ℕ} (hd : 1 ≤ d) (hs : Drops f d N) (r : ℕ) (hr : r ≤ N) :
    mass f r ≤ 2 * pref r (f r) := by
  induction r with
  | zero => simp [mass]; omega
  | succ r ih =>
    rw [mass_succ]
    have hm : f r ≤ f (r+1) - 1 := by have := hs r (by omega); omega
    have lower := ih (by omega)
    have h : pref r (f r) ≤ pref r (f (r+1)-1) :=
      sum_le_sum_of_subset (Icc_subset_Icc le_rfl hm)
    by_cases h0 : f (r+1) = 0
    · rw [h0] at h ⊢
      simp only [Nat.zero_sub, pref_zero] at h ⊢
      omega
    · have := pref_prev r (f (r+1)) (by omega)
      omega

-- The two predecessor widths use adjacent entries in the previous row.
private lemma backwards (r k : ℕ) (hk : k+2 ≤ r+1) :
    let c := (r+1).choose (k+2)
    let w := pref (r+1) (k+2)
    let u := c*(k+2)/(r+1)
    let v := (w+u-c-1)/2
    u = r.choose (k+1) ∧ v = pref r (k+1) ∧
    u*(k+1)/(r+2-(k+2)) = r.choose k ∧ v-u = pref r k := by
  dsimp only
  have hu : (r+1).choose (k+2) * (k+2) / (r+1) = r.choose (k+1) := by
    rw [← Nat.add_one_mul_choose_eq, Nat.mul_div_cancel_left _ (by omega)]
  rw [hu]
  have hv : (pref (r+1) (k+2) + r.choose (k+1) - (r+1).choose (k+2) - 1) / 2 =
      pref r (k+1) := by
    rw [pref_pascal r (k+1), Nat.choose_succ_succ' r (k+1), pref_inc r (k+1)]
    omega
  rw [hv]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [Nat.choose_succ_right_eq, show r+2-(k+2) = r-k by omega,
      Nat.mul_div_cancel _ (by omega)]
  · rw [pref_inc, Nat.add_sub_cancel]

private lemma forward (r m : ℕ) :
    r.choose m * (r-m) / (m+1) = r.choose (m+1) := by
  rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega)]

private lemma pred_step {r m : ℕ} (h : m+1 ≤ r) :
    r.choose (m+1)*(m+1)/(r-m) = r.choose m ∧ pref r (m+1) - r.choose (m+1) = pref r m := by
  constructor
  · rw [Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega)]
  · rw [pref_inc, Nat.add_sub_cancel]

private lemma pref_mono {r i j : ℕ} (h : i ≤ j) : pref r i ≤ pref r j :=
  sum_le_sum_of_subset (Icc_subset_Icc le_rfl h)

private lemma pref_end (r : ℕ) : pref r r = 2^r-1 := by
  have hset : range (r+1) = insert 0 (Icc 1 r) := by
    ext k
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  have h := Nat.sum_range_choose r
  rw [hset, sum_insert (by simp), Nat.choose_zero_right] at h
  unfold pref
  omega

/-- The cursor may be above the actual prefix. After skipping the specified columns,
an optional last decrement accounts for the fractional part of the slope. -/
private theorem survives {f : ℕ → ℕ} {N d : ℕ} (hd : 1 ≤ d) (hs : Drops f d N)
    (m r skip : ℕ) (pair : Bool) (hr : r ≤ N) (hm : m ≤ r)
    (hw : f r = m-skip ∨ pair = true ∧ f r = m-skip-1) :
    reject d m r skip pair (r.choose m) (pref r m) (mass f r) = true → False := by
  induction m generalizing r skip pair with
  | zero =>
    have hf : f r = 0 := by omega
    have h := mass_le f hd hs r hr
    rw [hf, pref_zero] at h
    rw [reject, bne_iff_ne]
    omega
  | succ m ih =>
    intro ht
    have h0 := mass_le f hd hs r hr
    have hm' : f r ≤ m+1 := by omega
    have b := pref_mono (r := r) hm'
    have hfar : ¬ 2*pref r (m+1) < mass f r := by omega
    obtain ⟨hc,hp⟩ := pred_step hm
    rw [reject, if_neg hfar] at ht
    dsimp only at ht
    by_cases sk : 0 < skip
    · rw [if_pos sk, hc, hp] at ht
      exact ih r (skip-1) pair hr (by omega)
        (hw.imp (fun h => by omega) (fun h => ⟨h.1,by omega⟩)) ht
    have ez : skip = 0 := by omega
    rw [if_neg sk, Bool.and_eq_true] at ht
    rcases hw with hm1 | ⟨hpair,hm0⟩
    · have he : f r = m+1 := by omega
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      have step := hs j hr
      have hj := mass_le f hd hs j (by omega)
      have total := mass_succ f j
      rw [he] at step total
      have a := ht.2
      rw [if_neg (by omega : ¬ mass f (j+1) < pref (j+1) (m+1))] at a
      by_cases small : m+1 ≤ d
      · have emp : f j = 0 := by omega
        rw [emp, pref_zero] at hj
        rw [if_pos small, bne_iff_ne] at a
        apply a
        exact total.trans (by rw [show mass f j = 0 by omega, Nat.zero_add])
      rw [if_neg small] at a
      have low : mass f (j+1) - pref (j+1) (m+1) = mass f j := by omega
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      obtain ⟨hu,hv,_⟩ := backwards j k hm
      simp only [Nat.succ_eq_add_one] at a
      simp only [Nat.succ_eq_add_one] at low
      rw [low, Nat.add_sub_cancel, hv, hu] at a
      refine ih j (d-1) true (by omega) (by omega) ?_ a
      rcases step with h|h
      · exact Or.inl (by omega)
      · exact Or.inr ⟨rfl, by omega⟩
    · have a := ht.1
      rw [hpair, Bool.not_true, Bool.false_or, hc, hp] at a
      exact ih r 0 false hr (by omega) (Or.inl (by omega)) a

/-- When the penultimate prefix is positive its difference with the
last prefix determines the only two possible integral slope bands. -/
private theorem branches_sound {f : ℕ → ℕ} {N d r m : ℕ}
    (hd : 1 ≤ d) (hs : Drops f d N) (hr : r+1 ≤ N) (hm : f (r+1) = m)
    (p : ℕ) (hle : f r ≤ p) (hp : p ≤ r) :
    branches r m (mass f r) p (r.choose p) (pref r p) = true → False := by
  have h0 := mass_le f hd hs r (by omega)
  induction p with
  | zero =>
    rw [show f r = 0 by omega, pref_zero] at h0
    rw [branches, bne_iff_ne]
    omega
  | succ p ih =>
    intro h
    have lt0 : ¬ 2 * pref r (p+1) < mass f r :=
      not_lt.mpr (h0.trans (Nat.mul_le_mul_left _ (pref_mono hle)))
    rw [branches, if_neg lt0] at h
    simp only [Bool.and_eq_true] at h
    by_cases hq : f r = p+1
    · have inv := survives hd hs (p+1) r 0 false (by omega) hp (Or.inl (by omega))
      have step := hs r hr
      rw [hm,hq] at step
      rcases step with heq|heq
      · have eq : m-(p+1) = d := by omega
        have ht := h.1.1
        rw [eq, decide_eq_false (by omega : ¬ d < 1), Bool.false_or] at ht
        exact inv ht
      · have eq : m-(p+1) = d+1 := by omega
        have ht := h.1.2
        rw [eq, decide_eq_false (by omega : ¬ d+1 < 2), Bool.false_or, Nat.add_sub_cancel] at ht
        exact inv ht
    · have ht := h.2
      obtain ⟨hc,hw⟩ := pred_step hp
      rw [hc,hw] at ht
      exact ih (by omega) (by omega) ht

private theorem frontier_sound {f : ℕ → ℕ} {N d : ℕ} (hN : 5 ≤ N)
    (hd : 1 ≤ d) (hs : Drops f d N) (hcut : f N < N-1)
    (fuel m p : ℕ) (hm : m ≤ f N) (hle : f (N-1) ≤ p) (hp : p ≤ N-1) :
    frontier N (mass f N) fuel m p (N.choose m) (pref N m)
      ((N-1).choose p) (pref (N-1) p) = true → False := by
  have prev : N-1+1 = N := by omega
  have mass_eq : mass f N = mass f (N-1) + pref N (f N) := by
    have h := mass_succ f (N-1)
    rw [prev] at h
    exact h
  have pos : pref (N-1) (f (N-1)) ≤ mass f (N-1) := by
    have h := mass_succ f (N-2)
    rw [show N-2+1 = N-1 by omega] at h
    omega
  induction fuel generalizing m p with
  | zero => simp [frontier]
  | succ fuel ih =>
    intro h
    rw [frontier, if_neg (by omega : ¬ N-1 ≤ m)] at h
    by_cases gt : mass f N < pref N m + pref (N-1) p
    · have lower : f (N-1) < p := by
        by_contra! le
        have h₁ := pref_mono (r := N) hm
        have h₂ := pref_mono (r := N-1) le
        omega
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
      obtain ⟨hc,hw⟩ := pred_step hp
      rw [if_pos gt, if_neg (by omega : ¬ k+1 = 0), Nat.succ_eq_add_one, Nat.add_sub_cancel,
        show N-(k+1) = N-1-k by omega, hc, hw] at h
      exact ih _ k hm (by omega) (by omega) h
    · rw [if_neg gt, Bool.and_eq_true] at h
      by_cases eq : m = f N
      · subst m
        have h' := h.1
        have sub : mass f N - pref N (f N) = mass f (N-1) := by omega
        rw [decide_eq_false (not_lt.mpr (mass_le f hd hs N le_rfl)), Bool.false_or, sub] at h'
        exact branches_sound hd hs (le_of_eq prev) (congrArg f prev) p hle hp h'
      · have h' := h.2
        dsimp only at h'
        rw [forward, ← pref_inc] at h'
        exact ih (m+1) p (by omega) hle hp h'

private lemma reflected (N : ℕ) (hN : 5 ≤ N) (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hv : ∀ p ∈ entries N, side a b c p ≠ 0)
    (heq : ∑ p ∈ (entries N).filter (fun p => 0 < side a b c p), p.1.choose p.2 =
      ∑ p ∈ (entries N).filter (fun p => side a b c p < 0), p.1.choose p.2)
    (check : test N = true) : False := by
  let W (p : ℕ × ℕ) := p.1.choose p.2
  have H := sum_filter_add_sum_filter_not (entries N) (fun p => 0 < side a b c p) W
  have neg : (entries N).filter (fun p => ¬ 0 < side a b c p) =
      (entries N).filter (fun p => side a b c p < 0) := by
    refine filter_congr fun p hp => ?_
    exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) (hv p hp), fun h => not_lt_of_ge h.le⟩
  unfold W at H
  rw [neg,← heq] at H
  have total := total_add N
  rw [pow_succ] at total
  let S := (entries N).filter (fun p => 0 < side a b c p)
  have half : (∑ p ∈ S, W p) + N + 1 = 2^N := by unfold S W; omega
  have last : side a b c (N,1) < 0 := by
    by_contra! h
    have pos := lt_of_le_of_ne h (Ne.symm (hv (N,1) (mem_entries.mpr (by simp; omega))))
    have he : (∑ k ∈ Ioo 0 N, N.choose k) ≤ ∑ p ∈ S, W p := by
      let row := (Ioo 0 N).image (Prod.mk N)
      have sub : row ⊆ S := by
        intro p hp
        obtain ⟨k,hk,rfl⟩ := mem_image.mp hp
        obtain ⟨hl,hu⟩ := mem_Ioo.mp hk
        refine mem_filter.mpr ⟨mem_entries.mpr ⟨le_rfl,hl,hu⟩,?_⟩
        have h1 : (1:ℝ) ≤ k := by exact_mod_cast hl
        simp only [side,Nat.cast_one] at pos ⊢
        linarith [mul_le_mul_of_nonneg_left h1 hb.le]
      refine le_trans ?_ (sum_le_sum_of_subset sub (f := W))
      unfold row
      rw [sum_image (by intro i _ j _ e; exact (Prod.mk.inj e).2)]
    rw [row_sum] at he
    omega
  have hn : side (a+b) (-b) c (N,N-1) < 0 := by
    simp only [side,Nat.cast_one] at last ⊢
    rw [Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one]
    linarith
  have reflect : (∑ p ∈ (entries N).filter (fun p => 0 < side (a+b) (-b) c p), W p) =
      ∑ p ∈ S, W p := by
    unfold S
    rw [sum_filter,sum_filter,sum_entries_rows,sum_entries_rows]
    refine sum_congr rfl fun r _ => ?_
    refine sum_bij' (fun k _ => r-k) (fun k _ => r-k) ?_ ?_ ?_ ?_ ?_
    · simp only [mem_Ioo]; intros; omega
    · simp only [mem_Ioo]; intros; omega
    · simp only [mem_Ioo]; intros; omega
    · simp only [mem_Ioo]; intros; omega
    intro k hk
    have hr := (mem_Ioo.mp hk).2.le
    have e : side (a+b) (-b) c (r,k) = side a b c (r,r-k) := by
      simp only [side,Nat.cast_sub hr]; ring
    simp only [e,W,Nat.choose_symm hr]
  rw [← reflect] at half
  let d := ⌊(a+b)/b⌋₊
  have hd : 1 ≤ d := Nat.le_floor (by push_cast; rw [le_div_iff₀ hb]; linarith)
  have hl : 0 ≤ a+b + d*(-b) := by
    have h : (d:ℝ) ≤ (a+b)/b := Nat.floor_le (by positivity)
    linarith [(le_div_iff₀ hb).mp h]
  have hu : a+b + (d+1:ℝ)*(-b) ≤ 0 := by
    have h : (a+b)/b < (d:ℝ)+1 := Nat.lt_floor_add_one _
    linarith [(div_lt_iff₀ hb).mp h]
  obtain ⟨f,cut,hf,hs,hw⟩ := geometry N d hN hd (a+b) (-b) c (by linarith) hl hu hn
  unfold W at half
  rw [hw] at half
  change mass f N + N + 1 = 2^N at half
  apply frontier_sound hN hd hs cut (N+N) 0 (N-1) (Nat.zero_le _) (hf _) le_rfl
  rw [pref_zero, Nat.choose_zero_right, Nat.choose_self, pref_end,
    show mass f N = 2^N-N-1 by omega]
  exact check

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/249422 (via LTS Wiki)
-- Credit: @NickPlaysCrypto for checkTree and its soundness proof.
private def checkTree (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, i => f i
  | d + 1, i => checkTree f d i && checkTree f d (i + 2 ^ d)

private theorem checkTree_sound (f : ℕ → Bool) (d i : ℕ) (h : checkTree f d i = true) :
    ∀ t, i ≤ t → t < i + 2 ^ d → f t = true := by
  induction d generalizing i with
  | zero =>
    intro t h1 h2
    have : t = i := by omega
    subst this; exact h
  | succ d ih =>
    intro t h1 h2
    unfold checkTree at h
    rw [Bool.and_eq_true] at h
    by_cases hmid : t < i + 2 ^ d
    · exact ih i h.1 t h1 hmid
    · exact ih (i + 2 ^ d) h.2 t (by omega) (by rw [Nat.pow_succ] at h2; omega)

private def evenTest (m : ℕ) := test (2*m)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 48000000 in
private theorem block152 : checkTree evenTest 3 152 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 48000000 in
private theorem block160 : checkTree evenTest 3 160 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 48000000 in
private theorem block168 : checkTree evenTest 3 168 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 48000000 in
private theorem block176 : checkTree evenTest 3 176 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 48000000 in
private theorem block184 : checkTree evenTest 3 184 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 48000000 in
private theorem block192 : checkTree evenTest 3 192 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 48000000 in
private theorem block200 : checkTree evenTest 3 200 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 48000000 in
private theorem block208 : checkTree evenTest 3 208 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 48000000 in
private theorem block216 : checkTree evenTest 3 216 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 48000000 in
private theorem block224 : checkTree evenTest 3 224 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 48000000 in
private theorem block232 : checkTree evenTest 3 232 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 48000000 in
private theorem block240 : checkTree evenTest 3 240 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 48000000 in
private theorem block248 : checkTree evenTest 3 248 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 48000000 in
private theorem block256 : checkTree evenTest 3 256 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 48000000 in
private theorem block264 : checkTree evenTest 3 264 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 48000000 in
private theorem block272 : checkTree evenTest 3 272 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 48000000 in
private theorem block280 : checkTree evenTest 3 280 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 48000000 in
private theorem block288 : checkTree evenTest 3 288 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 48000000 in
private theorem block296 : checkTree evenTest 2 296 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 48000000 in
private theorem block300 : checkTree evenTest 1 300 = true := by decide +kernel

private theorem complete (m : ℕ) (hl : 152 ≤ m) (hu : m ≤ 301) : test (2*m) = true := by
  by_cases h152 : m < 160
  · exact checkTree_sound evenTest 3 152 block152 m (by omega) h152
  by_cases h160 : m < 168
  · exact checkTree_sound evenTest 3 160 block160 m (by omega) h160
  by_cases h168 : m < 176
  · exact checkTree_sound evenTest 3 168 block168 m (by omega) h168
  by_cases h176 : m < 184
  · exact checkTree_sound evenTest 3 176 block176 m (by omega) h176
  by_cases h184 : m < 192
  · exact checkTree_sound evenTest 3 184 block184 m (by omega) h184
  by_cases h192 : m < 200
  · exact checkTree_sound evenTest 3 192 block192 m (by omega) h192
  by_cases h200 : m < 208
  · exact checkTree_sound evenTest 3 200 block200 m (by omega) h200
  by_cases h208 : m < 216
  · exact checkTree_sound evenTest 3 208 block208 m (by omega) h208
  by_cases h216 : m < 224
  · exact checkTree_sound evenTest 3 216 block216 m (by omega) h216
  by_cases h224 : m < 232
  · exact checkTree_sound evenTest 3 224 block224 m (by omega) h224
  by_cases h232 : m < 240
  · exact checkTree_sound evenTest 3 232 block232 m (by omega) h232
  by_cases h240 : m < 248
  · exact checkTree_sound evenTest 3 240 block240 m (by omega) h240
  by_cases h248 : m < 256
  · exact checkTree_sound evenTest 3 248 block248 m (by omega) h248
  by_cases h256 : m < 264
  · exact checkTree_sound evenTest 3 256 block256 m (by omega) h256
  by_cases h264 : m < 272
  · exact checkTree_sound evenTest 3 264 block264 m (by omega) h264
  by_cases h272 : m < 280
  · exact checkTree_sound evenTest 3 272 block272 m (by omega) h272
  by_cases h280 : m < 288
  · exact checkTree_sound evenTest 3 280 block280 m (by omega) h280
  by_cases h288 : m < 296
  · exact checkTree_sound evenTest 3 288 block288 m (by omega) h288
  by_cases h296 : m < 300
  · exact checkTree_sound evenTest 2 296 block296 m (by omega) h296
  by_cases h300 : m < 302
  · exact checkTree_sound evenTest 1 300 block300 m (by omega) h300
  omega

end SteepPascal

theorem OMA.solution : OMA.R_mse_4815847_R2_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro m lo hi a b c ha hb _ _ hv eq
  exact SteepPascal.reflected _ (by omega) a b c ha hb hv eq (SteepPascal.complete m lo hi)

