import OMAReductions.R_mse_4815847_R2_H1_R1_H2_R1_H2_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d347b22b76f7dd3421da2761e979d8fea92dc2bf/proofs/mse-4815847.R2.H2.R1.H2.R1.H2.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/989ec9ae33ed7b8400ba458e1b2e5130619beb13/proofs/mse-4815847.R2.H2.R1.H2.R1.H1.R1.H2.lean
-- Credit: @sashaMSU for the reflected cut, slope-one case and odd-size certificate.

-- Credit: @yi908478-oss
-- Adapted from @mattdax's proof for slopes in (1,2] (PR 373009).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/373009
-- See also the reduction in PR 315009 and the checkTree lemma from PR 249422.
-- Source: https://math.stackexchange.com/questions/4815847

/-!
# Excluding equal cuts with positive coefficients for odd rows 605 through 1205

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
For at least three remaining steps on the left half, we can also use
a geometric upper bound on the prefix after the mandatory decrements.
All transitions and cutoffs are justified before using the finite table.
-/

namespace SteepPascal

open Finset OMA.S_mse_4815847 OMA.R_mse_4815847_R2

private def reject (d : ℕ) : ℕ → ℕ → ℕ → Bool → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, t => t != 0
  | m+1, r, skip, pair, c, w, t =>
    if 2*w < t then true else
    if 3 ≤ skip ∧ 2*(m+1) ≤ r ∧ 2*w*(m+1)^skip < t*(r-m)^skip then true else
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

/-- Each column removed on the left half shrinks the prefix at least geometrically. -/
private lemma step_bound (r j : ℕ) :
    pref r j * (r-j) ≤ pref r (j+1) * (j+1) := by
  induction j with
  | zero => simp [pref_zero]
  | succ j ih =>
    have h := (Nat.mul_le_mul_left (pref r j) (show r-(j+1) ≤ r-j by omega)).trans
      (ih.trans (Nat.mul_le_mul_left (pref r (j+1)) (show j+1 ≤ j+1+1 by omega)))
    calc
      _ = pref r j * (r-(j+1)) + r.choose (j+1)*(r-(j+1)) := by rw [pref_inc,add_mul]
      _ ≤ pref r (j+1) * (j+1+1) + r.choose (j+1+1)*(j+1+1) :=
        Nat.add_le_add h (by rw [Nat.choose_succ_right_eq])
      _ = _ := by rw [← add_mul, ← pref_inc]

private lemma decay (r M s : ℕ) : pref r (M-s)*(r+1-M)^s ≤ pref r M * M^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    by_cases h : s < M
    · let j := M-(s+1)
      have e : j+1=M-s := by unfold j; omega
      have u : pref r j * (r+1-M) ≤ pref r (M-s)*M := by
        have h1 := step_bound r j
        rw [e] at h1
        exact (Nat.mul_le_mul_left _ (by omega : r+1-M ≤ r-j)).trans
          (h1.trans (Nat.mul_le_mul_left _ (by omega)))
      calc
        _ = pref r j * (r+1-M) * (r+1-M)^s := by unfold j; ring
        _ ≤ pref r (M-s)*M * (r+1-M)^s := Nat.mul_le_mul_right _ u
        _ = pref r (M-s)*(r+1-M)^s*M := by ring
        _ ≤ _ := (Nat.mul_le_mul_right M ih).trans_eq (by ring)
    · rw [show M-(s+1)=0 by omega,pref_zero,zero_mul]
      exact Nat.zero_le _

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
    have hsk : f r ≤ m+1-skip := by omega
    have low := h0.trans (Nat.mul_le_mul_left 2 (pref_mono (r:=r) hsk))
    have dc := decay r (m+1) skip
    rw [show r+1-(m+1)=r-m by omega] at dc
    have cut : mass f r*(r-m)^skip ≤ 2*pref r (m+1)*(m+1)^skip :=
      (Nat.mul_le_mul_right _ low).trans (by rw [mul_assoc,mul_assoc]; exact Nat.mul_le_mul_left 2 dc)
    have hn : ¬ (3 ≤ skip ∧ 2*(m+1) ≤ r ∧
        2*pref r (m+1)*(m+1)^skip < mass f r*(r-m)^skip) :=
      fun h => (not_lt_of_ge cut) h.2.2
    rw [if_neg hn] at ht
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

private def oddTest (m : ℕ) := test (2*m+1)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 96000000 in
private theorem block302 (m : ℕ) (hl : 302 ≤ m) (hu : m ≤ 333) : oddTest m = true := by
  by_cases h318 : m < 318
  · by_cases h310 : m < 310
    · by_cases h306 : m < 306
      · by_cases h304 : m < 304
        · exact checkTree_sound oddTest 1 302 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 304 (by decide +kernel) m (by omega) (by omega)
      · by_cases h308 : m < 308
        · exact checkTree_sound oddTest 1 306 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 308 (by decide +kernel) m (by omega) (by omega)
    · by_cases h314 : m < 314
      · by_cases h312 : m < 312
        · exact checkTree_sound oddTest 1 310 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 312 (by decide +kernel) m (by omega) (by omega)
      · by_cases h316 : m < 316
        · exact checkTree_sound oddTest 1 314 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 316 (by decide +kernel) m (by omega) (by omega)
  · by_cases h326 : m < 326
    · by_cases h322 : m < 322
      · by_cases h320 : m < 320
        · exact checkTree_sound oddTest 1 318 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 320 (by decide +kernel) m (by omega) (by omega)
      · by_cases h324 : m < 324
        · exact checkTree_sound oddTest 1 322 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 324 (by decide +kernel) m (by omega) (by omega)
    · by_cases h330 : m < 330
      · by_cases h328 : m < 328
        · exact checkTree_sound oddTest 1 326 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 328 (by decide +kernel) m (by omega) (by omega)
      · by_cases h332 : m < 332
        · exact checkTree_sound oddTest 1 330 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 332 (by decide +kernel) m (by omega) (by omega)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 96000000 in
private theorem block334 (m : ℕ) (hl : 334 ≤ m) (hu : m ≤ 365) : oddTest m = true := by
  by_cases h350 : m < 350
  · by_cases h342 : m < 342
    · by_cases h338 : m < 338
      · by_cases h336 : m < 336
        · exact checkTree_sound oddTest 1 334 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 336 (by decide +kernel) m (by omega) (by omega)
      · by_cases h340 : m < 340
        · exact checkTree_sound oddTest 1 338 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 340 (by decide +kernel) m (by omega) (by omega)
    · by_cases h346 : m < 346
      · by_cases h344 : m < 344
        · exact checkTree_sound oddTest 1 342 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 344 (by decide +kernel) m (by omega) (by omega)
      · by_cases h348 : m < 348
        · exact checkTree_sound oddTest 1 346 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 348 (by decide +kernel) m (by omega) (by omega)
  · by_cases h358 : m < 358
    · by_cases h354 : m < 354
      · by_cases h352 : m < 352
        · exact checkTree_sound oddTest 1 350 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 352 (by decide +kernel) m (by omega) (by omega)
      · by_cases h356 : m < 356
        · exact checkTree_sound oddTest 1 354 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 356 (by decide +kernel) m (by omega) (by omega)
    · by_cases h362 : m < 362
      · by_cases h360 : m < 360
        · exact checkTree_sound oddTest 1 358 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 360 (by decide +kernel) m (by omega) (by omega)
      · by_cases h364 : m < 364
        · exact checkTree_sound oddTest 1 362 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 364 (by decide +kernel) m (by omega) (by omega)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 96000000 in
private theorem block366 (m : ℕ) (hl : 366 ≤ m) (hu : m ≤ 397) : oddTest m = true := by
  by_cases h382 : m < 382
  · by_cases h374 : m < 374
    · by_cases h370 : m < 370
      · by_cases h368 : m < 368
        · exact checkTree_sound oddTest 1 366 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 368 (by decide +kernel) m (by omega) (by omega)
      · by_cases h372 : m < 372
        · exact checkTree_sound oddTest 1 370 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 372 (by decide +kernel) m (by omega) (by omega)
    · by_cases h378 : m < 378
      · by_cases h376 : m < 376
        · exact checkTree_sound oddTest 1 374 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 376 (by decide +kernel) m (by omega) (by omega)
      · by_cases h380 : m < 380
        · exact checkTree_sound oddTest 1 378 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 380 (by decide +kernel) m (by omega) (by omega)
  · by_cases h390 : m < 390
    · by_cases h386 : m < 386
      · by_cases h384 : m < 384
        · exact checkTree_sound oddTest 1 382 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 384 (by decide +kernel) m (by omega) (by omega)
      · by_cases h388 : m < 388
        · exact checkTree_sound oddTest 1 386 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 388 (by decide +kernel) m (by omega) (by omega)
    · by_cases h394 : m < 394
      · by_cases h392 : m < 392
        · exact checkTree_sound oddTest 1 390 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 392 (by decide +kernel) m (by omega) (by omega)
      · by_cases h396 : m < 396
        · exact checkTree_sound oddTest 1 394 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 396 (by decide +kernel) m (by omega) (by omega)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 96000000 in
private theorem block398 (m : ℕ) (hl : 398 ≤ m) (hu : m ≤ 429) : oddTest m = true := by
  by_cases h414 : m < 414
  · by_cases h406 : m < 406
    · by_cases h402 : m < 402
      · by_cases h400 : m < 400
        · exact checkTree_sound oddTest 1 398 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 400 (by decide +kernel) m (by omega) (by omega)
      · by_cases h404 : m < 404
        · exact checkTree_sound oddTest 1 402 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 404 (by decide +kernel) m (by omega) (by omega)
    · by_cases h410 : m < 410
      · by_cases h408 : m < 408
        · exact checkTree_sound oddTest 1 406 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 408 (by decide +kernel) m (by omega) (by omega)
      · by_cases h412 : m < 412
        · exact checkTree_sound oddTest 1 410 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 412 (by decide +kernel) m (by omega) (by omega)
  · by_cases h422 : m < 422
    · by_cases h418 : m < 418
      · by_cases h416 : m < 416
        · exact checkTree_sound oddTest 1 414 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 416 (by decide +kernel) m (by omega) (by omega)
      · by_cases h420 : m < 420
        · exact checkTree_sound oddTest 1 418 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 420 (by decide +kernel) m (by omega) (by omega)
    · by_cases h426 : m < 426
      · by_cases h424 : m < 424
        · exact checkTree_sound oddTest 1 422 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 424 (by decide +kernel) m (by omega) (by omega)
      · by_cases h428 : m < 428
        · exact checkTree_sound oddTest 1 426 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 428 (by decide +kernel) m (by omega) (by omega)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 96000000 in
private theorem block430 (m : ℕ) (hl : 430 ≤ m) (hu : m ≤ 461) : oddTest m = true := by
  by_cases h446 : m < 446
  · by_cases h438 : m < 438
    · by_cases h434 : m < 434
      · by_cases h432 : m < 432
        · exact checkTree_sound oddTest 1 430 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 432 (by decide +kernel) m (by omega) (by omega)
      · by_cases h436 : m < 436
        · exact checkTree_sound oddTest 1 434 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 436 (by decide +kernel) m (by omega) (by omega)
    · by_cases h442 : m < 442
      · by_cases h440 : m < 440
        · exact checkTree_sound oddTest 1 438 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 440 (by decide +kernel) m (by omega) (by omega)
      · by_cases h444 : m < 444
        · exact checkTree_sound oddTest 1 442 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 444 (by decide +kernel) m (by omega) (by omega)
  · by_cases h454 : m < 454
    · by_cases h450 : m < 450
      · by_cases h448 : m < 448
        · exact checkTree_sound oddTest 1 446 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 448 (by decide +kernel) m (by omega) (by omega)
      · by_cases h452 : m < 452
        · exact checkTree_sound oddTest 1 450 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 452 (by decide +kernel) m (by omega) (by omega)
    · by_cases h458 : m < 458
      · by_cases h456 : m < 456
        · exact checkTree_sound oddTest 1 454 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 456 (by decide +kernel) m (by omega) (by omega)
      · by_cases h460 : m < 460
        · exact checkTree_sound oddTest 1 458 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 460 (by decide +kernel) m (by omega) (by omega)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 96000000 in
private theorem block462 (m : ℕ) (hl : 462 ≤ m) (hu : m ≤ 493) : oddTest m = true := by
  by_cases h478 : m < 478
  · by_cases h470 : m < 470
    · by_cases h466 : m < 466
      · by_cases h464 : m < 464
        · exact checkTree_sound oddTest 1 462 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 464 (by decide +kernel) m (by omega) (by omega)
      · by_cases h468 : m < 468
        · exact checkTree_sound oddTest 1 466 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 468 (by decide +kernel) m (by omega) (by omega)
    · by_cases h474 : m < 474
      · by_cases h472 : m < 472
        · exact checkTree_sound oddTest 1 470 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 472 (by decide +kernel) m (by omega) (by omega)
      · by_cases h476 : m < 476
        · exact checkTree_sound oddTest 1 474 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 476 (by decide +kernel) m (by omega) (by omega)
  · by_cases h486 : m < 486
    · by_cases h482 : m < 482
      · by_cases h480 : m < 480
        · exact checkTree_sound oddTest 1 478 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 480 (by decide +kernel) m (by omega) (by omega)
      · by_cases h484 : m < 484
        · exact checkTree_sound oddTest 1 482 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 484 (by decide +kernel) m (by omega) (by omega)
    · by_cases h490 : m < 490
      · by_cases h488 : m < 488
        · exact checkTree_sound oddTest 1 486 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 488 (by decide +kernel) m (by omega) (by omega)
      · by_cases h492 : m < 492
        · exact checkTree_sound oddTest 1 490 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 492 (by decide +kernel) m (by omega) (by omega)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 96000000 in
private theorem block494 (m : ℕ) (hl : 494 ≤ m) (hu : m ≤ 525) : oddTest m = true := by
  by_cases h510 : m < 510
  · by_cases h502 : m < 502
    · by_cases h498 : m < 498
      · by_cases h496 : m < 496
        · exact checkTree_sound oddTest 1 494 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 496 (by decide +kernel) m (by omega) (by omega)
      · by_cases h500 : m < 500
        · exact checkTree_sound oddTest 1 498 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 500 (by decide +kernel) m (by omega) (by omega)
    · by_cases h506 : m < 506
      · by_cases h504 : m < 504
        · exact checkTree_sound oddTest 1 502 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 504 (by decide +kernel) m (by omega) (by omega)
      · by_cases h508 : m < 508
        · exact checkTree_sound oddTest 1 506 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 508 (by decide +kernel) m (by omega) (by omega)
  · by_cases h518 : m < 518
    · by_cases h514 : m < 514
      · by_cases h512 : m < 512
        · exact checkTree_sound oddTest 1 510 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 512 (by decide +kernel) m (by omega) (by omega)
      · by_cases h516 : m < 516
        · exact checkTree_sound oddTest 1 514 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 516 (by decide +kernel) m (by omega) (by omega)
    · by_cases h522 : m < 522
      · by_cases h520 : m < 520
        · exact checkTree_sound oddTest 1 518 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 520 (by decide +kernel) m (by omega) (by omega)
      · by_cases h524 : m < 524
        · exact checkTree_sound oddTest 1 522 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 524 (by decide +kernel) m (by omega) (by omega)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 96000000 in
private theorem block526 (m : ℕ) (hl : 526 ≤ m) (hu : m ≤ 557) : oddTest m = true := by
  by_cases h542 : m < 542
  · by_cases h534 : m < 534
    · by_cases h530 : m < 530
      · by_cases h528 : m < 528
        · exact checkTree_sound oddTest 1 526 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 528 (by decide +kernel) m (by omega) (by omega)
      · by_cases h532 : m < 532
        · exact checkTree_sound oddTest 1 530 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 532 (by decide +kernel) m (by omega) (by omega)
    · by_cases h538 : m < 538
      · by_cases h536 : m < 536
        · exact checkTree_sound oddTest 1 534 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 536 (by decide +kernel) m (by omega) (by omega)
      · by_cases h540 : m < 540
        · exact checkTree_sound oddTest 1 538 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 540 (by decide +kernel) m (by omega) (by omega)
  · by_cases h550 : m < 550
    · by_cases h546 : m < 546
      · by_cases h544 : m < 544
        · exact checkTree_sound oddTest 1 542 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 544 (by decide +kernel) m (by omega) (by omega)
      · by_cases h548 : m < 548
        · exact checkTree_sound oddTest 1 546 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 548 (by decide +kernel) m (by omega) (by omega)
    · by_cases h554 : m < 554
      · by_cases h552 : m < 552
        · exact checkTree_sound oddTest 1 550 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 552 (by decide +kernel) m (by omega) (by omega)
      · by_cases h556 : m < 556
        · exact checkTree_sound oddTest 1 554 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 556 (by decide +kernel) m (by omega) (by omega)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 96000000 in
private theorem block558 (m : ℕ) (hl : 558 ≤ m) (hu : m ≤ 589) : oddTest m = true := by
  by_cases h574 : m < 574
  · by_cases h566 : m < 566
    · by_cases h562 : m < 562
      · by_cases h560 : m < 560
        · exact checkTree_sound oddTest 1 558 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 560 (by decide +kernel) m (by omega) (by omega)
      · by_cases h564 : m < 564
        · exact checkTree_sound oddTest 1 562 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 564 (by decide +kernel) m (by omega) (by omega)
    · by_cases h570 : m < 570
      · by_cases h568 : m < 568
        · exact checkTree_sound oddTest 1 566 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 568 (by decide +kernel) m (by omega) (by omega)
      · by_cases h572 : m < 572
        · exact checkTree_sound oddTest 1 570 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 572 (by decide +kernel) m (by omega) (by omega)
  · by_cases h582 : m < 582
    · by_cases h578 : m < 578
      · by_cases h576 : m < 576
        · exact checkTree_sound oddTest 1 574 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 576 (by decide +kernel) m (by omega) (by omega)
      · by_cases h580 : m < 580
        · exact checkTree_sound oddTest 1 578 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 580 (by decide +kernel) m (by omega) (by omega)
    · by_cases h586 : m < 586
      · by_cases h584 : m < 584
        · exact checkTree_sound oddTest 1 582 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 584 (by decide +kernel) m (by omega) (by omega)
      · by_cases h588 : m < 588
        · exact checkTree_sound oddTest 1 586 (by decide +kernel) m (by omega) (by omega)
        · exact checkTree_sound oddTest 1 588 (by decide +kernel) m (by omega) (by omega)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 96000000 in
private theorem block590 (m : ℕ) (hl : 590 ≤ m) (hu : m ≤ 602) : oddTest m = true := by
  by_cases h596 : m < 596
  · by_cases h592 : m < 592
    · exact checkTree_sound oddTest 1 590 (by decide +kernel) m (by omega) (by omega)
    · by_cases h594 : m < 594
      · exact checkTree_sound oddTest 1 592 (by decide +kernel) m (by omega) (by omega)
      · exact checkTree_sound oddTest 1 594 (by decide +kernel) m (by omega) (by omega)
  · by_cases h600 : m < 600
    · by_cases h598 : m < 598
      · exact checkTree_sound oddTest 1 596 (by decide +kernel) m (by omega) (by omega)
      · exact checkTree_sound oddTest 1 598 (by decide +kernel) m (by omega) (by omega)
    · by_cases h602 : m < 602
      · exact checkTree_sound oddTest 1 600 (by decide +kernel) m (by omega) (by omega)
      · exact checkTree_sound oddTest 0 602 (by decide +kernel) m (by omega) (by omega)

set_option maxHeartbeats 4000000 in
private theorem complete (m : ℕ) (hl : 302 ≤ m) (hu : m ≤ 602) : test (2*m+1) = true := by
  by_cases h462 : m < 462
  · by_cases h366 : m < 366
    · by_cases h334 : m < 334
      · exact block302 m (by omega) (by omega)
      · exact block334 m (by omega) (by omega)
    · by_cases h398 : m < 398
      · exact block366 m (by omega) (by omega)
      · by_cases h430 : m < 430
        · exact block398 m (by omega) (by omega)
        · exact block430 m (by omega) (by omega)
  · by_cases h526 : m < 526
    · by_cases h494 : m < 494
      · exact block462 m (by omega) (by omega)
      · exact block494 m (by omega) (by omega)
    · by_cases h558 : m < 558
      · exact block526 m (by omega) (by omega)
      · by_cases h590 : m < 590
        · exact block558 m (by omega) (by omega)
        · exact block590 m (by omega) (by omega)

end SteepPascal

theorem OMA.solution : OMA.R_mse_4815847_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m lo hi a b c ha hb _ _ hv eq
  exact SteepPascal.reflected _ (by omega) a b c ha hb hv eq (SteepPascal.complete m lo hi)

