import OMAStatements.S_arxiv_1911_03687_c2
import Mathlib

namespace LyapAux
open OMA.S_arxiv_1911_03687_c2 Filter Topology Set

variable {r : ℕ} (net : Network r) (m : ℕ)

/-- total rate of the reactions producing / consuming the species -/
def up (x : ℝ) : ℝ := ∑ i, if net.output i = net.input i + m then flux net i x else 0
def dn (x : ℝ) : ℝ := ∑ i, if net.output i = net.input i + m then 0 else flux net i x

lemma flux_pos (i : Fin r) {x : ℝ} (hx : 0 < x) : 0 < flux net i x :=
  mul_pos (net.rate_pos i) (pow_pos hx _)

lemma flux_smooth (i : Fin r) : ContDiff ℝ 2 (flux net i) :=
  contDiff_const.mul (contDiff_id.pow _)

lemma up_smooth : ContDiff ℝ 2 (up net m) := by
  refine ContDiff.sum fun i _ => ?_
  by_cases h : net.output i = net.input i + m
  · simpa [h] using flux_smooth net i
  · simpa [h] using contDiff_const

lemma dn_smooth : ContDiff ℝ 2 (dn net m) := by
  refine ContDiff.sum fun i _ => ?_
  by_cases h : net.output i = net.input i + m
  · simpa [h] using contDiff_const
  · simpa [h] using flux_smooth net i

variable (hm : 0 < m) (h : ∀ i, net.output i = net.input i + m ∨ net.input i = net.output i + m)

include h in
lemma field_eq (x : ℝ) : field net x = m * (up net m x - dn net m x) := by
  unfold field up dn
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : net.output i = net.input i + m
  · simp only [hi, if_true, jump]; push_cast; ring
  · have := (h i).resolve_left hi
    simp only [hi, if_false, jump]; rw [this]; push_cast; ring

include h in
lemma sum_eq (g : ℝ) (x : ℝ) : ∑ i, flux net i x * (1 - Real.exp (jump net i * g)) =
    up net m x * (1 - Real.exp (m * g)) + dn net m x * (1 - Real.exp (-(m * g))) := by
  unfold up dn
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : net.output i = net.input i + m
  · simp only [hi, if_true, jump]; push_cast; ring_nf
  · have := (h i).resolve_left hi
    simp only [hi, if_false, jump]; rw [this]; push_cast; ring_nf

/-- In a neighbourhood the field points towards an attracting equilibrium. -/
lemma field_sign {a : ℝ} (ha : 0 < a) (hs : AsympStable net a) :
    ∃ δ > 0, ∀ x > 0, |x - a| < δ → (a < x → field net x < 0) ∧ (x < a → 0 < field net x) := by
  obtain ⟨-, -, δ, hδ, H⟩ := hs
  refine ⟨δ, hδ, fun x hx hxa => ?_⟩
  obtain ⟨⟨u, hu⟩, hall⟩ := H x hx hxa
  have hne : x ≠ a → field net x ≠ 0 := by
    intro hxne h0
    have hc : IsSolution net x (fun _ => x) :=
      ⟨rfl, fun t _ => ⟨hx, by simpa [h0] using hasDerivWithinAt_const t (Ici (0:ℝ)) x⟩⟩
    exact hxne (tendsto_nhds_unique tendsto_const_nhds (hall _ hc))
  have hlim := hall u hu
  have hcont : ContinuousOn u (Ici 0) := fun t ht => (hu.2 t ht).2.continuousWithinAt
  -- last time at which the solution is at `x`
  have last : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → 0 < σ * (x - a) → σ * field net x ≤ 0 := by
    intro σ hσ hpos
    by_contra hcon
    push Not at hcon
    have hev : ∀ᶠ t in atTop, σ * (u t - x) < 0 := by
      have h1 : Tendsto (fun t => σ * (u t - x)) atTop (𝓝 (σ * (a - x))) :=
        (hlim.sub_const x).const_mul σ
      exact h1.eventually (gt_mem_nhds (by linarith))
    obtain ⟨T0, hT0⟩ := eventually_atTop.1 hev
    set T := max T0 0
    have hT : 0 ≤ T := le_max_right _ _
    let S := Icc 0 T ∩ {t | 0 ≤ σ * (u t - x)}
    have hScl : IsClosed S := by
      have : ContinuousOn (fun t => σ * (u t - x)) (Icc 0 T) :=
        continuousOn_const.mul ((hcont.mono Icc_subset_Ici_self).sub continuousOn_const)
      exact this.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hSne : S.Nonempty := ⟨0, ⟨le_refl _, hT⟩, by simp [hu.1]⟩
    have hSb : BddAbove S := ⟨T, fun t ht => ht.1.2⟩
    set s := sSup S
    have hsS : s ∈ S := hScl.csSup_mem hSne hSb
    have hafter : ∀ t, s < t → σ * (u t - x) < 0 := by
      intro t hst
      rcases le_or_gt t T with h1 | h1
      · by_contra h2
        push Not at h2
        exact absurd (le_csSup hSb (show t ∈ S from ⟨⟨hsS.1.1.trans hst.le, h1⟩, h2⟩)) (not_le.2 hst)
      · exact hT0 t ((le_max_left _ _).trans h1.le)
    have hs0 : 0 ≤ s := hsS.1.1
    have hder := (hu.2 s hs0).2.mono (Ioi_subset_Ici hs0)
    have hus : u s = x := by
      have h1 : Tendsto (fun t => σ * (u t - x)) (𝓝[>] s) (𝓝 (σ * (u s - x))) :=
        (hder.continuousWithinAt.tendsto.sub_const x).const_mul σ
      have h2 : σ * (u s - x) ≤ 0 :=
        le_of_tendsto h1 (by filter_upwards [self_mem_nhdsWithin] with t ht using (hafter t ht).le)
      have h3 : σ * (u s - x) = 0 := le_antisymm h2 hsS.2
      have hσ0 : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
      have := (mul_eq_zero.1 h3).resolve_left hσ0
      linarith
    rw [hus] at hder
    have hslope := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 hder
    have h4 : Tendsto (fun t => σ * slope u s t) (𝓝[>] s) (𝓝 (σ * field net x)) := hslope.const_mul σ
    have h5 : σ * field net x ≤ 0 := by
      refine le_of_tendsto h4 ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t - s := sub_pos.2 ht
      rw [slope_def_field, hus, mul_div_assoc', div_le_iff₀ ht', zero_mul]
      exact (hafter t ht).le
    linarith
  constructor
  · intro hax
    have := last 1 (Or.inl rfl) (by linarith)
    exact lt_of_le_of_ne (by linarith) (hne hax.ne')
  · intro hxa'
    have := last (-1) (Or.inr rfl) (by linarith)
    exact lt_of_le_of_ne (by linarith) (Ne.symm (hne hxa'.ne))

end LyapAux

open OMA.S_arxiv_1911_03687_c2 Filter Topology Set LyapAux in
theorem OMA.solution : type_of% @OMA.S_arxiv_1911_03687_c2.main := by
  intro r net m hm h a ha hs
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hbal : up net m a = dn net m a := by
    have := hs.1
    rw [field_eq net m h] at this
    have := (mul_eq_zero.1 this).resolve_left hm'.ne'
    linarith
  -- both kinds of reactions occur
  have hnn : ∀ x > 0, ∀ i, (0 : ℝ) ≤ if net.output i = net.input i + m then flux net i x else 0 := by
    intro x hx i; split_ifs; exacts [(flux_pos net i hx).le, le_rfl]
  have hnn' : ∀ x > 0, ∀ i, (0 : ℝ) ≤ if net.output i = net.input i + m then 0 else flux net i x := by
    intro x hx i; split_ifs; exacts [le_rfl, (flux_pos net i hx).le]
  have hup_of : ∀ i, net.output i = net.input i + m → ∀ x > 0, 0 < up net m x := by
    intro i hi x hx
    refine Finset.sum_pos' (fun j _ => hnn x hx j) ⟨i, Finset.mem_univ i, ?_⟩
    rw [if_pos hi]; exact flux_pos net i hx
  have hdn_of : ∀ i, ¬ net.output i = net.input i + m → ∀ x > 0, 0 < dn net m x := by
    intro i hi x hx
    refine Finset.sum_pos' (fun j _ => hnn' x hx j) ⟨i, Finset.mem_univ i, ?_⟩
    rw [if_neg hi]; exact flux_pos net i hx
  obtain ⟨δ, hδ, hsign⟩ := field_sign net ha hs
  have hr : Nonempty (Fin r) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have := (hsign (a + δ / 2) (by positivity) (by rw [add_sub_cancel_left, abs_of_pos] <;> linarith)).1
      (by linarith)
    simp [field] at this
  have hboth : (∀ x > 0, 0 < up net m x) ∧ (∀ x > 0, 0 < dn net m x) := by
    obtain ⟨i⟩ := hr
    by_cases hi : net.output i = net.input i + m
    · have h1 := hup_of i hi
      refine ⟨h1, ?_⟩
      have h2 := h1 a ha
      rw [hbal] at h2
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2.ne'
      exact hdn_of j (fun hc => hj (if_pos hc))
    · have h1 := hdn_of i hi
      refine ⟨?_, h1⟩
      have h2 := h1 a ha
      rw [← hbal] at h2
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2.ne'
      exact hup_of j (by by_contra hc; exact hj (if_neg hc))
  obtain ⟨hP, hQ⟩ := hboth
  let g : ℝ → ℝ := fun x => (Real.log (dn net m x) - Real.log (up net m x)) / m
  have hg : ContDiffOn ℝ 2 g (Ioi 0) := by
    refine ContDiffOn.div_const (ContDiffOn.sub ?_ ?_) _
    · exact (dn_smooth net m).contDiffOn.log fun x hx => (hQ x hx).ne'
    · exact (up_smooth net m).contDiffOn.log fun x hx => (hP x hx).ne'
  let f : ℝ → ℝ := fun x => ∫ t in a..x, g t
  have hsub : ∀ x > 0, uIcc a x ⊆ Ioi 0 := fun x hx t ht => by
    rcases (mem_uIcc.1 ht) with h | h
    · exact ha.trans_le h.1
    · exact lt_of_lt_of_le hx h.1
  have hint : ∀ x > 0, IntervalIntegrable g MeasureTheory.volume a x := fun x hx =>
    (hg.continuousOn.mono (hsub x hx)).intervalIntegrable
  have hgc : ∀ x > 0, ContinuousAt g x := fun x hx =>
    hg.continuousOn.continuousAt (Ioi_mem_nhds hx)
  have hder : ∀ x > 0, HasDerivAt f (g x) x := fun x hx =>
    intervalIntegral.integral_hasDerivAt_right (hint x hx)
      (hg.continuousOn.stronglyMeasurableAtFilter isOpen_Ioi x hx) (hgc x hx)
  have hmg : ∀ x > 0, Real.exp (m * g x) = dn net m x / up net m x := by
    intro x hx
    have : m * g x = Real.log (dn net m x) - Real.log (up net m x) := by
      simp only [g]; field_simp
    rw [this, Real.exp_sub, Real.exp_log (hQ x hx), Real.exp_log (hP x hx)]
  have hmg' : ∀ x > 0, Real.exp (-(m * g x)) = up net m x / dn net m x := by
    intro x hx; rw [Real.exp_neg, hmg x hx, inv_div]
  refine ⟨f, ?_, ?_, ?_, intervalIntegral.integral_same, ?_⟩
  · have : ContDiffOn ℝ (1 + 1) f (Ioi 0) := by
      rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun x hx => (hder x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact (hg.of_le (by norm_num)).congr fun x hx => (hder x hx).deriv
    simpa [one_add_one_eq_two] using this
  · intro x hx
    unfold pde
    rw [(hder x hx).deriv, sum_eq net m h, hmg x hx, hmg' x hx]
    have h1 := (hP x hx).ne'; have h2 := (hQ x hx).ne'
    field_simp; ring
  · intro hcase
    -- down rate divided by `x ^ m`
    let R : ℝ → ℝ := fun x => ∑ i, if net.output i = net.input i + m then 0 else
      net.rate i * x ^ net.output i
    have hR : ∀ x, dn net m x = x ^ m * R x := by
      intro x
      simp only [dn, R, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : net.output i = net.input i + m
      · simp [hi]
      · rw [if_neg hi, if_neg hi, flux, (h i).resolve_left hi, pow_add]; ring
    let q : ℝ := ∑ i, if net.output i = 0 then net.rate i else 0
    have hup0 : up net m 0 = ∑ i, if net.input i = 0 then net.rate i else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : net.input i = 0
      · have : net.output i = net.input i + m := by
          rcases h i with h1 | h1
          · exact h1
          · omega
        rw [if_pos this, if_pos hi, flux, hi]; simp
      · rw [if_neg hi]; split_ifs
        · simp [flux, hi]
        · rfl
    have hR0 : R 0 = q := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : net.output i = 0
      · have : ¬ net.output i = net.input i + m := by omega
        rw [if_neg this, if_pos hi, hi]; simp
      · rw [if_neg hi]; split_ifs
        · rfl
        · simp [hi]
    have hbd : ∀ x > 0, boundary net f x = (∑ i, if net.input i = 0 then net.rate i else 0) -
        q * (up net m x / R x) := by
      intro x hx
      unfold boundary
      rw [(hder x hx).deriv]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : net.input i = 0
        · simp [hi, flux]
        · simp [hi]
      · simp only [q, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : net.output i = 0
        · have hin : net.input i = m := by
            rcases h i with h1 | h1 <;> omega
          have hj : jump net i * g x = -(m * g x) := by simp [jump, hi, hin]
          rw [if_pos hi, if_pos hi, hj, hmg' x hx, hR, flux, hin]
          have : x ^ m ≠ 0 := (pow_pos hx m).ne'
          have h3 : R x ≠ 0 := by
            have := (hQ x hx).ne'; rw [hR] at this; exact right_ne_zero_of_mul this
          field_simp
        · simp [hi]
    have hupc : Tendsto (up net m) (𝓝[>] 0) (𝓝 (up net m 0)) :=
      ((up_smooth net m).continuous.tendsto 0).mono_left nhdsWithin_le_nhds
    have hRc : Tendsto R (𝓝[>] 0) (𝓝 (R 0)) := by
      have : Continuous R := by
        refine continuous_finsetSum _ fun i _ => ?_
        split_ifs <;> fun_prop
      exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have heq : boundary net f =ᶠ[𝓝[>] 0] fun x => (∑ i, if net.input i = 0 then net.rate i else 0) -
        q * (up net m x / R x) := by
      filter_upwards [self_mem_nhdsWithin] with x hx using hbd x hx
    refine Tendsto.congr' heq.symm ?_
    by_cases hq : ∃ i, net.output i = 0
    · have hq0 : 0 < q := by
        obtain ⟨i, hi⟩ := hq
        refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
        · split_ifs; exacts [(net.rate_pos j).le, le_rfl]
        · rw [if_pos hi]; exact net.rate_pos i
      have := ((hupc.div hRc (by rw [hR0]; exact hq0.ne')).const_mul q).const_sub
        (∑ i, if net.input i = 0 then net.rate i else 0)
      rw [hR0, hup0, mul_div_cancel₀ _ hq0.ne', sub_self] at this
      exact this
    · have h1 : q = 0 := Finset.sum_eq_zero fun i _ => if_neg (fun hc => hq ⟨i, hc⟩)
      have h2 : (∑ i, if net.input i = 0 then net.rate i else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => if_neg (hcase.resolve_left hq i)
      rw [h1, h2]; simp
  · have hgs : ∀ x > 0, |x - a| < δ → (a < x → 0 < g x) ∧ (x < a → g x < 0) := by
      intro x hx hxa
      have h1 := hsign x hx hxa
      rw [field_eq net m h] at h1
      constructor
      · intro hh
        have h2 := h1.1 hh
        have h3 : up net m x < dn net m x := by nlinarith
        exact div_pos (sub_pos.2 (Real.log_lt_log (hP x hx) h3)) hm'
      · intro hh
        have h2 := h1.2 hh
        have h3 : dn net m x < up net m x := by nlinarith
        exact div_neg_of_neg_of_pos (sub_neg.2 (Real.log_lt_log (hQ x hx) h3)) hm'
    refine ⟨δ, hδ, fun x hx hxa hne => ?_⟩
    rw [(hder x hx).deriv]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · constructor
      · have h1 : 0 < ∫ t in x..a, -g t := by
          refine intervalIntegral.intervalIntegral_pos_of_pos_on (hint x hx).symm.neg (fun t ht => ?_) hlt
          have := (hgs t (hx.trans ht.1) (by
            rw [abs_lt] at hxa ⊢; constructor <;> linarith [ht.1, ht.2])).2 ht.2
          linarith
        rw [intervalIntegral.integral_neg, ← intervalIntegral.integral_symm] at h1
        exact h1
      · exact mul_neg_of_neg_of_pos ((hgs x hx hxa).2 hlt) ((hsign x hx hxa).2 hlt)
    · constructor
      · refine intervalIntegral.intervalIntegral_pos_of_pos_on (hint x hx) (fun t ht => ?_) hlt
        exact (hgs t (ha.trans ht.1) (by
            rw [abs_lt] at hxa ⊢; constructor <;> linarith [ht.1, ht.2])).1 ht.1
      · exact mul_neg_of_pos_of_neg ((hgs x hx hxa).1 hlt) ((hsign x hx hxa).1 hlt)
