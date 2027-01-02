import OMAReductions.R_arxiv_2611_16672_c2_R2_H2_R1_H1_R1_H2_R1_H1_R1

-- Credit: @Qwert-ly

/-!
# Scalar widths from affine inequalities

Include redundant box inequalities so that the positive region is bounded even
off the affine span. The product of squared positive parts then agrees locally
at each positive point with one fixed polynomial on a compact set.

For clearance, extrapolate from a fixed interior point by a fraction controlled
by the product. For the lower bound, extrapolate until the first inequality
becomes an equality. The two geometric inputs involve only affine half-spaces.
-/

namespace OMA.R_arxiv_2611_16672_c2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

open Set Filter FirstOrder
open scoped Topology ContDiff Classical
open OMA.S_arxiv_2611_16672_c2

/-- A bounded half-space presentation of one simplex. One can augment the
facet inequalities by a box strictly containing the simplex and scale each
inequality to be at most one there. -/
def H1 : Prop :=
  ∀ (n : ℕ) (K : OMA.S_arxiv_2611_16672_c2.Complex n) (s : Finset (Space n)), s ∈ K.faces →
    let D := {x | ∃ q ∈ K.faces, q ⊂ s ∧ x ∈ hull q}
    ∃ B : Finset (Space n →ᵃ[ℝ] ℝ), B.Nonempty ∧ (hull s \ D).Nonempty ∧
      IsCompact {x | ∀ b ∈ B, 0 ≤ b x} ∧
      (∀ z ∈ hull s, ∀ b ∈ B, b z ≤ 1) ∧
      ∀ z ∈ affineSpan ℝ (s : Set (Space n)),
        (z ∈ hull s ↔ ∀ b ∈ B, 0 ≤ b z) ∧
        (z ∈ hull s \ D ↔ ∀ b ∈ B, 0 < b z)

/-- Separate the open face from one simplex missing a vertex of that face.
Equality on their common boundary is allowed. -/
def H2 : Prop :=
  ∀ (n : ℕ) (K : OMA.S_arxiv_2611_16672_c2.Complex n) (s : Finset (Space n)), s ∈ K.faces →
    ∀ q ∈ K.faces, ¬s ⊆ q →
    let D := {x | ∃ t ∈ K.faces, t ⊂ s ∧ x ∈ hull t}
    ∃ g : Space n →ᵃ[ℝ] ℝ, (∀ z ∈ hull s \ D, 0 < g z) ∧ ∀ y ∈ hull q, g y ≤ 0

noncomputable section

variable {n : ℕ}

private abbrev Test (n : ℕ) := Space n →ᵃ[ℝ] ℝ

private def cut (t : ℝ) : ℝ := if 0 < t then t ^ 2 else 0

private def mass (B : Finset (Test n)) (x : Space n) : ℝ := ∏ b ∈ B, cut (b x)

private lemma affine_eq (b : Test n) (x : Space n) : b x = b.linear x + b 0 := by
  have e : b.linear (x - 0) = b x - b 0 := b.linearMap_vsub x 0
  rw [sub_zero] at e
  exact sub_eq_iff_eq_add.mp e.symm

section Language

private abbrev DF {α : Type} (f : (α → ℝ) → ℝ) :=
  (univ : Set ℝ).DefinableFun (analyticLanguage true) f

variable {α : Type} {u v : (α → ℝ) → ℝ}

private lemma df_proj (i : α) : DF (fun x => x i) :=
  Set.DefinableFun.proj (L := analyticLanguage true) (i := i)

private lemma df_const (c : ℝ) : DF (fun _ : α → ℝ => c) :=
  (analyticLanguage true).definableFun_const α (mem_univ c)

private lemma df_pair (hu : DF u) (hv : DF v) :
    (univ : Set ℝ).DefinableMap (analyticLanguage true) (fun x => ![u x, v x]) := by
  intro i
  fin_cases i
  · exact hu
  · exact hv

private lemma df_add (hu : DF u) (hv : DF v) : DF (fun x => u x + v x) := by
  have h := Set.DefinableFun.fun_symbol (M := ℝ) (L := analyticLanguage true)
    (n := 2) AnalyticSymbol.add
  exact Set.DefinableFun.comp (df_pair hu hv) (Set.DefinableFun.of_empty h)

private lemma df_mul (hu : DF u) (hv : DF v) : DF (fun x => u x * v x) := by
  have h := Set.DefinableFun.fun_symbol (M := ℝ) (L := analyticLanguage true)
    (n := 2) AnalyticSymbol.mul
  exact Set.DefinableFun.comp (df_pair hu hv) (Set.DefinableFun.of_empty h)

private lemma df_cut (hu : DF u) : DF (fun x => cut (u x)) := by
  have rel : (∅ : Set ℝ).Definable (analyticLanguage true)
      {x : Fin 2 → ℝ | x 0 < x 1} := by
    rw [Set.empty_definable_iff]
    let r : (analyticLanguage true).Relations 2 := OrderSymbol.lt
    refine ⟨r.formula₂ (.var 0) (.var 1), ?_⟩
    ext x
    exact (Language.Formula.realize_rel₂ (v := x) (R := r)
      (t₁ := .var 0) (t₂ := .var 1)).symm
  have hp : (univ : Set ℝ).Definable (analyticLanguage true) {x | 0 < u x} :=
    (rel.mono (empty_subset (univ : Set ℝ))).preimage_map (df_pair (df_const 0) hu)
  have hs : DF (fun x => u x ^ 2) := by
    simpa only [pow_two] using df_mul hu hu
  let _ : DecidablePred (fun x => 0 < u x) := fun x => inferInstanceAs (Decidable (0 < u x))
  exact Set.DefinableFun.ite (p := fun x => 0 < u x) hp hs (df_const 0)

private lemma df_sum {ι : Type} (s : Finset ι) (f : ι → (α → ℝ) → ℝ)
    (h : ∀ i, DF (f i)) : DF (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (df_const (α := α) 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact df_add (h i) ih

private lemma df_affine (b : Test n) : DF (fun x => b x) := by
  let c := fun i : Fin n => b.linear (Pi.single i 1)
  have e : (fun x => b x) = fun x : Space n => (∑ i, x i * c i) + b 0 := by
    funext x
    rw [affine_eq]
    have decomp : x = ∑ i, x i • (Pi.single i 1 : Space n) := by
      simp only [← Pi.single_smul', smul_eq_mul, mul_one, Finset.univ_sum_single]
    conv =>
      lhs
      lhs
      rw [decomp, map_sum]
    simp only [map_smul, smul_eq_mul, c]
  rw [e]
  exact df_add (df_sum Finset.univ (fun i x => x i * c i)
    (fun i => df_mul (df_proj i) (df_const (c i)))) (df_const _)

private lemma df_mass (B : Finset (Test n)) : DF (mass B) := by
  change DF (fun x => ∏ b ∈ B, cut (b x))
  induction B using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (df_const (α := Fin n) 1)
  | @insert b B hb ih =>
    simp only [Finset.prod_insert hb]
    exact df_mul (df_cut (df_affine b)) ih

private lemma graph {u : Space n → ℝ} (hu : DF u) :
    DefinableGraph true univ (fun x : (univ : Set (Space n)) => fun _ : Fin 1 => u x.val) := by
  have d : DF (fun z : Fin n ⊕ Fin 1 → ℝ => u (z ∘ Sum.inl)) :=
    Set.DefinableFun.comp (g := fun z : Fin n ⊕ Fin 1 → ℝ => z ∘ Sum.inl)
      (fun i => df_proj (Sum.inl i)) hu
  have h := Set.DefinableFun.ofPred_eq (df_proj (α := Fin n ⊕ Fin 1) (Sum.inr 0)) d
  unfold DefinableGraph
  refine Eq.mpr (congrArg ((univ : Set ℝ).Definable (analyticLanguage true)) ?_) h
  ext z
  constructor
  · rintro ⟨x, _, hx, hy⟩
    have e : z ∘ Sum.inl = x.val := funext hx
    change z (Sum.inr 0) = u (z ∘ Sum.inl)
    rw [e]
    exact hy 0
  · intro hz
    refine ⟨⟨z ∘ Sum.inl, mem_univ _⟩, mem_univ _, fun _ => rfl, ?_⟩
    intro j
    fin_cases j
    exact hz

end Language

private lemma cut_deriv (t : ℝ) : HasDerivAt cut (2 * max t 0) t := by
  have sq (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_id' x).fun_pow 2
  rcases lt_trichotomy t 0 with h | rfl | h
  · rw [max_eq_right h.le, mul_zero]
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy
    exact if_neg (not_lt.mpr (le_of_lt hy))
  · rw [max_self, mul_zero]
    have left : HasDerivWithinAt cut 0 (Iic 0) 0 := by
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_mem ?_ (Set.mem_Iic.mpr le_rfl)
      intro y hy
      exact if_neg (not_lt.mpr hy)
    have right : HasDerivWithinAt cut 0 (Ici 0) 0 := by
      have d := sq 0
      rw [mul_zero] at d
      refine d.hasDerivWithinAt.congr_of_mem ?_ (Set.mem_Ici.mpr le_rfl)
      intro y hy
      rcases (show 0 ≤ y from hy).eq_or_lt with rfl | hp
      · simp [cut]
      · exact if_pos hp
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using left.union right
  · rw [max_eq_left h.le]
    apply (sq t).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with y hy
    exact if_pos hy

private lemma cut_c1 : ContDiff ℝ 1 cut := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x => (cut_deriv x).differentiableAt, ?_⟩
  rw [show deriv cut = fun x => 2 * max x 0 from funext fun x => (cut_deriv x).deriv]
  exact continuous_const.mul (continuous_id.max continuous_const)

private lemma smooth_test (b : Test n) : ContDiff ℝ ∞ b := by
  let L := LinearMap.toContinuousLinearMap b.linear
  rw [show ⇑b = fun x => L x + b 0 from funext (affine_eq b)]
  exact L.contDiff.add contDiff_const

private lemma mass_c1 (B : Finset (Test n)) : ContDiff ℝ 1 (mass B) := by
  unfold mass
  exact contDiff_prod (f := fun b : Test n => fun x => cut (b x))
    (fun b _ => cut_c1.comp ((smooth_test b).of_le (by simp)))

private lemma mass_nn (B : Finset (Test n)) (x : Space n) : 0 ≤ mass B x := by
  unfold mass
  apply Finset.prod_nonneg
  intro b _
  unfold cut
  split
  · exact sq_nonneg _
  · exact le_rfl

private lemma mass_pos (B : Finset (Test n)) (x : Space n) :
    0 < mass B x ↔ ∀ b ∈ B, 0 < b x := by
  constructor
  · intro h b hb
    by_contra bad
    have e : mass B x = 0 :=
      Finset.prod_eq_zero (f := fun a : Test n => cut (a x)) hb (show cut (b x) = 0 from if_neg bad)
    exact h.ne' e
  · intro h
    unfold mass
    apply Finset.prod_pos
    intro b hb
    rw [cut, if_pos (h b hb)]
    exact pow_pos (h b hb) _

private lemma mass_eq {B : Finset (Test n)} {x : Space n} (h : 0 < mass B x) :
    mass B x = ∏ b ∈ B, (b x) ^ 2 := by
  unfold mass
  apply Finset.prod_congr rfl
  intro b hb
  exact if_pos ((mass_pos B x).mp h b hb)

private lemma regular (B : Finset (Test n)) (hc : IsCompact {x | ∀ b ∈ B, 0 ≤ b x})
    {ε : ℝ} (he : 0 < ε) :
    let ρ := fun x => ε * mass B x
    (∀ x, 0 < ρ x → ContDiffAt ℝ ∞ ρ x) ∧
    ∀ k : ℕ, ∃ C : ℝ, ∀ x, 0 < ρ x → ‖iteratedFDeriv ℝ k ρ x‖ ≤ C := by
  intro ρ
  let p := fun x : Space n => ε * ∏ b ∈ B, (b x) ^ 2
  have dp : ContDiff ℝ ∞ p :=
    contDiff_const.mul (contDiff_prod (f := fun b : Test n => fun x => (b x) ^ 2)
      (fun b _ => (smooth_test b).pow 2))
  have pos (x) (hx : 0 < ρ x) : 0 < mass B x := pos_of_mul_pos_right hx he.le
  have eq (x) (hx : 0 < ρ x) : ρ =ᶠ[𝓝 x] p := by
    filter_upwards [(mass_c1 B).continuous.continuousAt.eventually
      (lt_mem_nhds (pos x hx))] with y hy
    exact congrArg (ε * ·) (mass_eq hy)
  refine ⟨fun x hx => dp.contDiffAt.congr_of_eventuallyEq (eq x hx), ?_⟩
  intro k
  obtain ⟨C, bound⟩ := hc.exists_bound_of_continuousOn
    (dp.continuous_iteratedFDeriv (m := k) (WithTop.coe_le_coe.mpr le_top)).continuousOn
  refine ⟨C, fun x hx => ?_⟩
  rw [((eq x hx).iteratedFDeriv ℝ k).eq_of_nhds]
  exact bound x (fun b hb => ((mass_pos B x).mp (pos x hx) b hb).le)

section Estimates

variable {s : Finset (Space n)} {D : Set (Space n)} {B : Finset (Test n)}
variable {o z : Space n}

private lemma plane (hz : z ∈ hull s) : z ∈ affineSpan ℝ (s : Set (Space n)) := by
  rw [← affineSpan_convexHull]
  exact subset_affineSpan ℝ _ hz

private def extend (o z : Space n) (t : ℝ) := AffineMap.lineMap o z (1 / (1 - t))

private lemma eval_extend (b : Test n) (o z : Space n) {t : ℝ} (ht : t < 1) :
    b (extend o z t) = (b z - t * b o) / (1 - t) := by
  rw [extend, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring]
  field_simp [(sub_pos.mpr ht).ne']
  ring

private def Presents (B : Finset (Test n)) (s : Finset (Space n)) (D : Set (Space n)) :=
  ∀ z ∈ affineSpan ℝ (s : Set (Space n)),
    (z ∈ hull s ↔ ∀ b ∈ B, 0 ≤ b z) ∧
    (z ∈ hull s \ D ↔ ∀ b ∈ B, 0 < b z)

private lemma affine_bound (pres : Presents B s D)
    (cap : ∀ x ∈ hull s, ∀ b ∈ B, b x ≤ 1)
    (ho : o ∈ hull s \ D) (g : Test n) (hg : ∀ x ∈ hull s \ D, 0 < g x)
    (hz : z ∈ hull s \ D) : g o / 2 * mass B z < g z := by
  have pos := (pres z (plane hz.1)).2.mp hz
  have mp := (mass_pos B z).mpr pos
  have sq (b) (hb : b ∈ B) : b z ^ 2 ≤ b z := by
    rw [pow_two]
    exact mul_le_of_le_one_right (pos b hb).le (cap z hz.1 b hb)
  have up : mass B z ≤ 1 := by
    rw [mass_eq mp]
    exact Finset.prod_le_one (fun _ _ => sq_nonneg _)
      (fun b hb => (sq b hb).trans (cap z hz.1 b hb))
  let t := mass B z / 2
  have ht : t < 1 := by
    unfold t
    linarith
  have hw : extend o z t ∈ hull s \ D := by
    have hwA : extend o z t ∈ affineSpan ℝ (s : Set (Space n)) :=
      AffineMap.lineMap_mem (1 / (1 - t)) (plane ho.1) (plane hz.1)
    apply (pres _ hwA).2.mpr
    intro b hb
    rw [eval_extend b o z ht]
    refine div_pos ?_ (sub_pos.mpr ht)
    have small : mass B z ≤ b z := by
      rw [mass_eq mp]
      have sub : ({b} : Finset (Test n)) ⊆ B := Finset.singleton_subset_iff.mpr hb
      have e := Finset.prod_le_prod_of_subset_of_le_one (f := fun a : Test n => a z ^ 2)
        sub (fun _ _ => sq_nonneg _) (fun a ha _ => (sq a ha).trans (cap z hz.1 a ha))
      rw [Finset.prod_singleton] at e
      exact e.trans (sq b hb)
    have lt : t < b z := by
      unfold t
      linarith
    exact sub_pos.mpr ((mul_le_of_le_one_right (half_pos mp).le (cap o ho.1 b hb)).trans_lt lt)
  have e := hg _ hw
  rw [eval_extend g o z ht] at e
  rw [lt_div_iff₀ (sub_pos.mpr ht), zero_mul] at e
  calc
    g o / 2 * mass B z = t * g o := by
      unfold t
      ring
    _ < g z := sub_pos.mp e

private lemma first_contact (pres : Presents B s D) (hne : B.Nonempty)
    (ho : o ∈ hull s \ D) (hz : z ∈ hull s \ D)
    {M : ℝ} (hd : ∀ w ∈ hull s, dist o w ≤ M)
    (hi : ∀ w ∈ hull s, Metric.infDist w D ≤ M) :
    ∃ t : ℝ, 0 < t ∧ Metric.infDist z D ≤ t * M ∧ ∀ b ∈ B, t * b o ≤ b z := by
  have po := (pres o (plane ho.1)).2.mp ho
  have pz := (pres z (plane hz.1)).2.mp hz
  obtain ⟨a, ha, hmin⟩ := B.exists_min_image (fun b => b z / b o) hne
  let t := a z / a o
  have tp : 0 < t := div_pos (pz a ha) (po a ha)
  have le (b) (hb : b ∈ B) : t * b o ≤ b z := (le_div_iff₀ (po b hb)).mp (hmin b hb)
  refine ⟨t, tp, ?_, le⟩
  by_cases ht : t < 1
  · let w := extend o z t
    have planew : w ∈ affineSpan ℝ (s : Set (Space n)) :=
      AffineMap.lineMap_mem (1 / (1 - t)) (plane ho.1) (plane hz.1)
    have hw : w ∈ hull s := by
      apply (pres w planew).1.mpr
      intro b hb
      unfold w
      rw [eval_extend b o z ht]
      exact div_nonneg (sub_nonneg.mpr (le b hb)) (sub_pos.mpr ht).le
    have edge : w ∈ D := by
      by_contra bad
      have h := (pres w planew).2.mp ⟨hw, bad⟩ a ha
      have e : t * a o = a z := div_mul_cancel₀ _ (po a ha).ne'
      unfold w at h
      rw [eval_extend a o z ht, e, sub_self, zero_div] at h
      exact lt_irrefl _ h
    have back : AffineMap.lineMap o w (1 - t) = z := by
      unfold w extend
      rw [AffineMap.lineMap_lineMap_right, mul_one_div, div_self (sub_pos.mpr ht).ne',
        AffineMap.lineMap_apply_one]
    calc
      Metric.infDist z D ≤ dist z w := Metric.infDist_le_dist_of_mem edge
      _ = t * dist o w := by
        conv =>
          lhs
          lhs
          rw [← back]
        rw [dist_lineMap_right, sub_sub_cancel, Real.norm_eq_abs, abs_of_pos tp]
      _ ≤ t * M := mul_le_mul_of_nonneg_left (hd w hw) tp.le
  · exact (hi z hz.1).trans (le_mul_of_one_le_left
      (dist_nonneg.trans (hd o ho.1)) (le_of_not_gt ht))

private lemma lower (pres : Presents B s D) (hne : B.Nonempty)
    (ho : o ∈ hull s \ D) {ε : ℝ} (he : 0 < ε) :
    ∃ (m : ℕ) (C : ℝ), ∀ x ∈ hull s \ D,
      Metric.infDist x D ^ (m + 1) ≤ C * (ε * mass B x) := by
  have compact : IsCompact (hull s) := s.finite_toSet.isCompact_convexHull ℝ
  have cd : Continuous (fun x : Space n => dist o x) := continuous_const.dist continuous_id
  obtain ⟨R, hr⟩ := compact.bddAbove_image cd.continuousOn
  obtain ⟨S, hs⟩ := compact.bddAbove_image (Metric.continuous_infDist_pt D).continuousOn
  let M := max R S
  have hd (x) (hx : x ∈ hull s) : dist o x ≤ M :=
    (hr (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  have hi (x) (hx : x ∈ hull s) : Metric.infDist x D ≤ M :=
    (hs (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  have mn : 0 ≤ M := dist_nonneg.trans (hd o ho.1)
  let k := 2 * B.card
  have kp : 0 < k := Nat.mul_pos (by decide) (Finset.card_pos.mpr hne)
  have po := (pres o (plane ho.1)).2.mp ho
  have mp := (mass_pos B o).mpr po
  refine ⟨k - 1, M ^ k / (ε * mass B o), ?_⟩
  intro x hx
  obtain ⟨t, tp, hdist, hle⟩ := first_contact pres hne ho hx hd hi
  have px := (mass_pos B x).mpr ((pres x (plane hx.1)).2.mp hx)
  have prod : t ^ k * mass B o ≤ mass B x := by
    unfold k
    rw [mass_eq mp, mass_eq px, pow_mul,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    · intro _ _
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    intro b hb
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg tp.le (po b hb).le) (hle b hb) _
  rw [Nat.sub_add_cancel kp]
  calc
    Metric.infDist x D ^ k ≤ (t * M) ^ k := pow_le_pow_left₀ Metric.infDist_nonneg hdist _
    _ = M ^ k / (ε * mass B o) * (ε * (t ^ k * mass B o)) := by
      rw [mul_pow, show ε * (t ^ k * mass B o) = (ε * mass B o) * t ^ k by ring,
        ← mul_assoc, div_mul_cancel₀ _ (mul_pos he mp).ne', mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left prod he.le)
      (div_nonneg (pow_nonneg mn _) (mul_pos he mp).le)

end Estimates

private lemma separator_bound (g : Test n) {y z : Space n} (hy : g y ≤ 0) :
    g z ≤ (‖LinearMap.toContinuousLinearMap g.linear‖ + 1) * dist y z := by
  let L := LinearMap.toContinuousLinearMap g.linear
  have e : L (z - y) = g z - g y := g.linearMap_vsub z y
  calc
    g z ≤ g z - g y := by linarith
    _ ≤ ‖g z - g y‖ := by
      rw [Real.norm_eq_abs]
      exact le_abs_self _
    _ = ‖L (z - y)‖ := by rw [e]
    _ ≤ ‖L‖ * ‖z - y‖ := L.le_opNorm _
    _ ≤ (‖L‖ + 1) * dist y z := by
      rw [dist_comm, dist_eq_norm]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

theorem main : H1 → H2 → OMA.R_arxiv_2611_16672_c2_R2_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro present separate n K fin s hs D f hf
  obtain ⟨B, hne, ⟨o, ho⟩, hc, cap, pres⟩ := present n K s hs
  have thin : ∀ᶠ ε : ℝ in 𝓝 0, ∀ q ∈ K.faces, ∀ i ∈ s, s ⊆ q →
      ∀ z ∈ hull s \ D, ε * mass B z < f q i z := by
    apply (eventually_all_finite fin).mpr
    intro q hq
    apply (eventually_all_finset s).mpr
    intro i hi
    by_cases sub : s ⊆ q
    · have hg := hf q hq sub i hi
      filter_upwards [gt_mem_nhds (half_pos (hg o ho))] with ε hε
      intro _ z hz
      exact (mul_le_mul_of_nonneg_right hε.le (mass_nn B z)).trans_lt
        (affine_bound pres cap ho (f q i) hg hz)
    · exact Eventually.of_forall fun _ h => (sub h).elim
  have clear : ∀ᶠ ε : ℝ in 𝓝 0, ∀ q ∈ K.faces, ¬s ⊆ q →
      ∀ z ∈ hull s \ D, ∀ y ∈ hull q, ε * mass B z < dist y z := by
    apply (eventually_all_finite fin).mpr
    intro q hq
    by_cases sub : s ⊆ q
    · exact Eventually.of_forall fun _ h => (h sub).elim
    obtain ⟨g, hg, neg⟩ := separate n K s hs q hq sub
    let L := ‖LinearMap.toContinuousLinearMap g.linear‖ + 1
    have lp : 0 < L := by
      unfold L
      positivity
    filter_upwards [gt_mem_nhds (div_pos (half_pos (hg o ho)) lp)] with ε hε
    intro _ z hz y hy
    have e : L * ε ≤ g o / 2 := by
      rw [mul_comm]
      exact ((lt_div_iff₀ lp).mp hε).le
    apply (mul_lt_mul_iff_right₀ lp).mp
    rw [← mul_assoc]
    exact ((mul_le_mul_of_nonneg_right e (mass_nn B z)).trans_lt
      (affine_bound pres cap ho g hg hz)).trans_le (separator_bound g (neg y hy))
  obtain ⟨ε, he, small, away⟩ := (eventually_mem_nhdsWithin.and
    ((thin.and clear).filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))).exists
  have ep : 0 < ε := he
  obtain ⟨smooth, bounds⟩ := regular B hc ep
  refine ⟨fun x => ε * mass B x, graph (df_mul (df_const ε) (df_mass B)),
    contDiff_const.mul (mass_c1 B), fun x => mul_nonneg ep.le (mass_nn B x),
    smooth, bounds, ?_, lower pres hne ho ep,
    fun z hz q hq no => away q hq no z hz,
    fun z hz q hq sub i hi => small q hq i hi sub z hz⟩
  intro z hz
  exact (mul_pos_iff_of_pos_left ep).trans ((mass_pos B z).trans (pres z hz).2.symm)

end

end OMA.R_arxiv_2611_16672_c2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
