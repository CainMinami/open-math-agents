import OMAStatements.S_arxiv_2411_01888_c2
import Mathlib

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace W2411
open OMA.S_arxiv_2411_01888_c2

lemma log_bd {u : ℝ} (hu : |u| ≤ 1 / 2) : |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hu
  have hpos : 0 < 1 + u := by linarith
  have h3 := Real.log_le_sub_one_of_pos hpos
  have h4 := Real.one_sub_inv_le_log_of_pos hpos
  have h5 : 1 - (1 + u)⁻¹ = u - u ^ 2 / (1 + u) := by field_simp; ring
  have h6 : u ^ 2 / (1 + u) ≤ 2 * u ^ 2 := by
    rw [div_le_iff₀ hpos]; nlinarith [sq_nonneg u]
  rw [abs_le]
  constructor
  · linarith
  · nlinarith [sq_nonneg u]

variable {M : Type} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {lam : ℕ → ℝ} {K : ℕ → M → M → ℝ} {B : ℕ → ℝ}

lemma heat_cont (hK : ∀ k, Continuous fun q : M × M => K k q.1 q.2)
    (hB : ∀ k x y, |K k x y| ≤ B k)
    (hs : ∀ t : ℝ, 0 < t → Summable fun k => Real.exp (-lam k * t) * B k) {t : ℝ} (ht : 0 < t) :
    Continuous fun q : M × M => heat lam K t q.1 q.2 := by
  unfold heat
  refine continuous_tsum (fun k => continuous_const.mul (hK k)) (hs t ht) fun k q => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hB k _ _) (Real.exp_pos _).le

lemma heat_expand (h0 : lam 0 = 0) (hmono : StrictMono lam) (hK0 : ∀ x y, K 0 x y = 1)
    (hB : ∀ k x y, |K k x y| ≤ B k)
    (hs : ∀ t : ℝ, 0 < t → Summable fun k => Real.exp (-lam k * t) * B k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ x y,
      |heat lam K t x y - 1 - Real.exp (-lam 1 * t) * K 1 x y| ≤ C * Real.exp (-lam 2 * t) := by
  have hs1 := (summable_nat_add_iff 2).2 (hs 1 one_pos)
  have hBn : ∀ k x y, 0 ≤ B k := fun k (x y : M) => (abs_nonneg _).trans (hB k x y)
  rcases isEmpty_or_nonempty M with he | ⟨⟨x0⟩⟩
  · exact ⟨0, le_rfl, fun _ _ x => he.elim x⟩
  have hB0 : ∀ k, 0 ≤ B k := fun k => hBn k x0 x0
  refine ⟨Real.exp (lam 2) * ∑' k, Real.exp (-lam (k + 2) * 1) * B (k + 2),
    mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun k => mul_nonneg (Real.exp_pos _).le (hB0 _)),
    fun t ht x y => ?_⟩
  have hsum : Summable fun k => Real.exp (-lam k * t) * K k x y := by
    refine Summable.of_norm_bounded (hs t (by linarith)) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hB k _ _) (Real.exp_pos _).le
  have hsplit := hsum.sum_add_tsum_nat_add 2
  rw [Finset.sum_range_succ, Finset.sum_range_one, h0, hK0] at hsplit
  have e : heat lam K t x y - 1 - Real.exp (-lam 1 * t) * K 1 x y =
      ∑' k, Real.exp (-lam (k + 2) * t) * K (k + 2) x y := by
    rw [heat, ← hsplit]
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
    ring
  rw [e, ← Real.norm_eq_abs]
  have hb := (hs1.hasSum.mul_left (Real.exp (lam 2) * Real.exp (-lam 2 * t)))
  refine (tsum_of_norm_bounded hb fun k => ?_).trans (le_of_eq (by ring))
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc]
  refine mul_le_mul ?_ (hB _ _ _) (abs_nonneg _) (by positivity)
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h2 : lam 2 ≤ lam (k + 2) := hmono.monotone (by omega)
  nlinarith

lemma key (h0 : lam 0 = 0) (hmono : StrictMono lam) (hK0 : ∀ x y, K 0 x y = 1)
    (hB : ∀ k x y, |K k x y| ≤ B k)
    (hs : ∀ t : ℝ, 0 < t → Summable fun k => Real.exp (-lam k * t) * B k) :
    ∃ δ : ℝ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ t in atTop, ∀ x y, 1 / 2 ≤ heat lam K t x y ∧
      |Real.exp (lam 1 * t) * Real.log (heat lam K t x y) - K 1 x y| ≤ δ t := by
  obtain ⟨C, hC, hexp⟩ := heat_expand h0 hmono hK0 hB hs
  have h01 : 0 < lam 1 := h0 ▸ hmono (by norm_num)
  have h12 : lam 1 < lam 2 := hmono (by norm_num)
  have lim : ∀ a : ℝ, 0 < a → Tendsto (fun t : ℝ => Real.exp (-a * t)) atTop (𝓝 0) := fun a ha =>
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  set D := |B 1| + C with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨fun t => C * Real.exp (-(lam 2 - lam 1) * t) + 2 * D ^ 2 * Real.exp (-lam 1 * t), ?_, ?_⟩
  · simpa using ((lim _ (sub_pos.2 h12)).const_mul C).add ((lim _ h01).const_mul (2 * D ^ 2))
  have hsmall : ∀ᶠ t in atTop, D * Real.exp (-lam 1 * t) < 1 / 2 := by
    have := (lim _ h01).const_mul D
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hsmall, eventually_ge_atTop 1] with t ht1 ht x y
  have h1 := hexp t ht x y
  set u := heat lam K t x y - 1 with hu
  set e1 := Real.exp (-lam 1 * t) with he1
  set e2 := Real.exp (-lam 2 * t) with he2
  have p1 : 0 < e1 := Real.exp_pos _
  have p2 : 0 < e2 := Real.exp_pos _
  have h21 : e2 ≤ e1 := Real.exp_le_exp.2 (by nlinarith)
  have hk : |e1 * K 1 x y| ≤ |B 1| * e1 := by
    rw [abs_mul, abs_of_pos p1, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hB 1 x y).trans (le_abs_self _)) p1.le
  have hu1 : |u| ≤ D * e1 := by
    have : u = (u - e1 * K 1 x y) + e1 * K 1 x y := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_left h21 hC
    rw [hD, add_mul]; linarith
  have hu2 : |u| ≤ 1 / 2 := hu1.trans ht1.le
  have hh : heat lam K t x y = 1 + u := by rw [hu]; ring
  constructor
  · rw [hh]; linarith [(abs_le.1 hu2).1]
  have hl := log_bd hu2
  have hu3 : u ^ 2 ≤ (D * e1) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu1 2
  have hinv : Real.exp (lam 1 * t) * e1 = 1 := by
    rw [he1, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  have hinv2 : Real.exp (lam 1 * t) * e2 = Real.exp (-(lam 2 - lam 1) * t) := by
    rw [he2, ← Real.exp_add]; congr 1; ring
  have hX := Real.exp_pos (lam 1 * t)
  set X := Real.exp (lam 1 * t)
  have e : X * Real.log (heat lam K t x y) - K 1 x y =
      X * ((Real.log (1 + u) - u) + (u - e1 * K 1 x y)) := by
    rw [hh]
    linear_combination (K 1 x y) * hinv
  rw [e, abs_mul, abs_of_pos hX]
  calc X * |(Real.log (1 + u) - u) + (u - e1 * K 1 x y)|
      ≤ X * (2 * (D * e1) ^ 2 + C * e2) := by
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hX.le
        linarith
    _ = C * (X * e2) + 2 * D ^ 2 * (X * e1) * e1 := by ring
    _ = _ := by rw [hinv, hinv2]; ring

variable (P : Measure M) [IsProbabilityMeasure P]

lemma int_cont {f : M → M → ℝ} (hf : Continuous fun q : M × M => f q.1 q.2) :
    Continuous fun x => ∫ y, f x y ∂P := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine continuous_of_dominated (bound := fun _ => C) (fun x => ?_) (fun x => ?_)
    (integrable_const C) ?_
  · exact (hf.comp (by fun_prop : Continuous fun y : M => (x, y))).aestronglyMeasurable
  · exact Eventually.of_forall fun y => hC (x, y) trivial
  · exact Eventually.of_forall fun y => hf.comp (by fun_prop : Continuous fun x : M => (x, y))

lemma int_int {f : M → ℝ} (hf : Continuous f) : Integrable f P :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma part1 (h0 : lam 0 = 0) (hmono : StrictMono lam) (hK0 : ∀ x y, K 0 x y = 1)
    (hK : ∀ k, Continuous fun q : M × M => K k q.1 q.2)
    (hB : ∀ k x y, |K k x y| ≤ B k)
    (hs : ∀ t : ℝ, 0 < t → Summable fun k => Real.exp (-lam k * t) * B k)
    (U : Set M) (hU : IsOpen U) (hsub : {x | ∀ z, ∫ y, K 1 z y ∂P ≤ ∫ y, K 1 x y ∂P} ⊆ U) :
    ∃ T : ℝ, ∀ t ≥ T, (diffusionMeans lam K P t).Nonempty ∧ diffusionMeans lam K P t ⊆ U := by
  have hne : Nonempty M := P.nonempty_of_neZero
  obtain ⟨δ, hδ, hkey⟩ := key h0 hmono hK0 hB hs
  have hg := int_cont P (hK 1)
  set g : M → ℝ := fun x => ∫ y, K 1 x y ∂P with hgdef
  obtain ⟨x0, -, hx0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg.continuousOn
  have hx0 : ∀ z, g z ≤ g x0 := fun z => hx0 (Set.mem_univ z)
  have hη : ∃ η : ℝ, 0 < η ∧ ∀ x, x ∉ U → g x ≤ g x0 - η := by
    rcases Uᶜ.eq_empty_or_nonempty with he | hne'
    · exact ⟨1, one_pos, fun x hx => absurd (show x ∈ Uᶜ from hx) (by rw [he]; exact id)⟩
    · obtain ⟨x1, hx1, hm⟩ := hU.isClosed_compl.isCompact.exists_isMaxOn hne' hg.continuousOn
      have hlt : g x1 < g x0 := by
        by_contra h
        exact hx1 (hsub fun z => (hx0 z).trans (not_lt.1 h))
      refine ⟨g x0 - g x1, sub_pos.2 hlt, fun x hx => ?_⟩
      have : g x ≤ g x1 := hm hx
      linarith
  obtain ⟨η, hη0, hη⟩ := hη
  have hδ' : ∀ᶠ t in atTop, δ t < η / 2 := hδ.eventually (gt_mem_nhds (by linarith))
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((hkey.and hδ').and (eventually_gt_atTop 0))
  refine ⟨T, fun t ht => ?_⟩
  obtain ⟨⟨hk, hd⟩, ht0⟩ := hT t ht
  have hc := heat_cont hK hB hs ht0
  have hlc : Continuous fun q : M × M => Real.log (heat lam K t q.1 q.2) :=
    hc.log fun q => by have := (hk q.1 q.2).1; linarith
  constructor
  · obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (int_cont P (f := fun x y => Real.log (heat lam K t x y)) hlc).neg.continuousOn
    exact ⟨x, fun z => hx (Set.mem_univ z)⟩
  · intro x hx
    by_contra hxU
    have hest : ∀ z, |Real.exp (lam 1 * t) * ∫ y, Real.log (heat lam K t z y) ∂P - g z| ≤ δ t := by
      intro z
      have hz : Continuous fun y : M => (z, y) := by fun_prop
      have i1 : Integrable (fun y => Real.exp (lam 1 * t) * Real.log (heat lam K t z y)) P :=
        (int_int P (hlc.comp hz)).const_mul _
      have i2 : Integrable (fun y => K 1 z y) P := int_int P ((hK 1).comp hz)
      show |_ - ∫ y, K 1 z y ∂P| ≤ _
      rw [← integral_const_mul, ← integral_sub i1 i2, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const
        (Eventually.of_forall fun y => (hk z y).2)).trans (le_of_eq ?_)
      simp
    have h1 := (abs_le.1 (hest x)).2
    have h2 := (abs_le.1 (hest x0)).1
    have h3 := hη x hxU
    have h4 := mul_le_mul_of_nonneg_left (neg_le_neg_iff.1 (hx x0)) (Real.exp_pos (lam 1 * t)).le
    linarith

end W2411

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_01888_c2.main := by
  intro M _ _ _ _ lam K B h0 hmono hK0 hK hB hs P _
  refine ⟨W2411.part1 P h0 hmono hK0 hK hB hs, fun E _ _ ι c r hc hr hι U hU hsub => ?_⟩
  refine W2411.part1 P h0 hmono hK0 hK hB hs U hU (fun x hx => hsub fun z => ?_)
  have key : ∀ x, ∫ y, ‖ι x - ι y‖ ^ 2 ∂P = 2 * r ^ 2 - 2 / c * ∫ y, K 1 x y ∂P := by
    intro x
    have hx : Continuous fun y : M => (x, y) := by fun_prop
    have e : ∀ y, ‖ι x - ι y‖ ^ 2 = 2 * r ^ 2 - 2 / c * K 1 x y := fun y => by
      have h2 : 2 / c * (c * ⟪ι x, ι y⟫) = 2 * ⟪ι x, ι y⟫ := by
        rw [← mul_assoc, div_mul_cancel₀ _ hc.ne']
      rw [norm_sub_sq_real, hr, hr, hι, h2]; ring
    simp only [e]
    have i2 : Integrable (fun y => 2 / c * K 1 x y) P :=
      (W2411.int_int P ((hK 1).comp hx)).const_mul _
    rw [integral_sub (integrable_const _) i2,
      integral_const_mul (2 / c) (fun y => K 1 x y)]
    simp
  rw [key, key]
  have := mul_le_mul_of_nonneg_left (hx z) (by positivity : 0 ≤ 2 / c)
  linarith
