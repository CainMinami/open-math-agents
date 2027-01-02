import OMAStatements.S_mo_141123_c2
import Mathlib

namespace Pf141123
open MeasureTheory ProbabilityTheory OMA.S_mo_141123_c2

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}

lemma p1y (hX : Measurable X) (hY : Measurable Y) (h : Discrete μ Y) : Abs3 μ X Y := by
  obtain ⟨C, hC, hYC⟩ := h
  refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
  have h1 := Measure.measure_ae_null_of_prod_null h0
  have h2 : ∀ᵐ ω ∂μ, (μ.map Y) (Prod.mk (X ω) ⁻¹' N) = 0 := ae_of_ae_map hX.aemeasurable h1
  have h3 : ∀ᵐ ω ∂μ, ∀ b ∈ C, Y ω = b → (X ω, b) ∉ N := by
    rw [ae_ball_iff hC]
    intro b _
    by_cases hb : (μ.map Y) {b} = 0
    · rw [Measure.map_apply hY (measurableSet_singleton b)] at hb
      have : ∀ᵐ ω ∂μ, ¬ (Y ω = b) := by rw [ae_iff]; simp only [not_not]; exact hb
      filter_upwards [this] with ω hω h; exact absurd h hω
    · filter_upwards [h2] with ω hω _ hmem
      exact hb (measure_mono_null (by simpa using hmem) hω)
  rw [joint, Measure.map_apply (hX.prodMk hY) hN]
  have h4 : ∀ᵐ ω ∂μ, ¬ ((X ω, Y ω) ∈ N) := by
    filter_upwards [h3, hYC] with ω a b; exact a _ b rfl
  rw [ae_iff] at h4; simp only [not_not] at h4; exact h4

lemma abs3_symm (hX : Measurable X) (hY : Measurable Y) (h : Abs3 μ Y X) : Abs3 μ X Y := by
  have h1 := h.map measurable_swap
  unfold Abs3
  have e1 : (joint μ Y X).map Prod.swap = joint μ X Y := by
    rw [joint, Measure.map_map measurable_swap (hY.prodMk hX)]; rfl
  have e2 : (prodLaw μ Y X).map Prod.swap = prodLaw μ X Y := by
    rw [prodLaw, Measure.prod_swap]; rfl
  rwa [e1, e2] at h1

lemma atoms (hX : Measurable X) (h : Discrete μ X) : ∀ᵐ x ∂(μ.map X), (μ.map X) {x} ≠ 0 := by
  obtain ⟨C, hC, hXC⟩ := h
  have h1 : ∀ᵐ x ∂(μ.map X), x ∈ C := (ae_map_iff hX.aemeasurable hC.measurableSet).2 hXC
  have h2 : ∀ᵐ x ∂(μ.map X), ∀ b ∈ C, (μ.map X) {b} = 0 → x ≠ b := by
    rw [ae_ball_iff hC]
    intro b _
    by_cases hb : (μ.map X) {b} = 0
    · have : ∀ᵐ x ∂(μ.map X), x ≠ b := by rw [ae_iff]; simpa using hb
      filter_upwards [this] with x hx _; exact hx
    · exact Filter.Eventually.of_forall fun x h => absurd h hb
  filter_upwards [h1, h2] with x a b c; exact b x a c rfl

lemma p2 (hX : Measurable X) (hY : Measurable Y) (dX : Discrete μ X) (dY : Discrete μ Y) :
    (Abs3 μ X Y ∧ Abs4 μ X Y) ↔
      ∀ a b : ℝ, μ {ω | X ω = a} ≠ 0 → μ {ω | Y ω = b} ≠ 0 → μ {ω | X ω = a ∧ Y ω = b} ≠ 0 := by
  have sX : ∀ a, (μ.map X) {a} = μ {ω | X ω = a} := fun a =>
    Measure.map_apply hX (measurableSet_singleton a)
  have sY : ∀ a, (μ.map Y) {a} = μ {ω | Y ω = a} := fun a =>
    Measure.map_apply hY (measurableSet_singleton a)
  have sJ : ∀ a b, joint μ X Y {(a, b)} = μ {ω | X ω = a ∧ Y ω = b} := fun a b => by
    rw [joint, Measure.map_apply (hX.prodMk hY) (measurableSet_singleton _)]
    congr 1; ext ω; simp
  constructor
  · rintro ⟨-, h⟩ a b ha hb h0
    rw [← sJ] at h0
    have := h h0
    rw [prodLaw, ← Set.singleton_prod_singleton, Measure.prod_prod, sX, sY] at this
    exact (mul_ne_zero ha hb) this
  · intro h
    refine ⟨p1y hX hY dY, Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_⟩
    rw [prodLaw, Measure.measure_prod_null hN]
    filter_upwards [atoms hX dX] with x hx
    have : ∀ᵐ y ∂(μ.map Y), ¬ ((x, y) ∈ N) := by
      filter_upwards [atoms hY dY] with y hy hmem
      rw [sX] at hx
      rw [sY] at hy
      have := h x y hx hy
      rw [← sJ] at this
      exact this (measure_mono_null (by simpa using hmem) h0)
    rw [ae_iff] at this
    simp only [not_not] at this; exact this

lemma p3 (hX : Measurable X) : Abs3 μ X X ↔ Discrete μ X := by
  refine ⟨fun h => ?_, p1y hX hX⟩
  have hp : IsProbabilityMeasure (μ.map X) := Measure.isProbabilityMeasure_map hX.aemeasurable
  have hD : {x : ℝ | 0 < (μ.map X) {x}}.Countable := by
    simpa using Measure.countable_meas_level_set_pos (μ := μ.map X) (g := id) measurable_id
  refine ⟨_, hD, ?_⟩
  set D := {x : ℝ | 0 < (μ.map X) {x}} with hDdef
  have hN : MeasurableSet {p : ℝ × ℝ | p.1 = p.2 ∧ p.1 ∉ D} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).inter
      (measurable_fst hD.measurableSet.compl)
  have h0 : prodLaw μ X X {p : ℝ × ℝ | p.1 = p.2 ∧ p.1 ∉ D} = 0 := by
    rw [prodLaw, Measure.measure_prod_null hN]
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ D
    · simp [hx]
    · refine measure_mono_null (t := {x}) ?_ ?_
      · rintro y ⟨hy, -⟩; exact hy.symm
      · simpa [hDdef] using hx
  have h1 := h h0
  rw [joint, Measure.map_apply (hX.prodMk hX) hN] at h1
  rw [ae_iff]
  simpa using h1

lemma p5 (hX : Measurable X) (h : Abs4 μ X X) : ∃ c : ℝ, ∀ᵐ ω ∂μ, X ω = c := by
  refine Filter.exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU => ?_
  have h0 : joint μ X X (U ×ˢ Uᶜ) = 0 := by
    rw [joint, Measure.map_apply (hX.prodMk hX) (hU.prod hU.compl)]
    convert measure_empty (μ := μ)
    ext ω; simp
  have h1 := h h0
  rw [prodLaw, Measure.prod_prod, mul_eq_zero, Measure.map_apply hX hU,
    Measure.map_apply hX hU.compl] at h1
  rcases h1 with h1 | h1
  · right; rw [ae_iff]; simp only [not_not]; exact h1
  · left; rw [ae_iff]; exact h1

lemma p5' (h : ∃ c : ℝ, ∀ᵐ ω ∂μ, X ω = c) : IndepFun X X μ := by
  obtain ⟨c, hc⟩ := h
  have e : (fun _ : Ω => c) =ᵐ[μ] X := by filter_upwards [hc] with ω h; exact h.symm
  exact (indepFun_const_left c (fun _ : Ω => c)).congr e e

lemma p4 (hX : Measurable X) (h : IndepFun X X μ) : Abs4 μ X X := by
  rw [indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hX.aemeasurable] at h
  rw [Abs4, prodLaw, ← h, joint]

end Pf141123

open Pf141123 in
theorem OMA.solution : type_of% @OMA.S_mo_141123_c2.main := by
  intro Ω _ μ _ X Y hX hY
  exact ⟨fun h => h.elim (fun h => abs3_symm hX hY (p1y hY hX h)) (p1y hX hY), p2 hX hY, p3 hX,
    ⟨fun h => p5' (p5 hX h), p4 hX⟩, ⟨p5 hX, fun h => p4 hX (p5' h)⟩⟩
