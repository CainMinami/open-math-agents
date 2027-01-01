import OMAStatements.S_mo_53276
open OMA.S_mo_53276

-- Adapted from the Apache-2.0 open batch PR #185994 by xor2k.

namespace OMA.P53276
open MeasureTheory ProbabilityTheory Filter Topology Finset

abbrev YB := ℤ → Bool
noncomputable def g (b : Bool) : ℝ := if b then 0 else 1

noncomputable def avg (y : YB) (n : ℕ) : ℝ := (n : ℝ)⁻¹ • ∑ k ∈ range n, g (y k)

def A (p : ℝ) : Set YB := {y | Tendsto (avg y) atTop (𝓝 p)}

def sh (i : ℤ) (x : YB) : YB := λ j ↦ x (j + i)

lemma mg : Measurable g := Measurable.of_discrete

lemma mA (p : ℝ) : MeasurableSet (A p) := by
  apply measurableSet_tendsto
  intro n
  unfold avg
  exact (measurable_sum (f := λ (k : ℕ) (x : YB) => g (x k)) _ λ k _ ↦ mg.comp (measurable_pi_apply _)).const_smul ((n : ℝ)⁻¹)

lemma msh (i : ℤ) : Measurable (sh i) := by
  unfold sh; fun_prop

lemma coinP (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsProbabilityMeasure (coin p) := by
  constructor
  simp [coin]
  rw [← ENNReal.ofReal_add h0 (by linarith)]
  simp

lemma intG (p : ℝ) (h0 : 0 ≤ p) :
    ∫ b, g b ∂(coin p) = p := by
  unfold coin
  rw [integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac]
  · simp [g, ENNReal.toReal_ofReal h0]
  all_goals exact Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top

lemma flipA (p : ℝ) (hp : p ≠ 1/2) (y : YB) (hy : y ∈ A p) :
    flip y ∉ A p := by
  intro hf
  have he : p = 1 - p := by
    refine tendsto_nhds_unique hf ((tendsto_const_nhds.sub hy).congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have fg (k : ℤ) : g ((flip y) k) = 1 - g (y k) := by
      simp [OMA.S_mo_53276.flip,g]; cases y k <;> simp
    simp only [avg,fg,sum_sub_distrib,sum_const,card_range,
      smul_eq_mul,nsmul_eq_mul,mul_one,mul_sub]
    field_simp
  exact hp (by linarith)

lemma ae_A (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (i : ℤ) :
    ∀ᵐ x ∂(bern p), sh i x ∈ A p := by
  have _hc := coinP p h0 h1
  have hb : IsProbabilityMeasure (bern p) := by
    unfold bern; infer_instance
  let X : ℕ → YB → ℝ := λ k x ↦ g (x ((k : ℤ) + i))
  have hm : ∀ k, Measurable (X k) := λ k ↦ mg.comp (measurable_pi_apply _)
  have hind : iIndepFun (λ (j : ℤ) (ω : YB) => g (ω j)) (bern p) :=
    iIndepFun_infinitePi (P := λ _ ↦ coin p) (X := λ _ ↦ g)
      (λ _ ↦ mg)
  have hl : ∀ j : ℤ, (bern p).map (λ x ↦ g (x j)) =
      (coin p).map g := by
    intro j
    unfold bern
    show Measure.map (g ∘ λ x : YB => x j) _ = _
    rw [← Measure.map_map mg (measurable_pi_apply _),
      Measure.infinitePi_map_eval (λ _ ↦ coin p) j]
  have hs := strong_law_ae (μ := bern p) X
    ((integrable_const (1 : ℝ)).mono' (hm 0).aestronglyMeasurable
      (ae_of_all _ (λ x ↦ by simp [X, g]; split_ifs <;> simp)))
    (by
      intro a b hab
      exact hind.indepFun (by simpa using hab))
    (λ k ↦ ⟨(hm k).aemeasurable, (hm 0).aemeasurable, by
      simp only [X]; rw [hl, hl]⟩)
  have hi : (bern p)[X 0] = p := by
    rw [← integral_map (μ := bern p) (φ := λ x : YB => x ((0 : ℕ) + i))
      (f := g) (measurable_pi_apply _).aemeasurable mg.aestronglyMeasurable]
    unfold bern
    rw [Measure.infinitePi_map_eval (λ _ ↦ coin p)]
    exact intG p h0
  rw [hi] at hs
  exact hs

end OMA.P53276

open OMA.P53276 MeasureTheory Filter in
theorem OMA.solution : type_of% @OMA.S_mo_53276.main := by
  intro p h0 h1 hp
  classical
  let ψ (x : YB) (i : ℤ) := if sh i x ∈ A p then x i else !(x i)
  have ha : ∀ᵐ x ∂(bern p), ∀ i : ℤ, sh i x ∈ A p :=
    ae_all_iff.2 (λ i ↦ ae_A p h0 h1 i)
  have hid x (hx : ∀ i : ℤ, sh i x ∈ A p) : ψ x = x := by funext i; simp [ψ,hx i]
  refine ⟨ψ, ?_, ?_, ?_, ?_, ?_⟩
  · refine measurable_pi_lambda _ (λ i ↦ ?_)
    refine Measurable.ite ((mA p).preimage (msh i))
      (measurable_pi_apply i) ((Measurable.of_discrete (f := λ b : Bool => !b)).comp (measurable_pi_apply i))
  · intro x
    funext i
    have : sh i (shift x) = sh (i + 1) x := by
      funext j; simp [sh, shift]; ring_nf
    simp only [ψ, shift, this]
  · have : ψ =ᵐ[bern p] id := ha.mono hid
    rw [Measure.map_congr this, Measure.map_id]
  · filter_upwards [ha] with x hx
    refine ⟨0, 0, le_rfl, ?_⟩
    filter_upwards [ha] with x' hx' hagree
    rw [hid x hx, hid x' hx']
    exact hagree 0 le_rfl le_rfl
  · filter_upwards [ha] with x hx
    rw [hid x hx]
    funext i
    have hn : sh i (flip x) ∉ A p := flipA p hp _ (hx i)
    simp [ψ, hn, OMA.S_mo_53276.flip]
