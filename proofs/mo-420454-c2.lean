import OMAStatements.S_mo_420454_c2
import Mathlib

namespace Y6_420454
open OMA.S_mo_420454_c2 Filter Topology

lemma cont_radius : Continuous radius := by unfold radius; fun_prop

lemma forw (G : ℝ → ℝ) (hG : Continuous G) (T : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (hT : ContinuousOn T {x | 1 < radius x})
    (h : ∀ x, 1 < radius x →
      ∑ i, ∑ j, radial x i * T x i j * azimuthal x j = sinTheta x * G (cosTheta x) / radius x ^ 2)
    (z : ℝ) (hz : z ^ 2 = 4) : G (z / 2) = 0 := by
  let p : ℝ → (Fin 3 → ℝ) := fun s => ![s, 0, z]
  have hp : Continuous p := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [p] <;> fun_prop
  have hr : ∀ s, radius (p s) = Real.sqrt (s ^ 2 + 4) := fun s => by simp [radius, p, hz]
  have hr2 : ∀ s, 2 ≤ radius (p s) := fun s => by
    rw [hr]; apply Real.le_sqrt_of_sq_le; nlinarith [sq_nonneg s]
  have hr0 : radius (p 0) = 2 := by
    rw [hr, show (0:ℝ) ^ 2 + 4 = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  let A : ℝ → ℝ := fun s => ∑ i, radial (p s) i * T (p s) i 1
  let B : ℝ → ℝ := fun s => G (cosTheta (p s)) / radius (p s) ^ 3
  have hrc : Continuous fun s => radius (p s) := cont_radius.comp hp
  have hTc : Continuous fun s => T (p s) :=
    hT.comp_continuous hp fun s => by have := hr2 s; simp only [Set.mem_setOf_eq]; linarith
  have hne : ∀ s, radius (p s) ≠ 0 := fun s => by have := hr2 s; positivity
  have hA : Continuous A := by
    refine continuous_finset_sum _ fun i _ => ?_
    exact (((continuous_apply i).comp hp).div hrc hne).mul (hTc.matrix_elem i 1)
  have hB : Continuous B := by
    refine Continuous.div (hG.comp ?_) (hrc.pow 3) fun s => pow_ne_zero _ (hne s)
    exact ((continuous_apply 2).comp hp).div hrc hne
  have key : ∀ s, s * A s = |s| * B s := fun s => by
    have e := h (p s) (by have := hr2 s; linarith)
    have e1 : sinTheta (p s) = |s| / radius (p s) := by
      simp [sinTheta, p, Real.sqrt_sq_eq_abs]
    have e2 : ∑ i, ∑ j, radial (p s) i * T (p s) i j * azimuthal (p s) j = s * A s := by
      simp only [A, Fin.sum_univ_three, azimuthal, p]
      simp; ring
    rw [e2, e1] at e
    rw [e]; simp only [B]
    have := hne s
    field_simp
  have hpos : A 0 = B 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[>] (0:ℝ)) (hA.continuousAt.mono_left nhdsWithin_le_nhds)
      (hB.continuousAt.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs : 0 < s := hs
    have := key s
    rw [abs_of_pos hs] at this
    exact mul_left_cancel₀ hs.ne' this
  have hneg : A 0 = - B 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[<] (0:ℝ)) (hA.continuousAt.mono_left nhdsWithin_le_nhds)
      (hB.neg.continuousAt.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs : s < 0 := hs
    have := key s
    rw [abs_of_neg hs] at this
    exact mul_left_cancel₀ hs.ne (by rw [this, Pi.neg_apply]; ring)
  have hB0 : B 0 = 0 := by linarith
  have : cosTheta (p 0) = z / 2 := by simp [cosTheta, hr0]; simp [p]
  simp only [B, this, hr0] at hB0
  simpa using hB0

noncomputable def H (G : ℝ → ℝ) (j : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  azimuthal x j / Real.sqrt (x 0 ^ 2 + x 1 ^ 2) * G (cosTheta x)

lemma az_le (x : Fin 3 → ℝ) (j : Fin 3) : |azimuthal x j / Real.sqrt (x 0 ^ 2 + x 1 ^ 2)| ≤ 1 := by
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine div_le_one_of_le₀ ?_ (Real.sqrt_nonneg _)
  apply Real.abs_le_sqrt
  fin_cases j <;> simp [azimuthal] <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

lemma contH (G : ℝ → ℝ) (hG : Continuous G) (h1 : G 1 = 0) (h2 : G (-1) = 0) (j : Fin 3)
    (x : Fin 3 → ℝ) (hx : 1 < radius x) : ContinuousAt (H G j) x := by
  have hr : radius x ≠ 0 := by positivity
  have hc : ContinuousAt (fun y => G (cosTheta y)) x :=
    hG.continuousAt.comp ((continuous_apply 2).continuousAt.div cont_radius.continuousAt hr)
  by_cases h0 : Real.sqrt (x 0 ^ 2 + x 1 ^ 2) = 0
  · have hs : x 0 ^ 2 + x 1 ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).1 h0
    have hrz : radius x = |x 2| := by
      rw [radius, hs, zero_add, Real.sqrt_sq_eq_abs]
    have hz : G (cosTheta x) = 0 := by
      rw [cosTheta, hrz]
      have hx2 : x 2 ≠ 0 := fun h => hr (by rw [hrz, h, abs_zero])
      rcases abs_choice (x 2) with h | h <;> rw [h]
      · rw [div_self hx2, h1]
      · rw [div_neg, div_self hx2, h2]
    have hv : H G j x = 0 := by simp [H, hz]
    rw [ContinuousAt, hv]
    have hc' := hc.abs
    rw [ContinuousAt, hz, abs_zero] at hc'
    refine squeeze_zero_norm (fun y => ?_) hc'
    rw [H, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (az_le y j)
  · refine ContinuousAt.mul (ContinuousAt.div ?_ (by fun_prop) h0) hc
    have : Continuous fun y : Fin 3 → ℝ => azimuthal y j := by
      fin_cases j <;> simp [azimuthal] <;> fun_prop
    exact this.continuousAt

lemma back (G : ℝ → ℝ) (hG : Continuous G) (h1 : G 1 = 0) (h2 : G (-1) = 0) :
    ∃ T : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ,
        ContinuousOn T {x | 1 < radius x} ∧ (∀ x, (T x).IsSymm) ∧
        ∀ x, 1 < radius x →
          ∑ i, ∑ j, radial x i * T x i j * azimuthal x j = sinTheta x * G (cosTheta x) / radius x ^ 2 := by
  refine ⟨fun x i j => (x i * H G j x + x j * H G i x) / radius x ^ 4, ?_, ?_, ?_⟩
  · intro x hx
    have hr : radius x ≠ 0 := by have : 1 < radius x := hx; positivity
    refine ContinuousAt.continuousWithinAt ?_
    refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
    exact (((continuous_apply i).continuousAt.mul (contH G hG h1 h2 j x hx)).add
      ((continuous_apply j).continuousAt.mul (contH G hG h1 h2 i x hx))).div
        (cont_radius.continuousAt.pow 4) (pow_ne_zero _ hr)
  · intro x
    ext i j
    change (x j * H G i x + x i * H G j x) / radius x ^ 4 = (x i * H G j x + x j * H G i x) / radius x ^ 4
    rw [add_comm]
  · intro x hx
    have hr : radius x ≠ 0 := by positivity
    have hsq : x 2 ^ 2 = radius x ^ 2 - Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
      rw [radius, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    have hs2 : x 1 ^ 2 = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ^ 2 - x 0 ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; ring
    by_cases h0 : Real.sqrt (x 0 ^ 2 + x 1 ^ 2) = 0
    · have hs : x 0 ^ 2 + x 1 ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).1 h0
      have a0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have a1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      simp [Fin.sum_univ_three, azimuthal, sinTheta, a0, a1]
    · simp only [Fin.sum_univ_three, H, radial, sinTheta]
      generalize Real.sqrt (x 0 ^ 2 + x 1 ^ 2) = ρ at *
      generalize radius x = r at *
      generalize G (cosTheta x) = g at *
      simp [azimuthal]
      field_simp
      generalize x 0 = a at *
      generalize x 1 = b at *
      generalize x 2 = c at *
      have e1 : b ^ 2 = ρ ^ 2 - a ^ 2 := hs2
      have e2 : c ^ 2 = r ^ 2 - ρ ^ 2 := hsq
      have : (b^2 + a^2) * (a^2 + b^2 + c^2) = r ^ 2 * ρ ^ 2 := by rw [e1, e2]; ring
      linear_combination g * this

end Y6_420454

theorem OMA.solution : type_of% @OMA.S_mo_420454_c2.main := fun G hG =>
  ⟨fun ⟨T, hT, _, h⟩ => ⟨by simpa using Y6_420454.forw G hG T hT h 2 (by norm_num),
      by simpa [neg_div] using Y6_420454.forw G hG T hT h (-2) (by norm_num)⟩,
    fun h => Y6_420454.back G hG h.1 h.2⟩
