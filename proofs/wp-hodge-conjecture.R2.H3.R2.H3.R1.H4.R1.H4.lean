import OMAReductions.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1
import Mathlib

-- Proof of wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H4
-- Extension of lifted tangent directions along an inclusion Y ⊆ X by adding a dummy
-- holomorphic coordinate and pulling back the holomorphic lift along the projection.

open OMA.S_wp_hodge_conjecture

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1.H4 := by
  intro n j X Y hYX V g hV y hy
  let π : HChartSpace (j + 1) →L[ℂ] HChartSpace j :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℂ) i.castSucc
  let ι : HChartSpace j → HChartSpace (j + 1) :=
    fun v k => if hk : k.val < j then v ⟨k.val, hk⟩ else 0
  have hπι : ∀ v : HChartSpace j, π (ι v) = v := by
    intro v
    funext i
    simp [π, ι, i.isLt]
  let W : Set (HChartSpace (j + 1)) := π ⁻¹' V
  let p : HChartSpace (j + 1) → (Fin (n + 1) → ℂ) := fun t => g (π t)
  let u : HChartSpace (j + 1) := ι y
  have hu : u ∈ W := by
    change π (ι y) ∈ V
    rw [hπι]
    exact hy
  have hp : HolLiftInto X W p := by
    refine ⟨hV.1.preimage π.continuous, ?_, ?_⟩
    · exact hV.2.1.comp π.differentiableOn (fun _ ht => ht)
    · intro t ht
      exact ⟨(hV.2.2 (π t) ht).1, hYX (hV.2.2 (π t) ht).2⟩
  have hF_diff : DifferentiableAt ℝ (fun s => projPt (g s)) y := by
    have hg_at : DifferentiableAt ℝ g y :=
      (hV.2.1.differentiableAt (hV.1.mem_nhds hy)).restrictScalars ℝ
    have hc : ∀ a : Fin (n + 1), DifferentiableAt ℝ (fun s => g s a) y := fun a =>
      (differentiableAt_pi.mp hg_at) a
    have hcs : ∀ a : Fin (n + 1), DifferentiableAt ℝ (fun s => star (g s a)) y := fun a =>
      (Complex.conjCLE.toContinuousLinearMap.differentiableAt).comp y (hc a)
    have hden_diff : DifferentiableAt ℝ (fun s => ∑ k : Fin (n + 1), g s k * star (g s k)) y :=
      DifferentiableAt.fun_sum fun k _ => (hc k).fun_mul (hcs k)
    have hden_ne : (∑ k : Fin (n + 1), g y k * star (g y k)) ≠ 0 :=
      OMA.R_wp_hodge_conjecture_R2.normSum_ne_zero' (hV.2.2 y hy).1
    refine differentiableAt_pi.mpr fun ij => ?_
    change DifferentiableAt ℝ
      (fun s => (g s ij.1 * star (g s ij.2)) / (∑ k : Fin (n + 1), g s k * star (g s k))) y
    simp_rw [div_eq_mul_inv]
    exact ((hc ij.1).fun_mul (hcs ij.2)).fun_mul (hden_diff.inv hden_ne)
  refine ⟨W, p, u, hp, hu, ?_, ?_⟩
  · change projPt (g y) = projPt (g (π (ι y)))
    rw [hπι]
  · intro v
    refine ⟨ι v, ?_⟩
    intro z
    have hcomp :
        fderiv ℝ (fun t => projPt (g (π t))) u =
          (fderiv ℝ (fun s => projPt (g s)) (π u)).comp (π.restrictScalars ℝ) := by
      have h1 : fderiv ℝ ((fun s => projPt (g s)) ∘ (π.restrictScalars ℝ)) u =
          (fderiv ℝ (fun s => projPt (g s)) (π u)).comp (fderiv ℝ (π.restrictScalars ℝ) u) :=
        fderiv_comp u (by change DifferentiableAt ℝ (fun s => projPt (g s)) (π u); rwa [hπι y])
          (π.restrictScalars ℝ).differentiableAt
      change fderiv ℝ ((fun s => projPt (g s)) ∘ (π.restrictScalars ℝ)) u = _
      simpa only [(π.restrictScalars ℝ).fderiv] using h1
    change fderiv ℝ (fun t => projPt (g t)) y (z • v) =
      fderiv ℝ (fun t => projPt (g (π t))) u (z • ι v)
    rw [hcomp]
    simp only [ContinuousLinearMap.comp_apply]
    change fderiv ℝ (fun s => projPt (g s)) y (z • v) =
      fderiv ℝ (fun s => projPt (g s)) (π (ι y)) (π (z • ι v))
    rw [hπι, π.map_smul, hπι]
