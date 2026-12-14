import OMAStatements.S_arxiv_2303_00201

/-!
# Reconstruction from distances to one oriented edge

Normalize the first two vertices to zero and one. The turn conditions
place both other vertices in the upper half-plane. Two radii then
determine each vertex without a reflection ambiguity. In particular,
the distance between the last two bodies need not enter the rigidity input.
-/

namespace OMA.R_arxiv_2303_00201_R1

open OMA.S_arxiv_2303_00201

/-- Existence for each ordered positive mass vector. -/
def H1 : Prop :=
  ∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) →
    ∃ q, IsCentralConfiguration m q ∧ ConvexInOrder q

/-- Rigidity of the four lengths relative to the first edge. -/
def H2 : Prop :=
  ∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) →
    ∀ q r, IsCentralConfiguration m q → ConvexInOrder q →
      IsCentralConfiguration m r → ConvexInOrder r →
      ∀ i j : Fin 4, 2 ≤ i → j < 2 →
        ‖q i - q j‖ / ‖q 1 - q 0‖ = ‖r i - r j‖ / ‖r 1 - r 0‖

lemma upper (q : Fin 4 → ℂ) (h : ConvexInOrder q) (i : Fin 4) (hi : 2 ≤ i) :
    0 ≤ ((q i - q 0) / (q 1 - q 0)).im := by
  have turn : 0 < cross (q 1 - q 0) (q i - q 0) := by
    fin_cases i
    · contradiction
    · contradiction
    · exact h 0
    · have last : 0 < cross (q 0 - q 3) (q 1 - q 3) := h 3
      change 0 < cross (q 1 - q 0) (q 3 - q 0)
      simp only [cross, Complex.sub_re, Complex.sub_im] at last ⊢
      linarith
  rw [Complex.div_im, ← sub_div]
  exact div_nonneg (by unfold cross at turn; linarith) (Complex.normSq_nonneg _)

lemma twoRadii {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im)
    (e : ‖z‖ = ‖w‖) (f : ‖z - 1‖ = ‖w - 1‖) : z = w := by
  have h := congrArg (fun t : ℝ => t ^ 2) e
  have k := congrArg (fun t : ℝ => t ^ 2) f
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero] at h k
  have hre : z.re = w.re := by linarith
  rw [hre] at h
  exact Complex.ext hre ((sq_eq_sq₀ hz hw).mp (by linarith))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2303_00201.main := by
  intro existsConfig rigid m hm
  obtain ⟨q, hq, cq⟩ := existsConfig m hm
  refine ⟨q, hq, cq, ?_⟩
  intro r hr cr
  have dq : q 1 - q 0 ≠ 0 := sub_ne_zero.mpr (hq.1.ne (by decide))
  have dr : r 1 - r 0 ≠ 0 := sub_ne_zero.mpr (hr.1.ne (by decide))
  let a := (r 1 - r 0) / (q 1 - q 0)
  refine ⟨a, r 0 - a * q 0, div_ne_zero dr dq, fun i => ?_⟩
  have eq : (q i - q 0) / (q 1 - q 0) = (r i - r 0) / (r 1 - r 0) := by
    by_cases hi : 2 ≤ i
    · have radii := rigid m hm q r hq cq hr cr i
      apply twoRadii (upper q cq i hi) (upper r cr i hi)
      · rw [norm_div, norm_div]
        exact radii 0 hi (by decide)
      · rw [div_sub_one dq, div_sub_one dr, sub_sub_sub_cancel_right,
          sub_sub_sub_cancel_right, norm_div, norm_div]
        exact radii 1 hi (by decide)
    · have small : i = 0 ∨ i = 1 := by omega
      rcases small with rfl | rfl <;> simp [dq, dr]
  have e := (div_eq_div_iff dq dr).mp eq
  unfold a
  field_simp
  linear_combination -e

end OMA.R_arxiv_2303_00201_R1
