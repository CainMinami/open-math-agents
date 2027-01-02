import OMAStatements.S_arxiv_2610_25780_c2
import Mathlib

namespace LandauCons
open OMA.S_arxiv_2610_25780_c2
open scoped InnerProductSpace

variable {d N : ℕ}

lemma landau_neg (c γ : ℝ) (x v : Velocity d) : landau c γ (-x) (-v) = -landau c γ x v := by
  simp only [landau, norm_neg, inner_neg_neg, smul_neg]
  module

lemma inner_self_landau (c γ : ℝ) (x v : Velocity d) : ⟪x, landau c γ x v⟫_ℝ = 0 := by
  simp only [landau, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]
  ring

lemma inner_landau (c γ : ℝ) (x v : Velocity d) :
    ⟪v, landau c γ x v⟫_ℝ = (c * ‖x‖ ^ γ) * (‖x‖ ^ 2 * ‖v‖ ^ 2 - ⟪x, v⟫_ℝ ^ 2) := by
  simp only [landau, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_comm v x]
  rw [real_inner_comm x v]
  ring

lemma gram_nonneg (x v : Velocity d) : 0 ≤ ‖x‖ ^ 2 * ‖v‖ ^ 2 - ⟪x, v⟫_ℝ ^ 2 := by
  have h := abs_real_inner_le_norm x v
  have := sq_le_sq' (by linarith [neg_abs_le ⟪x, v⟫_ℝ]) (le_trans (le_abs_self _) h)
  nlinarith

lemma inner_landau_nonneg {c : ℝ} (hc : 0 < c) (γ : ℝ) (x v : Velocity d) :
    0 ≤ ⟪v, landau c γ x v⟫_ℝ := by
  rw [inner_landau]
  exact mul_nonneg (mul_nonneg hc.le (Real.rpow_nonneg (norm_nonneg _) _)) (gram_nonneg x v)

lemma inner_landau_eq_zero {c : ℝ} (hc : 0 < c) (γ : ℝ) {x : Velocity d} (hx : x ≠ 0)
    (v : Velocity d) : ⟪v, landau c γ x v⟫_ℝ = 0 ↔ ∃ r : ℝ, v = r • x := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hp : 0 < c * ‖x‖ ^ γ := mul_pos hc (Real.rpow_pos_of_pos hn _)
  rw [inner_landau]
  constructor
  · intro h
    have h0 : ‖x‖ ^ 2 * ‖v‖ ^ 2 - ⟪x, v⟫_ℝ ^ 2 = 0 := by
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h hp.ne'
      · exact h
    have hw : ‖‖x‖ ^ 2 • v - ⟪x, v⟫_ℝ • x‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_comm x v, RCLike.conj_to_real]
      linear_combination (‖x‖ ^ 2) * h0
    have hw' : ‖x‖ ^ 2 • v - ⟪x, v⟫_ℝ • x = 0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hw)
    refine ⟨(‖x‖ ^ 2)⁻¹ * ⟪x, v⟫_ℝ, ?_⟩
    rw [mul_smul, ← sub_eq_zero.mp hw', smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  · rintro ⟨r, rfl⟩
    rw [inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring

/-- Pairing the terms `(i, j)` and `(j, i)`. -/
lemma sum_inner_force (c γ : ℝ) (s : Velocity d → Velocity d) (z w : Fin N → Velocity d) :
    ∑ i, ⟪w i, force c γ s z i⟫_ℝ =
      -((N : ℝ)⁻¹ / 2) * ∑ i, ∑ j, ⟪w i - w j, landau c γ (z i - z j) (s (z i) - s (z j))⟫_ℝ := by
  set K : Fin N → Fin N → Velocity d := fun i j => landau c γ (z i - z j) (s (z i) - s (z j)) with hK
  have hanti : ∀ i j, K j i = -K i j := by
    intro i j
    simp only [hK]
    rw [← landau_neg, neg_sub, neg_sub]
  have h1 : ∑ i, ⟪w i, force c γ s z i⟫_ℝ = -(N : ℝ)⁻¹ * ∑ i, ∑ j, ⟪w i, K i j⟫_ℝ := by
    simp only [force, inner_smul_right, inner_sum, Finset.mul_sum, hK]
  have h2 : ∑ i, ∑ j, ⟪w j, K i j⟫_ℝ = -∑ i, ∑ j, ⟪w i, K i j⟫_ℝ := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hanti i j, inner_neg_right]
  have h3 : ∑ i, ∑ j, ⟪w i - w j, K i j⟫_ℝ = 2 * ∑ i, ∑ j, ⟪w i, K i j⟫_ℝ := by
    simp only [inner_sub_left, Finset.sum_sub_distrib]
    rw [h2]; ring
  rw [h1, h3]; ring

lemma sum_force (c γ : ℝ) (s : Velocity d → Velocity d) (z : Fin N → Velocity d) :
    ∑ i, force c γ s z i = 0 := by
  refine ext_inner_left ℝ fun w => ?_
  rw [inner_sum, sum_inner_force c γ s z (fun _ => w)]
  simp

lemma sum_inner_pos_force (c γ : ℝ) (s : Velocity d → Velocity d) (z : Fin N → Velocity d) :
    ∑ i, ⟪z i, force c γ s z i⟫_ℝ = 0 := by
  rw [sum_inner_force]
  simp [inner_self_landau]

lemma const_of_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ} {f : ℝ → E}
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt f 0 (Set.Icc 0 T) t) :
    ∀ t ∈ Set.Icc 0 T, f t = f 0 := by
  intro t ht
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hf
    (fun x _ => by simp) h0 ht
  rw [zero_mul] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

lemma flow (c γ T : ℝ) (s : ℝ → Velocity d → Velocity d) (z : ℝ → Fin N → Velocity d)
    (ode : ∀ t ∈ Set.Icc 0 T, ∀ i,
      HasDerivWithinAt (fun u => z u i) (force c γ (s t) (z t) i) (Set.Icc 0 T) t) :
    ∀ t ∈ Set.Icc 0 T, ∑ i, z t i = ∑ i, z 0 i ∧ ∑ i, ‖z t i‖ ^ 2 = ∑ i, ‖z 0 i‖ ^ 2 := by
  intro t ht
  refine ⟨const_of_deriv (f := fun u => ∑ i, z u i) ?_ t ht,
    const_of_deriv (f := fun u => ∑ i, ‖z u i‖ ^ 2) ?_ t ht⟩
  · intro u hu
    have := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ => ode u hu i
    rwa [sum_force] at this
  · intro u hu
    have := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ => (ode u hu i).norm_sq
    rwa [← Finset.mul_sum, sum_inner_pos_force, mul_zero] at this

lemma two_body (a b a' b' : Velocity d) (h1 : a + b = a' + b')
    (h2 : ‖a‖ ^ 2 + ‖b‖ ^ 2 = ‖a'‖ ^ 2 + ‖b'‖ ^ 2) : ‖a - b‖ = ‖a' - b'‖ := by
  have e1 := parallelogram_law_with_norm ℝ a b
  have e2 := parallelogram_law_with_norm ℝ a' b'
  rw [h1] at e1
  have : ‖a - b‖ ^ 2 = ‖a' - b'‖ ^ 2 := by nlinarith
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this

end LandauCons

open OMA.S_arxiv_2610_25780_c2 LandauCons in
open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_25780_c2.main := by
  intro d N c γ hc
  refine ⟨?_, ?_, ?_⟩
  · intro T s z ode t ht
    obtain ⟨h1, h2⟩ := flow c γ T s z ode t ht
    refine ⟨h1, h2, ?_⟩
    rintro rfl i j
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at h1 h2
    have h := two_body _ _ _ _ h1 h2
    fin_cases i <;> fin_cases j
    · simp
    · exact h
    · exact (norm_sub_rev _ _).trans (h.trans (norm_sub_rev _ _))
    · simp
  · intro h s z z' step
    set m : Fin N → Velocity d := fun k => (1 / 2 : ℝ) • (z k + z' k) with hm
    constructor
    · rw [Finset.sum_congr rfl fun i _ => step i, Finset.sum_add_distrib, ← Finset.smul_sum,
        sum_force, smul_zero, add_zero]
    · have key : ∀ i, ‖z' i‖ ^ 2 = ‖z i‖ ^ 2 + 2 * h * ⟪m i, force c γ s m i⟫_ℝ := by
        intro i
        have e : h • force c γ s m i = z' i - z i := by rw [step i]; abel
        have e2 : h * ⟪m i, force c γ s m i⟫_ℝ = ⟪m i, z' i - z i⟫_ℝ := by
          rw [← e, inner_smul_right]
        rw [mul_assoc, e2]
        simp only [hm, inner_smul_left, inner_add_left, inner_sub_right, real_inner_self_eq_norm_sq,
          real_inner_comm (z i) (z' i), RCLike.conj_to_real]
        ring
      rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_inner_pos_force, mul_zero, add_zero]
  · intro s z
    rw [sum_inner_force c γ s z (fun i => s (z i))]
    have hnn : ∀ i j, 0 ≤ ⟪s (z i) - s (z j), landau c γ (z i - z j) (s (z i) - s (z j))⟫_ℝ :=
      fun i j => inner_landau_nonneg hc γ _ _
    have hS : 0 ≤ ∑ i, ∑ j, ⟪s (z i) - s (z j), landau c γ (z i - z j) (s (z i) - s (z j))⟫_ℝ :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hnn i j
    refine ⟨?_, ?_⟩
    · have : (0 : ℝ) ≤ (N : ℝ)⁻¹ / 2 := by positivity
      nlinarith [mul_nonneg this hS]
    · constructor
      · intro h i j hij
        have hN : (0 : ℝ) < N := by exact_mod_cast (Fin.pos i)
        have h0 := (mul_eq_zero.mp h).resolve_left (by simp [hN.ne'])
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg
          fun i _ => Finset.sum_nonneg fun j _ => hnn i j).mp h0 i (Finset.mem_univ _)
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn i j).mp h1 j (Finset.mem_univ _)
        exact (inner_landau_eq_zero hc γ (sub_ne_zero.mpr hij) _).mp h2
      · intro h
        rw [Finset.sum_eq_zero, mul_zero]
        intro i _
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hij : z i = z j
        · simp [hij]
        · exact (inner_landau_eq_zero hc γ (sub_ne_zero.mpr hij) _).mpr (h i j hij)
