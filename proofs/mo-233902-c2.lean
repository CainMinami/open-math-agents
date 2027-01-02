import OMAStatements.S_mo_233902_c2
import Mathlib

namespace W10_mo233902

open OMA.S_mo_233902_c2

/-- Moving `t` down to `b` saves `(t - b)` on each point of `S` (all `≤ b`) and loses at most
`(t - b)` on the others. -/
theorem move_down {n : ℕ} (x w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (S : Finset (Fin n)) (b t : ℝ)
    (hS : ∀ i ∈ S, x i ≤ b) (hbt : b ≤ t) :
    cost x w b ≤ cost x w t - (t - b) * (2 * ∑ i ∈ S, w i - ∑ i, w i) := by
  unfold cost
  have key : ∀ i, w i * |b - x i| ≤ w i * |t - x i| - (t - b) * (2 * (if i ∈ S then w i else 0) - w i) := by
    intro i
    by_cases hi : i ∈ S
    · rw [if_pos hi]
      have h1 := hS i hi
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      nlinarith
    · rw [if_neg hi]
      have : |b - x i| ≤ |t - x i| + (t - b) := by
        calc |b - x i| = |(t - x i) - (t - b)| := by ring_nf
          _ ≤ |t - x i| + |t - b| := abs_sub _ _
          _ = |t - x i| + (t - b) := by rw [abs_of_nonneg (show (0:ℝ) ≤ t - b by linarith)]
      nlinarith [hw i]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => key i)
  have e : ∑ i ∈ S, w i = ∑ i, (if i ∈ S then w i else 0) := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [e]
  calc ∑ i, w i * |b - x i| ≤ ∑ i, (w i * |t - x i| - (t - b) * (2 * (if i ∈ S then w i else 0) - w i)) := hsum
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem move_up {n : ℕ} (x w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (S : Finset (Fin n)) (a t : ℝ)
    (hS : ∀ i ∈ S, a ≤ x i) (hat : t ≤ a) :
    cost x w a ≤ cost x w t - (a - t) * (2 * ∑ i ∈ S, w i - ∑ i, w i) := by
  have h := move_down (fun i => -x i) w hw S (-a) (-t) (fun i hi => by simp [hS i hi]) (by linarith)
  have e : ∀ s, cost (fun i => -x i) w (-s) = cost x w s := by
    intro s; unfold cost
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [show -s - -x i = -(s - x i) by ring, abs_neg]
  rw [e, e] at h
  linarith

end W10_mo233902

open OMA.S_mo_233902_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_233902_c2.main := by
  intro n x w hw
  have hW : 0 ≤ ∑ i, w i := Finset.sum_nonneg (fun i _ => hw i)
  refine ⟨?_, ?_⟩
  · set B := ∑ i, |x i| with hB
    have hxB : ∀ i, -B ≤ x i ∧ x i ≤ B := by
      intro i
      have : |x i| ≤ B := Finset.single_le_sum (f := fun i => |x i|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      exact ⟨by linarith [neg_abs_le (x i)], by linarith [le_abs_self (x i)]⟩
    have hB0 : -B ≤ B := by
      have : 0 ≤ B := Finset.sum_nonneg (fun i _ => abs_nonneg _)
      linarith
    have hc : Continuous (cost x w) := by
      unfold cost; fun_prop
    obtain ⟨m, hm, hmin⟩ := (isCompact_Icc (a := -B) (b := B)).exists_isMinOn
      (Set.nonempty_Icc.mpr hB0) hc.continuousOn
    refine ⟨m, fun t => ?_⟩
    by_cases h1 : B < t
    · have h := W10_mo233902.move_down x w hw Finset.univ B t
        (fun i _ => (hxB i).2) h1.le
      have hm' := hmin (Set.mem_Icc.mpr ⟨hB0, le_refl B⟩)
      simp only [Set.mem_setOf_eq] at hm'
      have : 0 ≤ (t - B) * (2 * ∑ i ∈ Finset.univ, w i - ∑ i, w i) := by
        apply mul_nonneg (by linarith); linarith
      linarith
    by_cases h2 : t < -B
    · have h := W10_mo233902.move_up x w hw Finset.univ (-B) t
        (fun i _ => (hxB i).1) h2.le
      have hm' := hmin (Set.mem_Icc.mpr ⟨le_refl (-B), hB0⟩)
      simp only [Set.mem_setOf_eq] at hm'
      have : 0 ≤ (-B - t) * (2 * ∑ i ∈ Finset.univ, w i - ∑ i, w i) := by
        apply mul_nonneg (by linarith); linarith
      linarith
    · have := hmin (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩)
      simpa using this
  · intro S a b hS hmass m hm
    constructor
    · by_contra hlt
      push Not at hlt
      have h := W10_mo233902.move_up x w hw S a m (fun i hi => (hS i hi).1) hlt.le
      have := hm a
      have : 0 < (a - m) * (2 * ∑ i ∈ S, w i - ∑ i, w i) :=
        mul_pos (by linarith) (by linarith)
      linarith
    · by_contra hlt
      push Not at hlt
      have h := W10_mo233902.move_down x w hw S b m (fun i hi => (hS i hi).2) hlt.le
      have := hm b
      have : 0 < (m - b) * (2 * ∑ i ∈ S, w i - ∑ i, w i) :=
        mul_pos (by linarith) (by linarith)
      linarith
