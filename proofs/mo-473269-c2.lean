import OMAStatements.S_mo_473269_c2

open OMA.S_mo_473269_c2
open scoped ContDiff

namespace FourCorners

def corner (i : ℕ) (a b : Set.Icc (0 : ℝ) 1) : Cube (i + 2) :=
  fun j => if j = 0 then a else b

def target (i : ℕ) (x : Fin (i + 2) → ℝ) : ℝ :=
  x 0 * ∑ j : Fin (i + 1), x j.succ

theorem smooth (i : ℕ) : ContDiff ℝ ∞ (target i) := by
  unfold target
  fun_prop

theorem rectangle (i G : ℕ) (u : CM (i + 2)) (hu : Net G [] (inputs (i + 2)) u)
    (a b : Set.Icc (0 : ℝ) 1) :
    u (corner i a a) + u (corner i b b) =
      u (corner i a b) + u (corner i b a) := by
  cases hu with
  | output v p hp =>
    simp only [ContinuousMap.sum_apply, ContinuousMap.comp_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = 0 <;> simp [inputs, corner, hj, add_comm]

theorem lower (i G : ℕ) (u : CM (i + 2)) (hu : Net G [] (inputs (i + 2)) u) :
    (1 : ℝ) / 8 < dist (restrictMap (target i) (smooth i).continuous) u := by
  let a : Set.Icc (0 : ℝ) 1 := ⟨0, by simp⟩
  let b : Set.Icc (0 : ℝ) 1 := ⟨1, by simp⟩
  by_contra! h
  have bound (x : Cube (i + 2)) :
      |target i (fun j => x j) - u x| ≤ 1 / 8 := by
    rw [← Real.dist_eq]
    change dist ((restrictMap (target i) (smooth i).continuous) x) (u x) ≤ 1 / 8
    exact le_trans (ContinuousMap.dist_apply_le_dist x) h
  have h₁ := (abs_le.mp (bound (corner i a a))).2
  have h₂ := (abs_le.mp (bound (corner i b b))).2
  have h₃ := (abs_le.mp (bound (corner i a b))).1
  have h₄ := (abs_le.mp (bound (corner i b a))).1
  have eq := rectangle i G u hu a b
  simp [target, corner, a, b] at h₁ h₂ h₃ h₄ eq
  linarith [Nat.cast_nonneg (α := ℝ) i]

end FourCorners

open FourCorners

theorem OMA.solution : type_of% @OMA.S_mo_473269_c2.main := by
  refine ⟨[], by simp, fun i => i + 2, fun _ _ h => Nat.add_lt_add_right h 2,
    target, smooth, fun n => -((n : ℝ) + 1)⁻¹, ?_, 1 / 8, by norm_num, ?_⟩
  · intro m n h
    apply neg_lt_neg
    simpa only [one_div] using one_div_lt_one_div_of_lt (by positivity : 0 < (m : ℝ) + 1)
      (by exact_mod_cast Nat.add_lt_add_right h 1 : (m : ℝ) + 1 < (n : ℝ) + 1)
  · intro i G hG u hu
    have hpow : (G : ℝ) ^ (-(((i + 2 : ℕ) : ℝ) + 1)⁻¹) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hG : (1 : ℝ) ≤ G)
        (neg_nonpos.mpr (by positivity))
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by norm_num) hpow) (lower i G u hu)
