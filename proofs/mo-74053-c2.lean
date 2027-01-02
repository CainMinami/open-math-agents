import OMAStatements.S_mo_74053_c2
import Mathlib

-- Problem: mo-74053-c2: symmetric, definite, triangle iff cocycle
-- Upstream: statements/mo-74053-c2.lean (declaration OMA.S_mo_74053_c2.main)
-- Credit: @taka12167
theorem OMA.solution : type_of% @OMA.S_mo_74053_c2.main := by
  intro X V _ _ _ P hid hinv
  have swap : ∀ (x y : X) (a b : V), ‖a - P x y b‖ = ‖b - P y x a‖ := by
    intro x y a b
    rw [← (P y x).norm_map (a - P x y b), map_sub, hinv, norm_sub_rev]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, a⟩ ⟨y, b⟩
    simp only [OMA.S_mo_74053_c2.D]
    rw [dist_comm, swap]
  · rintro ⟨x, a⟩ ⟨y, b⟩
    simp only [OMA.S_mo_74053_c2.D, Prod.mk.injEq]
    constructor
    · intro h
      have h1 := dist_nonneg (x := x) (y := y)
      have h2 := norm_nonneg (a - P x y b)
      have hd : dist x y = 0 := by linarith
      have hn : ‖a - P x y b‖ = 0 := by linarith
      rw [dist_eq_zero] at hd
      subst hd
      rw [norm_eq_zero, sub_eq_zero, hid] at hn
      exact ⟨rfl, hn⟩
    · rintro ⟨rfl, rfl⟩
      simp [hid]
  · constructor
    · intro htri x y z v
      by_contra hne
      have hpos : 0 < ‖P x y (P y z v) - P x z v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      set K := dist x y + dist y z
      set t : ℝ := (K + 1) / ‖P x y (P y z v) - P x z v‖
      have ht : 0 < t := by positivity
      have h := htri (x, t • P x y (P y z v)) (y, t • P y z v) (z, t • v)
      simp only [OMA.S_mo_74053_c2.D, map_smul, sub_self, norm_zero, add_zero] at h
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at h
      have : t * ‖P x y (P y z v) - P x z v‖ = K + 1 := by
        simp only [t]; field_simp
      have hxz := dist_nonneg (x := x) (y := z)
      linarith
    · intro hco p q r
      obtain ⟨x, a⟩ := p
      obtain ⟨y, b⟩ := q
      obtain ⟨z, c⟩ := r
      simp only [OMA.S_mo_74053_c2.D]
      have e : ‖a - P x z c‖ ≤ ‖a - P x y b‖ + ‖b - P y z c‖ := by
        rw [← hco x y z c]
        calc ‖a - P x y (P y z c)‖ = ‖(a - P x y b) + (P x y b - P x y (P y z c))‖ := by
              congr 1; abel
          _ ≤ ‖a - P x y b‖ + ‖P x y b - P x y (P y z c)‖ := norm_add_le _ _
          _ = ‖a - P x y b‖ + ‖b - P y z c‖ := by
              rw [← map_sub, (P x y).norm_map]
      have := dist_triangle x y z
      linarith
