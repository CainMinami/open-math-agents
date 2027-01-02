import OMAStatements.S_mo_324359_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

open OMA.S_mo_324359_c2

private lemma block_mul {R : Type} [Ring R] (u p A B : R) (h : p * u = 1) :
    block u p A * block u p B = block u p (A * B) := by
  have corner : u * (A - 1) * p * (u * (B - 1) * p) =
      u * (A - 1) * (B - 1) * p := by
    simp only [mul_assoc, ← mul_assoc p u, h, one_mul]
  unfold block
  rw [add_mul, one_mul, mul_add, mul_one, corner]
  noncomm_ring

theorem OMA.solution : type_of% @OMA.S_mo_324359_c2.main := by
  intro R _ _ I _ u p h
  have keep (A : R) (hA : A - 1 ∈ I) : block u p A - 1 ∈ I := by
    rw [block, add_sub_cancel_left]
    exact I.mul_mem_right _ (I.mul_mem_left _ hA)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro A ⟨B, hab, hba⟩
    refine ⟨block u p B, ?_, ?_⟩
    · rw [block_mul u p A B h]
      exact keep _ hab
    · rw [block_mul u p B A h]
      exact keep _ hba
  · intro A
    simp [path]
  · intro t
    simp [path, block]
  · intro A hA t
    have diff : block u p A - A ∈ I := by
      simpa only [sub_sub_sub_cancel_right] using I.sub_mem (keep A hA) hA
    have mem : path u p A t - 1 ∈ I := by
      rw [path, add_sub_right_comm, Algebra.smul_def]
      exact I.add_mem hA (I.mul_mem_left _ diff)
    exact ⟨mem, 1, by rw [mul_one]; exact mem, by rw [one_mul]; exact mem⟩
  intro N tri scale small A B t s ht ht1
  have corner : block u p A - block u p B = u * (A - B) * p := by
    unfold block
    noncomm_ring
  have diff : path u p A t - path u p B s =
      ((1 - t) • (A - B) + t • (block u p A - block u p B)) +
        (t - s) • (block u p B - B) := by
    simp only [path, sub_smul, one_smul, smul_sub]
    abel
  rw [diff, corner]
  apply le_trans (tri _ _)
  rw [scale (t - s)]
  apply add_le_add_left
  apply le_trans (tri _ _)
  rw [scale, scale, abs_of_nonneg ht, abs_of_nonneg (sub_nonneg.mpr ht1)]
  nlinarith [mul_le_mul_of_nonneg_left (small (A-B)) ht]
