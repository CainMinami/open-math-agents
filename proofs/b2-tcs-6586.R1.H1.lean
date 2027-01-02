import OMAReductions.R_b2_tcs_6586_R1
import Mathlib

open OMA.S_b2_tcs_6586 in
theorem OMA.solution : OMA.R_b2_tcs_6586_R1.H1 := by
  refine ⟨fun code cap k s h => by simp [execute, h], fun code cap k => ?_, fun _ _ _ _ => rfl,
    fun op x y hq hr => by cases op <;> simp [calculate] at hq hr ⊢,
    fun C n hC => Nat.mul_le_mul_right n hC⟩
  induction k with
  | zero => simp [execute]
  | succ k ih =>
    rintro (_ | k') s u h hle
    · omega
    have := fun v h => ih k' v u h (by omega)
    unfold execute at h ⊢
    split at h <;> simp only [*] <;> dsimp only at h ⊢
    all_goals (try split at h) <;> simp_all
