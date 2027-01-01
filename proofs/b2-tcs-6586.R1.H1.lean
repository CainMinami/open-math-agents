import OMAReductions.R_b2_tcs_6586_R1
import Mathlib

open OMA.S_b2_tcs_6586
open OMA.R_b2_tcs_6586_R1

private theorem execute_stop {w : ℕ} (code : List Instruction) (cap k : ℕ) (s : Machine w)
    (hstop : code[s.pc]? = some .stop) : execute code cap (k + 1) s = some s := by
  simp [execute, hstop]

private theorem execute_mono {w : ℕ} (code : List Instruction) (cap : ℕ) :
    ∀ (k k' : ℕ) (s u : Machine w),
      execute code cap k s = some u → k ≤ k' → execute code cap k' s = some u
  | 0, _, _, _, h, _ => by simp [execute] at h
  | k + 1, k' + 1, s, u, h, hle => by
    have hle' : k ≤ k' := Nat.le_of_succ_le_succ hle
    unfold execute at h ⊢
    cases hpc : code[s.pc]? with
    | none => simp [hpc] at h
    | some instr =>
      cases instr with
      | stop =>
        simp [hpc] at h ⊢
        exact h
      | constantWord i v =>
        simp [hpc] at h ⊢
        exact execute_mono code cap k k' _ u h hle'
      | moveWord i j =>
        simp [hpc] at h ⊢
        exact execute_mono code cap k k' _ u h hle'
      | complement i j =>
        simp [hpc] at h ⊢
        exact execute_mono code cap k k' _ u h hle'
      | compute op i a b =>
        simp only [hpc] at h ⊢
        cases hcalc : calculate op (s.registers a) (s.registers b) with
        | none => simp [hcalc] at h
        | some val =>
          simp [hcalc] at h ⊢
          exact execute_mono code cap k k' _ u h hle'
      | readCell i js =>
        simp only [hpc] at h ⊢
        split_ifs at h ⊢
        exact execute_mono code cap k k' _ u h hle'
      | writeCell js i =>
        simp only [hpc] at h ⊢
        split_ifs at h ⊢
        exact execute_mono code cap k k' _ u h hle'
      | gotoLabel t =>
        simp [hpc] at h ⊢
        exact execute_mono code cap k k' _ u h hle'
      | jumpEqual i j t =>
        simp [hpc] at h ⊢
        exact execute_mono code cap k k' _ u h hle'
      | jumpLess i j t =>
        simp [hpc] at h ⊢
        exact execute_mono code cap k k' _ u h hle'
      | outputWord i =>
        simp [hpc] at h ⊢
        exact execute_mono code cap k k' _ u h hle'

private theorem calculate_isSome {w : ℕ} (op : Arithmetic) (x y : BitVec w)
    (hq : op ≠ .quotient) (hr : op ≠ .remainder) : (calculate op x y).isSome = true := by
  cases op <;> simp [calculate] at hq hr ⊢

theorem OMA.solution : OMA.R_b2_tcs_6586_R1.H1 := by
  refine ⟨fun code cap k s h => execute_stop code cap k s h,
    fun code cap k k' s u h hle => execute_mono code cap k k' s u h hle,
    fun _ _ _ _ => rfl,
    fun op x y hq hr => calculate_isSome op x y hq hr,
    fun C n hC => Nat.mul_le_mul_right n hC⟩
