import OMAStatements.S_mo_220776_c2
import Mathlib

namespace DHDL
open OMA.S_mo_220776_c2

/-- Double-and-add: register 2 accumulates, register 3 holds the running doubled input. -/
def prog : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => []
  | (m + 1) =>
    (if (m + 1) % 2 = 1 then [(2, 2, 3)] else []) ++ (3, 3, 3) :: prog ((m + 1) / 2)
  decreasing_by exact Nat.div_lt_self (Nat.succ_pos m) one_lt_two

lemma length_le : ∀ m : ℕ, (prog m).length ≤ 2 * Nat.log 2 m + 2
  | 0 => by simp [prog]
  | (m + 1) => by
    have hd : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) one_lt_two
    have ih := length_le ((m + 1) / 2)
    rcases Nat.lt_or_ge m 1 with h1 | h1
    · interval_cases m
      · simp [prog]
    · have h2 : 2 ≤ m + 1 := by omega
      have h3 : Nat.log 2 ((m + 1) / 2) = Nat.log 2 (m + 1) - 1 := Nat.log_div_base 2 (m + 1)
      have h4 : 1 ≤ Nat.log 2 (m + 1) := Nat.log_pos one_lt_two h2
      have h5 : (prog ((m+1)/2)).length ≤ 2 * (Nat.log 2 (m+1) - 1) + 2 := by rw [← h3]; exact ih
      rw [prog]
      split_ifs <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega

variable {n : ℕ} {L : Type}

lemma exec_prog (enc : ZMod n ≃ L) (x : ZMod n) : ∀ (m : ℕ) (a b : ZMod n) (r : ℕ → L),
    r 2 = enc (a * x) → r 3 = enc (b * x) →
    exec (fun c d => enc (enc.symm c + enc.symm d)) (prog m) r 2 = enc ((a + m * b) * x)
  | 0, a, b, r, h2, _ => by simpa [prog, exec] using h2
  | (m + 1), a, b, r, h2, h3 => by
    have hd : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) one_lt_two
    set O : L → L → L := fun c d => enc (enc.symm c + enc.symm d) with hO
    have hm : ((m + 1 : ℕ) : ZMod n) = 2 * (((m + 1) / 2 : ℕ) : ZMod n) + ((m + 1) % 2 : ℕ) := by
      conv_lhs => rw [← Nat.div_add_mod (m + 1) 2]
      push_cast
      ring
    rw [prog, exec, List.foldl_append]
    set a' : ZMod n := a + ((m + 1) % 2 : ℕ) * b with ha'
    have key : ∀ r' : ℕ → L, r' 2 = enc (a' * x) → r' 3 = enc (b * x) →
        (List.foldl (step O) r' ((3, 3, 3) :: prog ((m + 1) / 2))) 2
          = enc ((a + (m + 1 : ℕ) * b) * x) := by
      intro r' k2 k3
      have s2 : (step O r' (3, 3, 3)) 2 = enc (a' * x) := by
        simp only [step]
        norm_num
        exact k2
      have s3 : (step O r' (3, 3, 3)) 3 = enc ((2 * b) * x) := by
        simp only [step, hO, k3, Equiv.symm_apply_apply, if_true, ite_true]
        norm_num
        congr 1
        ring
      have := exec_prog enc x ((m + 1) / 2) a' (2 * b) _ s2 s3
      rw [exec] at this
      rw [List.foldl_cons, this]
      congr 1
      rw [ha', hm]
      ring
    split_ifs with h
    · refine key _ ?_ h3
      simp only [List.foldl_cons, List.foldl_nil, step, hO, if_pos rfl, h2, h3,
        Equiv.symm_apply_apply]
      rw [ha', h]
      push_cast
      congr 1
      ring
    · have h0 : (m + 1) % 2 = 0 := by omega
      refine key _ ?_ h3
      simpa [ha', h0] using h2

end DHDL

open DHDL in
theorem OMA.solution : type_of% @OMA.S_mo_220776_c2.main := by
  intro n hn L enc D hD
  refine ⟨prog, fun m hm => ?_, fun x y => ?_⟩
  · have h1 := length_le m
    have h2 : Nat.log 2 m ≤ Nat.log 2 n := Nat.log_mono_right hm.le
    omega
  · have := exec_prog enc x (D (enc y)) 0 1 (fun i => if i = 3 then enc x else enc 0) (by simp) (by simp)
    rw [this, (hD (enc y)).1]
    congr 1
    simp [mul_comm]
