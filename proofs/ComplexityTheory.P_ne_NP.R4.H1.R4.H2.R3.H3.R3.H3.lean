import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R3
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3.R3.H3: hypothesis H3 of reduction ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3.R3
-- Credit: @Zauberio

/-!
# Splice Reconstruction, Score/Replace Invariance, and Output Stripping (`R4.H1.R4.H2.R3.H3.R3.H3`)

Proves `OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R3.H3`:
1. Splicing `A : Fin (2*d*d) → Bool` into `bg : Fin n → Bool` over `[2*d, 2*d + 2*d*d)`
   produces the exact list `List.ofFn xFn`.
2. Dropping the first `2*d` bits of `List.ofFn xFn` agrees with `List.ofFn A` on every
   index `< 2*d*d`, leaving `score d _ mask` identical.
3. Replacing row `i` inside `A` and splicing into `bg` is identical to replacing
   `[2*d + i*d, 2*d + i*d + d)` inside `xFn`.
4. Stripping any `2*n`-bit output `out` down to `out.take (2*d) ++ (out.drop n).take (2*d)`
   gives length `4*d` with exact left and right `2*d`-bit halves.
-/

namespace OMA.Proof_R4_H1_R4_H2_R3_H3_R3_H3

open Finset

private lemma two_d_add_two_d_sq_le (n : ℕ) :
    2 * (n.sqrt / 2) + 2 * (n.sqrt / 2) * (n.sqrt / 2) ≤ n := by
  set d := n.sqrt / 2
  have hle : 2 * d ≤ n.sqrt := Nat.mul_div_le n.sqrt 2
  have hsq : (2 * d) * (2 * d) ≤ n :=
    le_trans (Nat.mul_le_mul hle hle) (Nat.sqrt_le n)
  rcases Nat.eq_zero_or_pos d with hd | hd
  · simp [hd]
  · nlinarith

private lemma two_d_le (n : ℕ) : 2 * (n.sqrt / 2) ≤ n := by
  have := two_d_add_two_d_sq_le n
  omega

theorem h3_main : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R3.H3 := by
  intro n A bg
  dsimp only
  have hbound : 2 * (n.sqrt / 2) + 2 * (n.sqrt / 2) * (n.sqrt / 2) ≤ n := two_d_add_two_d_sq_le n
  have h2d : 2 * (n.sqrt / 2) ≤ n := two_d_le n
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Splice list equality
    apply List.ext_getElem
    · simp only [List.length_append, List.length_take, List.length_drop, List.length_ofFn]
      omega
    · intro k hk1 hk2
      simp only [List.length_ofFn] at hk2
      rw [List.getElem_ofFn]
      dsimp only
      have hlen1 : ((List.ofFn bg).take (2 * (n.sqrt / 2))).length = 2 * (n.sqrt / 2) := by
        simp [List.length_ofFn]; omega
      have hlen2 : (List.ofFn A).length = 2 * (n.sqrt / 2) * (n.sqrt / 2) := List.length_ofFn
      by_cases h1 : k < 2 * (n.sqrt / 2)
      · have hk12 : k < ((List.ofFn bg).take (2 * (n.sqrt / 2)) ++ List.ofFn A).length := by
          simp [hlen1]; omega
        rw [List.getElem_append_left hk12, List.getElem_append_left (by omega)]
        rw [List.getElem_take, List.getElem_ofFn]
        rw [dif_neg (by omega)]
      · by_cases h2 : k < 2 * (n.sqrt / 2) + 2 * (n.sqrt / 2) * (n.sqrt / 2)
        · have hk12 : k < ((List.ofFn bg).take (2 * (n.sqrt / 2)) ++ List.ofFn A).length := by
            simp [hlen1, hlen2]; omega
          rw [List.getElem_append_left hk12, List.getElem_append_right (by omega)]
          simp only [hlen1, List.getElem_ofFn]
          rw [dif_pos (by omega)]
        · have hk12 : ((List.ofFn bg).take (2 * (n.sqrt / 2)) ++ List.ofFn A).length ≤ k := by
            simp [hlen1, hlen2]; omega
          rw [List.getElem_append_right hk12]
          simp only [List.length_append, hlen1, hlen2, List.getElem_drop, List.getElem_ofFn]
          rw [dif_neg (by omega)]
          congr 1
          apply Fin.ext
          dsimp only
          omega
  · -- 2. Score invariance
    intro mask
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hidx : i * (n.sqrt / 2) + j < 2 * (n.sqrt / 2) * (n.sqrt / 2) := by
      have : (i + 1) * (n.sqrt / 2) ≤ 2 * (n.sqrt / 2) * (n.sqrt / 2) :=
        Nat.mul_le_mul_right (n.sqrt / 2) (by omega)
      nlinarith
    have h1 : i * (n.sqrt / 2) + j <
        ((List.ofFn fun j : Fin n =>
          if h : 2 * (n.sqrt / 2) ≤ j.val ∧ j.val < 2 * (n.sqrt / 2) + 2 * (n.sqrt / 2) * (n.sqrt / 2) then
            A ⟨j.val - 2 * (n.sqrt / 2), by omega⟩
          else bg j).drop (2 * (n.sqrt / 2))).length := by
      simp only [List.length_drop, List.length_ofFn]
      omega
    have h2 : i * (n.sqrt / 2) + j < (List.ofFn A).length := by
      simp only [List.length_ofFn]
      exact hidx
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
    simp only [Option.getD_some, List.getElem_drop, List.getElem_ofFn]
    rw [dif_pos (by omega)]
    have hsub : 2 * (n.sqrt / 2) + (i * (n.sqrt / 2) + j) - 2 * (n.sqrt / 2) = i * (n.sqrt / 2) + j := by omega
    simp only [hsub]
  · -- 3. Replace commutation
    intro i t
    funext j
    by_cases hr : 2 * (n.sqrt / 2) + i.val * (n.sqrt / 2) ≤ j.val ∧
        j.val < 2 * (n.sqrt / 2) + i.val * (n.sqrt / 2) + n.sqrt / 2
    · have hinner : 2 * (n.sqrt / 2) ≤ j.val ∧
          j.val < 2 * (n.sqrt / 2) + 2 * (n.sqrt / 2) * (n.sqrt / 2) := by
        have hi_le : (i.val + 1) * (n.sqrt / 2) ≤ 2 * (n.sqrt / 2) * (n.sqrt / 2) :=
          Nat.mul_le_mul_right (n.sqrt / 2) (by omega)
        constructor <;> nlinarith
      rw [dif_pos hinner, dif_pos hr]
      have hmid : i.val * (n.sqrt / 2) ≤ j.val - 2 * (n.sqrt / 2) ∧
          j.val - 2 * (n.sqrt / 2) < i.val * (n.sqrt / 2) + n.sqrt / 2 := by omega
      rw [dif_pos hmid]
      congr 1
      apply Fin.ext
      dsimp only
      omega
    · rw [dif_neg hr]
      by_cases hinner : 2 * (n.sqrt / 2) ≤ j.val ∧
          j.val < 2 * (n.sqrt / 2) + 2 * (n.sqrt / 2) * (n.sqrt / 2)
      · rw [dif_pos hinner, dif_pos hinner]
        have hnotmid : ¬ (i.val * (n.sqrt / 2) ≤ j.val - 2 * (n.sqrt / 2) ∧
            j.val - 2 * (n.sqrt / 2) < i.val * (n.sqrt / 2) + n.sqrt / 2) := by omega
        rw [dif_neg hnotmid]
      · rw [dif_neg hinner, dif_neg hinner]
  · -- 4. Output stripping
    intro out hout
    have hlen1 : (out.take (2 * (n.sqrt / 2))).length = 2 * (n.sqrt / 2) := by simp [hout]; omega
    have hlen2 : ((out.drop n).take (2 * (n.sqrt / 2))).length = 2 * (n.sqrt / 2) := by simp [hout]; omega
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.length_append, hlen1, hlen2]; omega
    · exact List.take_left' hlen1
    · rw [List.drop_left' hlen1, List.take_of_length_le hlen2.le]

end OMA.Proof_R4_H1_R4_H2_R3_H3_R3_H3

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R3.H3 :=
  OMA.Proof_R4_H1_R4_H2_R3_H3_R3_H3.h3_main
