import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R3
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R3.H3: hypothesis H3 of reduction ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R3
-- Credit: @Zauberio

/-!
# Exact Length and Coordinate Formula for `swapBlocks` and `symMask` (`R2.H3.R3.H1.R3.H3`)

Proves `OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R3.H3`:
for any positive `t` and `mask` of length `(2 * t^4)^3`, letting `M = 2 * t^4` and
`negLit x = if x % 2 = 0 then x + 1 else x - 1`:
1. `(symMask t mask).length = M^3`, and
2. `((symMask t mask)[(i*M + j)*M + l]?).getD false = ((mask[(i*M + j)*M + l]?).getD false || (mask[(negLit i * M + negLit j) * M + negLit l]?).getD false)`.
-/

namespace OMA.Proof_R2_H3_R3_H1_R3_H3

private def negLit (x : ℕ) : ℕ :=
  if x % 2 = 0 then x + 1 else x - 1

private def swapStepB (B : ℕ) (st : List Bool × List Bool) : List Bool × List Bool :=
  if st.1.isEmpty then st
  else
    let c1 := st.1.take B
    let r1 := st.1.drop B
    let c2 := r1.take B
    let r2 := r1.drop B
    (r2, st.2 ++ c2 ++ c1)

private def swapBlocks (B : ℕ) (xs : List Bool) : List Bool :=
  ((swapStepB B)^[xs.length] (xs, [])).2

private def swapRec (B : ℕ) (xs : List Bool) : List Bool :=
  if _hB : B = 0 then []
  else if _hne : xs.isEmpty then []
  else
    let c1 := xs.take B
    let r1 := xs.drop B
    let c2 := r1.take B
    let r2 := r1.drop B
    c2 ++ c1 ++ swapRec B r2
termination_by xs.length
decreasing_by
  have hpos : 0 < xs.length := by
    cases xs with
    | nil => simp at _hne
    | cons _ _ => simp
  simp [List.length_drop]
  omega

private lemma swapStepB_nil (B : ℕ) (n : ℕ) (acc : List Bool) :
    (swapStepB B)^[n] ([], acc) = ([], acc) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have hstep : swapStepB B ([], acc) = ([], acc) := by simp [swapStepB]
    rw [hstep, ih]

private lemma swapStepB_eq_swapRec (B : ℕ) (hB : 0 < B) :
    ∀ (n : ℕ) (rem acc : List Bool), rem.length ≤ n →
      ((swapStepB B)^[n] (rem, acc)).2 = acc ++ swapRec B rem := by
  intro n
  induction n with
  | zero =>
    intro rem acc hle
    have hrem : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hrem
    rw [swapRec]
    have hB0 : ¬ B = 0 := by omega
    simp [hB0]
  | succ n ih =>
    intro rem acc hle
    cases rem with
    | nil =>
      rw [swapStepB_nil, swapRec]
      have hB0 : ¬ B = 0 := by omega
      simp [hB0]
    | cons hd tl =>
      rw [Function.iterate_succ_apply]
      have hstep : swapStepB B (hd :: tl, acc) =
          (((hd :: tl).drop B).drop B, acc ++ ((hd :: tl).drop B).take B ++ (hd :: tl).take B) := by
        simp [swapStepB]
      rw [hstep]
      have hr2_len : (((hd :: tl).drop B).drop B).length ≤ n := by
        simp only [List.length_drop, List.length_cons] at hle ⊢
        omega
      rw [ih _ _ hr2_len]
      conv_rhs => rw [swapRec]
      have hB0 : ¬ B = 0 := by omega
      simp only [hB0, ↓reduceDIte, List.isEmpty_cons, Bool.false_eq_true, List.append_assoc]

private lemma swapBlocks_eq_swapRec (B : ℕ) (hB : 0 < B) (xs : List Bool) :
    swapBlocks B xs = swapRec B xs := by
  unfold swapBlocks
  simpa using swapStepB_eq_swapRec B hB xs.length xs [] le_rfl

private lemma swapRec_spec (B : ℕ) (hB : 0 < B) :
    ∀ (m : ℕ) (xs : List Bool), xs.length = 2 * B * m →
      (swapRec B xs).length = xs.length ∧
      ∀ (q r : ℕ), r < B → q * B + r < xs.length →
        (swapRec B xs)[q * B + r]? = xs[negLit q * B + r]? := by
  intro m
  induction m with
  | zero =>
    intro xs hlen
    have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hxs
    rw [swapRec]
    have hB0 : ¬ B = 0 := by omega
    refine ⟨by simp [hB0], ?_⟩
    intro q r _ hlt
    simp at hlt
  | succ m ih =>
    intro xs hlen
    have hB0 : ¬ B = 0 := by omega
    have hne : xs.isEmpty = false := by
      cases xs with
      | nil => simp at hlen; omega
      | cons _ _ => rfl
    have hunfold : swapRec B xs =
        (xs.drop B).take B ++ xs.take B ++ swapRec B ((xs.drop B).drop B) := by
      rw [swapRec]
      simp [hB0, hne]
    have hlen' : xs.length = 2 * B * m + 2 * B := by
      rw [hlen]
      ring
    set c1 := xs.take B
    set r1 := xs.drop B
    set c2 := r1.take B
    set r2 := r1.drop B
    have hc1 : c1.length = B := by simp [c1, hlen']; omega
    have hr1 : r1.length = 2 * B * m + B := by simp [r1, hlen']; omega
    have hc2 : c2.length = B := by simp [c2, hr1]
    have hr2 : r2.length = 2 * B * m := by simp [r2, hr1]
    obtain ⟨hrec_len, hrec_idx⟩ := ih r2 hr2
    have htot_len : (swapRec B xs).length = xs.length := by
      rw [hunfold]
      simp only [List.length_append, hc1, hc2, hrec_len, hr2, hlen']
      omega
    refine ⟨htot_len, ?_⟩
    intro q r hr hlt
    rw [hunfold]
    by_cases hq0 : q = 0
    · subst hq0
      have hidx : 0 * B + r = r := by omega
      rw [hidx]
      have hl1 : r < c2.length := by omega
      have hneg0 : negLit 0 * B + r = B + r := by simp [negLit]
      rw [hneg0, List.append_assoc, List.getElem?_append_left hl1]
      rw [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem (by omega : B + r < xs.length)]
      simp [c2, r1]
    · by_cases hq1 : q = 1
      · subst hq1
        have hidx : 1 * B + r = B + r := by omega
        rw [hidx]
        have hneg1 : negLit 1 * B + r = r := by simp [negLit]
        rw [hneg1, List.append_assoc, List.getElem?_append_right (by omega : c2.length ≤ B + r)]
        have hsub : B + r - c2.length = r := by omega
        rw [hsub, List.getElem?_append_left (by omega : r < c1.length)]
        rw [List.getElem?_eq_getElem (by omega : r < c1.length),
            List.getElem?_eq_getElem (by omega : r < xs.length)]
        simp [c1]
      · have hq2 : 2 ≤ q := by omega
        have hge : (c2 ++ c1).length ≤ q * B + r := by
          simp only [List.length_append, hc1, hc2]
          nlinarith
        rw [List.getElem?_append_right hge]
        have hsub : q * B + r - (c2 ++ c1).length = (q - 2) * B + r := by
          simp only [List.length_append, hc1, hc2]
          have : q * B = (q - 2) * B + 2 * B := by
            have hqeq : q = (q - 2) + 2 := by omega
            conv_lhs => rw [hqeq]
            ring
          omega
        rw [hsub]
        have hlt2 : (q - 2) * B + r < r2.length := by
          have : q * B = (q - 2) * B + 2 * B := by
            have hqeq : q = (q - 2) + 2 := by omega
            conv_lhs => rw [hqeq]
            ring
          omega
        rw [hrec_idx (q - 2) r hr hlt2]
        have hneg_shift : 2 * B + (negLit (q - 2) * B + r) = negLit q * B + r := by
          have hns : negLit (q - 2) + 2 = negLit q := by
            unfold negLit
            split_ifs <;> omega
          have : (negLit (q - 2) + 2) * B = negLit q * B := congrArg (· * B) hns
          linarith
        have hlt_neg : negLit q * B + r < xs.length := by
          have hq_bound : q < 2 * (m + 1) := by nlinarith
          have hnq_bound : negLit q < 2 * (m + 1) := by unfold negLit; split_ifs <;> omega
          nlinarith
        have hlt_neg2 : negLit (q - 2) * B + r < r2.length := by omega
        rw [List.getElem?_eq_getElem hlt_neg2, List.getElem?_eq_getElem hlt_neg]
        simp only [r2, r1, List.getElem_drop]
        congr 2
        omega

private lemma negLit_even_add (a b : ℕ) (ha : a % 2 = 0) :
    negLit (a + b) = a + negLit b := by
  unfold negLit
  split_ifs <;> omega

private lemma triple_lt {M a b c : ℕ} (ha : a < M) (hb : b < M) (hc : c < M) :
    (a * M + b) * M + c < M * M * M := by
  nlinarith

private lemma pair_lt {M b c : ℕ} (hb : b < M) (hc : c < M) :
    b * M + c < M * M := by
  nlinarith

private lemma mul_two_mul_mod_two (a b : ℕ) : (a * (2 * b)) % 2 = 0 := by
  have h : a * (2 * b) = 2 * (a * b) := by ring
  rw [h, Nat.mul_mod_right]

private lemma swapBlocks_spec (B : ℕ) (hB : 0 < B) (m : ℕ) (xs : List Bool)
    (hlen : xs.length = 2 * B * m) :
    (swapBlocks B xs).length = xs.length ∧
    ∀ (q r : ℕ), r < B → q * B + r < xs.length →
      (swapBlocks B xs)[q * B + r]? = xs[negLit q * B + r]? := by
  rw [swapBlocks_eq_swapRec B hB]
  exact swapRec_spec B hB m xs hlen

private def symMask (t : ℕ) (mask : List Bool) : List Bool :=
  let M := 2 * t ^ 4
  let neg := swapBlocks (M * M) (swapBlocks M (swapBlocks 1 mask))
  List.zipWith (· || ·) mask neg

private lemma symMask_spec (t : ℕ) (ht : 0 < t) (mask : List Bool)
    (hmask : mask.length = (2 * t ^ 4) ^ 3) :
    (symMask t mask).length = (2 * t ^ 4) ^ 3 ∧
    ∀ i j l : Fin (2 * t ^ 4),
      let M := 2 * t ^ 4
      ((symMask t mask)[(i.val * M + j.val) * M + l.val]?).getD false =
        ((mask[(i.val * M + j.val) * M + l.val]?).getD false ||
         (mask[(negLit i.val * M + negLit j.val) * M + negLit l.val]?).getD false) := by
  unfold symMask
  dsimp only
  let M := 2 * t ^ 4
  have hM_pos : 0 < M := Nat.mul_pos (by decide) (pow_pos ht 4)
  have hM2_pos : 0 < M * M := Nat.mul_pos hM_pos hM_pos
  have hmask_len : mask.length = M * M * M := by
    simpa [M, pow_succ, pow_zero, mul_assoc] using hmask
  have hm1 : mask.length = 2 * 1 * (t ^ 4 * M * M) := by
    rw [hmask_len]; dsimp only [M]; ring
  obtain ⟨hs1_len', hs1_idx⟩ := swapBlocks_spec 1 (by decide) (t ^ 4 * M * M) mask hm1
  have hs1_len : (swapBlocks 1 mask).length = M * M * M := hs1_len'.trans hmask_len
  have hm2 : (swapBlocks 1 mask).length = 2 * M * (t ^ 4 * M) := by
    rw [hs1_len]; dsimp only [M]; ring
  obtain ⟨hs2_len', hs2_idx⟩ := swapBlocks_spec M hM_pos (t ^ 4 * M) (swapBlocks 1 mask) hm2
  have hs2_len : (swapBlocks M (swapBlocks 1 mask)).length = M * M * M := hs2_len'.trans hs1_len
  have hm3 : (swapBlocks M (swapBlocks 1 mask)).length = 2 * (M * M) * t ^ 4 := by
    rw [hs2_len]; dsimp only [M]; ring
  obtain ⟨hs3_len', hs3_idx⟩ :=
    swapBlocks_spec (M * M) hM2_pos (t ^ 4) (swapBlocks M (swapBlocks 1 mask)) hm3
  have hs3_len : (swapBlocks (M * M) (swapBlocks M (swapBlocks 1 mask))).length = M * M * M :=
    hs3_len'.trans hs2_len
  have hzip_len :
      (List.zipWith (· || ·) mask (swapBlocks (M * M) (swapBlocks M (swapBlocks 1 mask)))).length =
        (2 * t ^ 4) ^ 3 := by
    rw [List.length_zipWith, hmask_len, hs3_len, min_self]
    exact hmask_len.symm.trans hmask
  refine ⟨hzip_len, ?_⟩
  intro i j l
  have hidx_lt : (i.val * M + j.val) * M + l.val < M * M * M :=
    triple_lt i.isLt j.isLt l.isLt
  have hzip_lt :
      (i.val * M + j.val) * M + l.val <
        (List.zipWith (· || ·) mask (swapBlocks (M * M) (swapBlocks M (swapBlocks 1 mask)))).length := by
    rw [List.length_zipWith, hmask_len, hs3_len, min_self]
    exact hidx_lt
  have hmask_lt : (i.val * M + j.val) * M + l.val < mask.length := by
    rw [hmask_len]; exact hidx_lt
  have hs3_lt :
      (i.val * M + j.val) * M + l.val <
        (swapBlocks (M * M) (swapBlocks M (swapBlocks 1 mask))).length := by
    rw [hs3_len]; exact hidx_lt
  rw [List.getElem?_eq_getElem hzip_lt, List.getElem_zipWith, Option.getD_some,
      List.getElem?_eq_getElem hmask_lt, Option.getD_some]
  have hs3_val :
      (swapBlocks (M * M) (swapBlocks M (swapBlocks 1 mask)))[(i.val * M + j.val) * M + l.val] =
      ((swapBlocks (M * M) (swapBlocks M (swapBlocks 1 mask)))[(i.val * M + j.val) * M + l.val]?).getD false := by
    rw [List.getElem?_eq_getElem hs3_lt]
    rfl
  rw [hs3_val]
  have hni_lt : negLit i.val < M := by
    have hi := i.isLt; unfold negLit; split_ifs <;> omega
  have hnj_lt : negLit j.val < M := by
    have hj := j.isLt; unfold negLit; split_ifs <;> omega
  have hr3 : j.val * M + l.val < M * M := pair_lt j.isLt l.isLt
  have hsplit3 : (i.val * M + j.val) * M + l.val = i.val * (M * M) + (j.val * M + l.val) := by ring
  have h3_step :
      (swapBlocks (M * M) (swapBlocks M (swapBlocks 1 mask)))[(i.val * M + j.val) * M + l.val]? =
      (swapBlocks M (swapBlocks 1 mask))[(negLit i.val * M + j.val) * M + l.val]? := by
    rw [hsplit3]
    have h3_lt : i.val * (M * M) + (j.val * M + l.val) <
        (swapBlocks M (swapBlocks 1 mask)).length := by
      rw [hs2_len, ← hsplit3]; exact hidx_lt
    have h3 := hs3_idx i.val (j.val * M + l.val) hr3 h3_lt
    rw [h3]
    congr 1
    ring
  have h2_step :
      (swapBlocks M (swapBlocks 1 mask))[(negLit i.val * M + j.val) * M + l.val]? =
      (swapBlocks 1 mask)[(negLit i.val * M + negLit j.val) * M + l.val]? := by
    have h2_lt : (negLit i.val * M + j.val) * M + l.val < (swapBlocks 1 mask).length := by
      rw [hs1_len]; exact triple_lt hni_lt j.isLt l.isLt
    have h2 := hs2_idx (negLit i.val * M + j.val) l.val l.isLt h2_lt
    rw [h2]
    rw [negLit_even_add _ _ (mul_two_mul_mod_two (negLit i.val) (t ^ 4))]
  have h1_step :
      (swapBlocks 1 mask)[(negLit i.val * M + negLit j.val) * M + l.val]? =
      mask[(negLit i.val * M + negLit j.val) * M + negLit l.val]? := by
    have h1_lt : ((negLit i.val * M + negLit j.val) * M + l.val) * 1 + 0 < mask.length := by
      rw [mul_one, add_zero, hmask_len]; exact triple_lt hni_lt hnj_lt l.isLt
    have h1 := hs1_idx ((negLit i.val * M + negLit j.val) * M + l.val) 0 (by decide) h1_lt
    rw [negLit_even_add _ _ (mul_two_mul_mod_two (negLit i.val * M + negLit j.val) (t ^ 4))] at h1
    simpa only [mul_one, add_zero] using h1
  rw [h3_step, h2_step, h1_step]

theorem h3_main : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R3.H3 :=
  symMask_spec

end OMA.Proof_R2_H3_R3_H1_R3_H3

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R3.H3 :=
  OMA.Proof_R2_H3_R3_H1_R3_H3.h3_main
