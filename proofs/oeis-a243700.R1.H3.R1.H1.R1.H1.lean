import OMAReductions.R_oeis_a243700_R1_H3_R1_H1_R1
import Mathlib

open OMA.S_oeis_a243700 Finset

theorem OMA.solution : OMA.R_oeis_a243700_R1_H3_R1_H1_R1.H1 := by
  intro a n hn h0 h1 pos inj divi
  let T : ℕ → ℕ := Nat.rec 0 fun k s =>
    if k < n then s + a (k+1) else (k+1) * (3*(s+1))
  have recT (k : ℕ) : T (k+1) =
      if k < n then T k + a (k+1) else (k+1) * (3*(T k+1)) := rfl
  have grow (k : ℕ) (h : n ≤ k) : 2*T k < T (k+1) := by
    rw [recT, if_neg (by omega)]
    exact lt_of_lt_of_le (by omega : 2*T k < 3*(T k+1))
      (Nat.le_mul_of_pos_left _ (by omega))
  have mono : Monotone T := by
    apply monotone_nat_of_le_succ
    intro k
    by_cases hk : k < n
    · rw [recT, if_pos hk]
      omega
    · have := grow k (by omega)
      omega
  let b (i : ℕ) := T i - T (i-1)
  have same (i : ℕ) (hi : i ≤ n) : b i = a i := by
    cases i with
    | zero => simp [b,h0]
    | succ i =>
      unfold b
      rw [recT,if_pos (by omega)]
      simp
  have sum (i : ℕ) : (∑ j ∈ Icc 1 i, b j) = T i := by
    induction i with
    | zero => simp [show T 0 = 0 from rfl]
    | succ i ih =>
      rw [sum_Icc_succ_top (by omega),ih]
      unfold b
      rw [Nat.add_sub_cancel, Nat.add_sub_of_le (mono (Nat.le_succ i))]
  have big (i : ℕ) (hi : n < i) : T (i-1) < b i := by
    have e := grow (i-1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at e
    unfold b
    omega
  have bp (i : ℕ) (hi : 1 ≤ i) : 1 ≤ b i := by
    by_cases h : i ≤ n
    · rw [same i h]
      exact pos _ (mem_Icc.mpr ⟨hi,h⟩)
    · have := big i (by omega)
      omega
  have lt (i j : ℕ) (hij : i < j) (hj : n < j) : b i < b j :=
    lt_of_le_of_lt ((Nat.sub_le (T i) _).trans (mono (by omega : i ≤ j-1))) (big j hj)
  refine ⟨b,⟨(same 0 (by omega)).trans h0,(same 1 hn).trans h1,bp,?_,?_⟩,same⟩
  · intro i j hi hj he
    rcases lt_trichotomy i j with h|h|h
    · by_cases hj' : n < j
      · exact ((lt i j h hj').ne he).elim
      rw [same i (by omega), same j (by omega)] at he
      exact inj (mem_Icc.mpr (by omega)) (mem_Icc.mpr (by omega)) he
    · exact h
    · by_cases hi' : n < i
      · exact ((lt j i h hi').ne he.symm).elim
      rw [same i (by omega), same j (by omega)] at he
      exact inj (mem_Icc.mpr (by omega)) (mem_Icc.mpr (by omega)) he
  · intro i hi
    by_cases h : b i ≤ n
    · have hin : i ≤ n := by
        by_contra! e
        have := big i e
        have lower (k : ℕ) (hk : k ≤ n) : k ≤ T k := by
          induction k with
          | zero => omega
          | succ k ih =>
            rw [recT,if_pos (by omega)]
            have := pos (k+1) (mem_Icc.mpr (by omega))
            have := ih (by omega)
            omega
        have := (lower n le_rfl).trans (mono (by omega : n ≤ i-1))
        omega
      rw [same i hin] at h ⊢
      have he : (∑ j ∈ Icc 1 (a i), b j) = ∑ j ∈ Icc 1 (a i), a j :=
        sum_congr rfl (fun j hj => same j ((mem_Icc.mp hj).2.trans h))
      rw [he]
      exact divi i (mem_Icc.mpr ⟨hi,hin⟩) h
    · rw [sum]
      generalize b i = x at *
      cases x with
      | zero => omega
      | succ k =>
        rw [recT, if_neg (by omega)]
        exact dvd_mul_right _ _

