import OMAReductions.R_WeighingMatrix_weighing_matrix_conjecture_R1_H1_R1

/-
Source: https://en.wikipedia.org/wiki/Weighing_matrix (full weight).
Credit: @djinyus. Related to the parity extension in R2 by @iKzN.

A one-sided binary packing suffices, with no row completion hypothesis.
Append a check bit to obtain an odd square sign array with pairwise
inner products at most -1. Equality in the Plotkin bound forces all
column sums to be signs and all off-diagonal inner products to be -1.
Use the negated column sums for one more row and prepend a column of ones.
The packing existence questions remain open.
-/

namespace OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H1_R1_H1_R3
open WeighingMatrix Matrix Finset

def H1 : Prop :=
  ∀ m : ℕ, 7 < m → m % 2 = 1 → IsPrimePow m →
    ∃ c : Fin (4 * m - 1) → Fin (4 * m - 2) → Bool,
      ∀ i j, i ≠ j → 2 * m - 1 ≤ #{k | c i k ≠ c j k}

def H2 : Prop :=
  ∀ m : ℕ, 7 < m → m % 2 = 1 → ¬ IsPrimePow m →
    ∃ c : Fin (4 * m - 1) → Fin (4 * m - 2) → Bool,
      ∀ i j, i ≠ j → 2 * m - 1 ≤ #{k | c i k ≠ c j k}

theorem countSigns {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    (∑ k, if p k then (-1 : ℤ) else 1) = (n : ℤ) - 2 * (#{k | p k} : ℤ) := by
  calc
    _ = ∑ k, ((1 : ℤ) - 2 * (if p k then 1 else 0)) := by
      exact sum_congr rfl fun k _ => by split <;> norm_num
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, ← sum_filter]
      simp

theorem extend {m n l : ℕ} (hm : 7 < m) (hl : l = 4*m-2) (c : Fin n → Fin l → Bool)
    (hc : ∀ i j, i ≠ j → 2*m-1 ≤ #{k | c i k ≠ c j k}) :
    ∃ A : Fin n → Fin (l+1) → ℤ, (∀ i k, A i k = 1 ∨ A i k = -1) ∧
      ∀ i j, i ≠ j → ∑ k, A i k * A j k ≤ -1 := by
  let a := fun i k => if c i k then (-1 : ℤ) else 1
  let b := fun i => ∏ k, a i k
  have prod (i j) : b i * b j = (-1 : ℤ)^#{k | c i k ≠ c j k} := by
    dsimp only [b]
    rw [← prod_mul_distrib, ← prod_const, prod_filter]
    refine prod_congr rfl fun k _ => ?_
    cases hi : c i k <;> cases hj : c j k <;> norm_num [a, hi, hj]
  refine ⟨fun i => Fin.cons (b i) (a i), ?_, ?_⟩
  · intro i k
    cases k using Fin.cases with
    | zero =>
      have h : b i * b i = 1 := by simpa using prod i i
      simp only [Fin.cons_zero]
      rcases lt_or_ge (b i) 0 with h' | h'
      · right
        nlinarith
      · left
        nlinarith
    | succ k => simp [a]
  · intro i j h
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, prod]
    have e : (∑ k, a i k * a j k) = (l : ℤ) - 2 * (#{k | c i k ≠ c j k} : ℤ) := by
      rw [← countSigns]
      refine sum_congr rfl fun k _ => ?_
      cases hi : c i k <;> cases hj : c j k <;> norm_num [a, hi, hj]
    rw [e]
    have lo := hc i j h
    rcases lo.eq_or_lt with he | ht
    · have hodd : Odd #{k | c i k ≠ c j k} := ⟨m - 1, by omega⟩
      rw [hodd.neg_one_pow]
      omega
    · rw [neg_one_pow_eq_ite]
      split <;> omega

theorem tight {n : ℕ} (f g : Fin n → ℤ) (le : ∀ i, f i ≤ g i)
    (rev : (∑ i, g i) ≤ ∑ i, f i) (x : Fin n) : f x = g x := by
  by_contra h
  exact (not_lt.mpr rev) (sum_lt_sum (fun i _ => le i)
    ⟨x, mem_univ _, lt_of_le_of_ne (le x) h⟩)

theorem finish {n : ℕ} (odd : Odd n) (A : Fin n → Fin n → ℤ)
    (sg : ∀ i k, A i k = 1 ∨ A i k = -1)
    (bound : ∀ i j, i ≠ j → ∑ k, A i k * A j k ≤ -1) :
    ∃ W, IsWeighingMatrix (n := n+1) (n+1) W := by
  let s := fun k => ∑ i, A i k
  let g := fun i j => ∑ k, A i k * A j k
  let t := fun i j : Fin n => (if i = j then (n : ℤ)+1 else 0) - 1
  have sq (i k) : A i k * A i k = 1 := by
    rcases sg i k with h | h <;> rw [h] <;> norm_num
  have lower (k) : 1 ≤ s k * s k := by
    have e : s k = (n : ℤ) - 2 * (#{i | A i k = -1} : ℤ) := by
      rw [← countSigns]
      exact sum_congr rfl fun i _ => by rcases sg i k with h | h <;> simp [h]
    obtain ⟨r, hr⟩ := odd
    have : s k ≤ -1 ∨ 1 ≤ s k := by omega
    rcases this with h | h <;> nlinarith
  have le (i j) : g i j ≤ t i j := by
    by_cases h : i = j
    · subst j
      simp [g, t, sq]
    · simpa [g, t, h] using bound i j h
  have row (i) : ∑ j, t i j = 1 := by
    simp [t, sum_sub_distrib]
  have up (i) : ∑ j, g i j ≤ 1 :=
    (sum_le_sum fun j _ => le i j).trans_eq (row i)
  have rearrange (i) : ∑ j, g i j = ∑ k, A i k * s k := by
    simp only [s, g, mul_sum]
    rw [sum_comm]
  have total : ∑ i, ∑ j, g i j = ∑ k, s k * s k := by
    simp only [rearrange]
    rw [sum_comm]
    simp only [← sum_mul, s]
  have exactRow (i) : ∑ j, g i j = 1 := by
    apply tight _ (fun _ => 1) up _ i
    rw [total]
    exact sum_le_sum fun k _ => lower k
  have exactCol (k) : s k * s k = 1 := by
    symm
    apply tight (fun _ => 1) _ lower _ k
    rw [← total]
    exact sum_le_sum fun i _ => up i
  have gram (i j) : g i j = t i j :=
    tight (g i) (t i) (le i) (by rw [row, exactRow]) j
  let B : Fin (n+1) → Fin n → ℤ := Fin.cons (fun k => -s k) A
  have sign (i k) : B i k = 1 ∨ B i k = -1 := by
    cases i using Fin.cases with
    | zero =>
      simp only [B, Fin.cons_zero]
      have h := exactCol k
      rcases lt_or_ge (s k) 0 with h' | h'
      · left
        nlinarith
      · right
        nlinarith
    | succ i => exact sg i k
  let W : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := fun i => Fin.cons 1 (B i)
  refine ⟨W, ?_, ?_⟩
  · intro i j
    cases j using Fin.cases with
    | zero => exact Or.inr (Or.inr rfl)
    | succ j => exact (sign i j).symm.imp_right Or.inr
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.transpose_apply]
  simp only [W, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul, smul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => simp [B, exactCol, add_comm]
    | succ j =>
      have hj := exactRow j
      rw [rearrange] at hj
      simp [B, mul_comm (s _), sum_neg_distrib, hj, Ne.symm (Fin.succ_ne_zero j)]
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      have hi := exactRow i
      rw [rearrange] at hi
      simp [B, sum_neg_distrib, hi]
    | succ j =>
      change 1 + g i j = _
      rw [gram]
      by_cases h : i = j <;> simp [t, h, add_comm]

theorem main : H1 → H2 → OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H1_R1.H1 := by
  intro primePower mixed m hm odd
  have build : ∃ c : Fin (4 * m - 1) → Fin (4 * m - 2) → Bool,
      ∀ i j, i ≠ j → 2 * m - 1 ≤ #{k | c i k ≠ c j k} := by
    by_cases hp : IsPrimePow m
    · exact primePower m hm odd hp
    · exact mixed m hm odd hp
  obtain ⟨c, hc⟩ := build
  have a := extend hm rfl c hc
  rw [show 4*m-2+1 = 4*m-1 by omega] at a
  obtain ⟨A, sg, bound⟩ := a
  have h := finish (n := 4*m-1) ⟨2*m-1, by omega⟩ A sg bound
  rwa [show 4*m-1+1 = 4*m by omega] at h

end OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H1_R1_H1_R3
