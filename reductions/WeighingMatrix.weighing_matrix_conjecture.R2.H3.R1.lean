import OMAReductions.R_WeighingMatrix_weighing_matrix_conjecture_R2

/-!
A one-row completion test for the interior weights of the weighing matrix conjecture.
Credit: @djinyus
Source: FormalConjectures.Wikipedia.WeighingMatrix and the H3 range in @neiam00's R2.

For n orthogonal rows on n+1 coordinates, form D = wI - AᵀA.
If Dcc = 1 then its c-th row is orthogonal to A and has squared norm w.
It suffices to check that at least w-3 of its entries are odd. This last
test depends only on the support of A. Necessity follows by deleting a row.
-/

namespace OMA.R_WeighingMatrix_weighing_matrix_conjecture_R2_H3_R1

open Matrix WeighingMatrix

/-- Completion in arbitrary order, with no parity condition on w. -/
def H1 : Prop :=
  ∀ n w : ℕ, ∀ A : Matrix (Fin n) (Fin (n+1)) ℤ,
    ((∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1) ∧
      A * Aᵀ = (w : ℤ) • 1 ∧
      let D := (w : ℤ) • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) - Aᵀ * A
      ∃ c, D c c = 1 ∧ (w : ℤ) ≤ 3 + ∑ j, (D c j % 2)) →
    ∃ W, IsWeighingMatrix (n := n+1) w W

/-- Construct only a rectangular array, with one column of weight w-1
and a binary test on its correlations with the other columns. -/
def H2 : Prop :=
  ∀ q t w : ℕ, 5 < q → Odd q → 56 < w →
    (match t with
      | 0 => 4 * (q / 2) < w
      | s+1 => Odd w ∧ 2^s*(4*q+1) < w) →
    w < 2^t*(4*q-1) → ∀ n : ℕ, 2^t*(4*q) = n+1 →
    ∃ A : Matrix (Fin n) (Fin (n+1)) ℤ,
      (∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1) ∧
      A * Aᵀ = (w : ℤ) • 1 ∧
      let D := (w : ℤ) • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) - Aᵀ * A
      ∃ c, D c c = 1 ∧ (w : ℤ) ≤ 3 + ∑ j, (D c j % 2)

theorem ternary {m : ℕ} (v : Fin m → ℤ)
    (bound : (∑ j, v j * v j) ≤ 3 + ∑ j, (v j % 2)) (i : Fin m) :
    v i = -1 ∨ v i = 0 ∨ v i = 1 := by
  have pos (j : Fin m) : 0 ≤ v j * v j - v j % 2 := by
    by_cases h : v j = 0
    · simp [h]
    have b : v j % 2 ≤ 1 := by omega
    rcases (show v j ≤ -1 ∨ 1 ≤ v j by omega) with l | l <;> nlinarith
  have one := Finset.single_le_sum (f := fun j => v j * v j - v j % 2)
    (fun j _ => pos j) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib] at one
  have le : v i * v i ≤ 4 := by omega
  have small : -2 ≤ v i ∧ v i ≤ 2 := by
    constructor <;> by_contra! h <;> nlinarith
  have ne : v i ≠ -2 ∧ v i ≠ 2 := by
    constructor <;> intro e <;> rw [e] at one <;> norm_num at one <;> linarith
  omega

theorem complete : H1 := by
  intro n w A h
  obtain ⟨entry,gram,c,diag,count⟩ := h
  let D := (w : ℤ) • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) - Aᵀ * A
  change D c c = 1 at diag
  have sym : Dᵀ = D := by simp [D]
  have orth : A * D = 0 := by
    unfold D
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, gram, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, sub_self]
  have sq : D * D = (w : ℤ) • D := by
    calc
      D * D = ((w : ℤ) • 1 - Aᵀ * A) * D := rfl
      _ = _ := by
        rw [Matrix.sub_mul, Matrix.mul_assoc, orth, Matrix.mul_zero,
          sub_zero, Matrix.smul_mul, Matrix.one_mul]
  have norm : ∑ j, D c j * D c j = (w : ℤ) := by
    have hh := congrArg (fun M => M c c) (show D * Dᵀ = (w : ℤ) • D by rw [sym,sq])
    simpa only [Matrix.mul_apply, transpose_apply, Matrix.smul_apply, smul_eq_mul,diag,mul_one] using hh
  have cross (i : Fin n) : ∑ j, A i j * D c j = 0 := by
    have hh := congrArg (fun M => M i c) (show A * Dᵀ = 0 by rw [sym,orth])
    simpa only [Matrix.mul_apply, transpose_apply, Matrix.zero_apply] using hh
  let W : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := Matrix.of fun i => Fin.cases (D c) (fun u => A u) i
  have top (j) : W 0 j = D c j := rfl
  have tail (i : Fin n) (j) : W i.succ j = A i j := rfl
  refine ⟨W,?_,?_⟩
  · intro i j
    cases i using Fin.cases with
    | zero => exact ternary (D c) (by rw [norm]; exact count) j
    | succ i => exact entry i j
  · ext i j
    simp only [Matrix.mul_apply, transpose_apply, Matrix.smul_apply, smul_eq_mul,Matrix.one_apply]
    cases i using Fin.cases <;> cases j using Fin.cases
    · simpa only [top, if_true, mul_one] using norm
    · rename_i j
      simp only [top,tail,(Fin.succ_ne_zero j).symm,if_false,mul_zero]
      simpa only [mul_comm] using cross j
    · rename_i i
      simpa only [top,tail,Fin.succ_ne_zero,if_false,mul_zero] using cross i
    · rename_i i j
      have hh := congrArg (fun M => M i j) gram
      simpa only [Matrix.mul_apply,transpose_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
        tail,Fin.succ_inj] using hh

theorem column_gram {m w : ℕ} {W : Matrix (Fin m) (Fin m) ℤ}
    (hw : 0 < w) (g : W * Wᵀ = (w : ℤ) • 1) :
    Wᵀ * W = (w : ℤ) • 1 := by
  have nz : W.det ≠ 0 := by
    have e := congrArg Matrix.det g
    rw [det_mul,det_transpose,det_smul,det_one,mul_one] at e
    intro z
    rw [z,zero_mul] at e
    exact (ne_of_gt (by positivity : 0 < (w:ℤ)^Fintype.card (Fin m))) e.symm
  have equal : W * (Wᵀ * W) = W * ((w:ℤ) • 1) := by
    rw [← Matrix.mul_assoc,g,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one]
  have h := congrArg (fun M => W.adjugate * M) equal
  change W.adjugate * (W * (Wᵀ * W)) = W.adjugate * (W * ((w:ℤ) • 1)) at h
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc W.adjugate,adjugate_mul,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.one_mul] at h
  ext i j
  apply mul_left_cancel₀ nz
  exact congrArg (fun M => M i j) h

theorem necessary (h : OMA.R_WeighingMatrix_weighing_matrix_conjecture_R2.H3) : H2 := by
  intro q t w hq odd hw low high n eq
  have ex := h q t w hq odd hw low high
  rw [eq] at ex
  obtain ⟨W,entry,gram⟩ := ex
  let A : Matrix (Fin n) (Fin (n+1)) ℤ := Matrix.of fun i => W i.succ
  have norm : ∑ j, W 0 j * W 0 j = (w:ℤ) := by
    have e := congrArg (fun M => M 0 0) gram
    simpa [Matrix.mul_apply] using e
  have nz : ∃ c, W 0 c ≠ 0 := by
    by_contra! z
    simp [z] at norm
    omega
  obtain ⟨c,hc⟩ := nz
  let D := (w : ℤ) • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) - Aᵀ * A
  have decomp (j : Fin (n+1)) : D c j = W 0 c * W 0 j := by
    have e := congrArg (fun M => M c j) (column_gram (by omega : 0 < w) gram)
    change (Wᵀ * W) c j = _ at e
    unfold D
    rw [Matrix.sub_apply, ← e, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.mul_apply]
    simp [A]
  refine ⟨A,fun i j => entry i.succ j,?_,c,?_,?_⟩
  · ext i j
    have e := congrArg (fun M => M i.succ j.succ) gram
    simpa [A,Matrix.mul_apply,Matrix.one_apply] using e
  · change D c c = 1
    rw [decomp]
    rcases entry 0 c with v | v | v
    · rw [v]; norm_num
    · exact (hc v).elim
    · rw [v]; norm_num
  · change (w : ℤ) ≤ 3 + ∑ j, (D c j % 2)
    have e : (∑ j, (D c j % 2)) = (w:ℤ) := by
      rw [← norm]
      apply Finset.sum_congr rfl
      intro j _
      rw [decomp]
      rcases entry 0 c with v | v | v
      · rcases entry 0 j with u | u | u <;> rw [v,u] <;> norm_num
      · exact (hc v).elim
      · rcases entry 0 j with u | u | u <;> rw [v,u] <;> norm_num
    omega

theorem main : H1 → H2 → OMA.R_WeighingMatrix_weighing_matrix_conjecture_R2.H3 := by
  intro fill rows q t w hq odd hw low high
  obtain ⟨n,eq⟩ := Nat.exists_eq_succ_of_ne_zero
    (show 2^t*(4*q) ≠ 0 by positivity)
  have ex := rows q t w hq odd hw low high n eq
  rw [eq]
  obtain ⟨A,hA⟩ := ex
  exact fill n w A hA

end OMA.R_WeighingMatrix_weighing_matrix_conjecture_R2_H3_R1
