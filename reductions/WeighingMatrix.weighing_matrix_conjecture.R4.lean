import FormalConjectures.Wikipedia.WeighingMatrix

/-
Reduction `WeighingMatrix.weighing_matrix_conjecture.R4` of the Geramita-Seberry weighing matrix
conjecture (Wallis 1972; Geramita-Seberry 1979): for every `m ≥ 1` and `w ≤ 4 * m`, there exists
a weighing matrix `W(4 * m, w)`.

Unconditionally proves in `main`:
1. **Reindexing & structural combinators**: exports `pack_iso` (reindexing along any equivalence
   `Fin n ≃ ι`), `directSum` (`W(a, w) ⊕ W(b, w) = W(a + b, w)`), `blockRepeat` (`W(d, w)` to
   `W(k * d, w)`), and `sylvesterDouble` (`W(a, w)` to `W(2 * a, 2 * w)`).
2. **Unconditional low-weight & `m = 1` closure**: constructs explicit `W(4, 2)`, `W(4, 3)` (4x4
   conference matrix), and `W(4, 4)` (4x4 Hadamard matrix), closing all `w ≤ 4` for every `m ≥ 1`
   via `blockRepeat`, and thereby unconditionally closing `m = 1`.

Splits the remaining range `2 ≤ m`, `5 ≤ w ≤ 4 * m` with zero over-strengthening into:
- `H1`: Dyadic Sylvester-conference family (`w = 2^r` with `2^r ∣ 4*m`, or `w = 3 * 2^r` with
  `4 * 2^r ∣ 4*m`).
- `H2`: Paley (1933) odd-prime conference family (`Nat.Prime w`, `Odd w`, `(w + 1) ∣ 4*m`).
- `H3`: Open core (`2 ≤ m`, `5 ≤ w ≤ 4 * m`, outside `H1` and `H2`).
-/

namespace OMA.R_WeighingMatrix_weighing_matrix_conjecture_R4

open WeighingMatrix Matrix

/-- Reindex a weighing matrix on any finite index type `ι` to `Fin n` along an equivalence. -/
theorem pack_iso {ι : Type} [Fintype ι] [DecidableEq ι] {n w : ℕ}
    (e : Fin n ≃ ι) (M : Matrix ι ι ℤ)
    (hent : ∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1)
    (hgram : M * M.transpose = (w : ℤ) • 1) :
    ∃ W, IsWeighingMatrix (n := n) w W := by
  refine ⟨M.submatrix e e, fun i j => hent (e i) (e j), ?_⟩
  change M.submatrix e e * M.transpose.submatrix e e = _
  rw [Matrix.submatrix_mul_equiv, hgram]
  change (w : ℤ) • (1 : Matrix ι ι ℤ).submatrix e e = _
  rw [Matrix.submatrix_one_equiv]

/-- Block-diagonal direct sum of two weighing matrices of the same weight `w`. -/
theorem directSum {a b w : ℕ} {A : Matrix (Fin a) (Fin a) ℤ} {B : Matrix (Fin b) (Fin b) ℤ}
    (hA : IsWeighingMatrix w A) (hB : IsWeighingMatrix w B) :
    ∃ W, IsWeighingMatrix (n := a + b) w W := by
  refine pack_iso finSumFinEquiv.symm (Matrix.fromBlocks A 0 0 B) ?_ ?_
  · rintro (i | i) (j | j)
    · exact hA.1 i j
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · exact hB.1 i j
  · simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hA.2, hB.2,
      ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]

/-- Repeat a weighing matrix `W(d, w)` diagonally `k` times to obtain `W(k * d, w)`. -/
theorem blockRepeat (k : ℕ) {d w : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : IsWeighingMatrix w A) :
    ∃ W, IsWeighingMatrix (n := k * d) w W := by
  induction k with
  | zero =>
    refine ⟨0, fun _ _ => Or.inr (Or.inl rfl), ?_⟩
    ext i
    exact (Nat.not_lt_zero i.val (by simpa using i.isLt)).elim
  | succ k ih =>
    obtain ⟨B, hB⟩ := ih
    obtain ⟨C, hC⟩ := directSum hB hA
    have heq : (k + 1) * d = k * d + d := Nat.succ_mul k d
    exact pack_iso (finCongr heq) C hC.1 hC.2

/-- Sylvester doubling: from `W(a, w)` construct `W(2 * a, 2 * w)` via `[[A, A], [A, -A]]`. -/
theorem sylvesterDouble {a w : ℕ} {A : Matrix (Fin a) (Fin a) ℤ}
    (hA : IsWeighingMatrix w A) :
    ∃ W, IsWeighingMatrix (n := 2 * a) (2 * w) W := by
  have heq : 2 * a = a + a := Nat.two_mul a
  refine pack_iso ((finCongr heq).trans finSumFinEquiv.symm)
    (Matrix.fromBlocks A A A (-A)) ?_ ?_
  · rintro (i | i) (j | j)
    · exact hA.1 i j
    · exact hA.1 i j
    · exact hA.1 i j
    · exact hA.neg.1 i j
  · simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.transpose_neg,
      Matrix.mul_neg, Matrix.neg_mul, neg_neg, hA.2, add_neg_cancel, ← Matrix.fromBlocks_one,
      Matrix.fromBlocks_smul]
    congr 1 <;>
    · rw [← add_smul]
      congr 1
      push_cast
      ring

/-- Explicit `4 × 4` conference matrix `W(4, 3)`. -/
theorem exists_w4_3 : ∃ W, IsWeighingMatrix (n := 4) 3 W := by
  refine ⟨!![0, 1, 1, 1; -1, 0, 1, -1; -1, -1, 0, 1; -1, 1, -1, 0], ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Explicit `4 × 4` Hadamard matrix `W(4, 4)`. -/
theorem exists_w4_4 : ∃ W, IsWeighingMatrix (n := 4) 4 W := by
  refine ⟨!![1, 1, 1, 1; 1, -1, 1, -1; 1, 1, -1, -1; 1, -1, -1, 1], ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Unconditional existence of `W(4 * m, w)` for all `m ≥ 1` and all `w ≤ 4`. -/
theorem exists_weight_le_four (m w : ℕ) (hw : w ≤ 4) :
    ∃ W, IsWeighingMatrix (n := 4 * m) w W := by
  have hm4 : 4 * m = m * 4 := Nat.mul_comm 4 m
  have hlift : ∀ {A : Matrix (Fin 4) (Fin 4) ℤ}, IsWeighingMatrix w A →
      ∃ W, IsWeighingMatrix (n := 4 * m) w W := by
    intro A hA
    obtain ⟨B, hB⟩ := blockRepeat m hA
    exact pack_iso (finCongr hm4) B hB.1 hB.2
  have hcases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, isWeighingMatrix_zero (4 * m)⟩
  · exact ⟨1, isWeighingMatrix_one (4 * m)⟩
  · obtain ⟨W2, hW2⟩ := directSum isWeighingMatrix_two_two isWeighingMatrix_two_two
    exact hlift hW2
  · obtain ⟨W3, hW3⟩ := exists_w4_3
    exact hlift hW3
  · obtain ⟨W4, hW4⟩ := exists_w4_4
    exact hlift hW4

/-- **Hypothesis 1 (Sylvester 1867 & Geramita-Seberry dyadic family):**
For every `m ≥ 2` and `5 ≤ w ≤ 4 * m` with either `w = 2^r` and `2^r ∣ 4 * m`, or `w = 3 * 2^r`
and `4 * 2^r ∣ 4 * m`, there exists a weighing matrix `W(4 * m, w)`. -/
def H1 : Prop :=
  ∀ m w : ℕ, 2 ≤ m → 5 ≤ w → w ≤ 4 * m →
    (∃ r : ℕ, (w = 2 ^ r ∧ 2 ^ r ∣ 4 * m) ∨ (w = 3 * 2 ^ r ∧ 4 * 2 ^ r ∣ 4 * m)) →
    ∃ W, IsWeighingMatrix (n := 4 * m) w W

/-- **Hypothesis 2 (Paley 1933 odd-prime conference family):**
For every `m ≥ 2` and odd prime `w` with `5 ≤ w ≤ 4 * m` and `(w + 1) ∣ 4 * m`, there exists
a weighing matrix `W(4 * m, w)`. -/
def H2 : Prop :=
  ∀ m w : ℕ, 2 ≤ m → 5 ≤ w → w ≤ 4 * m →
    Nat.Prime w → Odd w → (w + 1) ∣ 4 * m →
    ∃ W, IsWeighingMatrix (n := 4 * m) w W

/-- **Hypothesis 3 (Open core):**
For every `m ≥ 2` and `5 ≤ w ≤ 4 * m` outside the dyadic Sylvester-conference family (`H1`) and
the odd-prime Paley conference family (`H2`), there exists a weighing matrix `W(4 * m, w)`. -/
def H3 : Prop :=
  ∀ m w : ℕ, 2 ≤ m → 5 ≤ w → w ≤ 4 * m →
    (¬ ∃ r : ℕ, (w = 2 ^ r ∧ 2 ^ r ∣ 4 * m) ∨ (w = 3 * 2 ^ r ∧ 4 * 2 ^ r ∣ 4 * m)) →
    (¬ (Nat.Prime w ∧ Odd w ∧ (w + 1) ∣ 4 * m)) →
    ∃ W, IsWeighingMatrix (n := 4 * m) w W

theorem main : H1 → H2 → H3 → type_of% @WeighingMatrix.weighing_matrix_conjecture := by
  intro h1 h2 h3 m w hm hw
  by_cases hw4 : w ≤ 4
  · exact exists_weight_le_four m w hw4
  · have hw5 : 5 ≤ w := by omega
    have hm2 : 2 ≤ m := by omega
    by_cases hdyad : ∃ r : ℕ, (w = 2 ^ r ∧ 2 ^ r ∣ 4 * m) ∨ (w = 3 * 2 ^ r ∧ 4 * 2 ^ r ∣ 4 * m)
    · exact h1 m w hm2 hw5 hw hdyad
    · by_cases hpaley : Nat.Prime w ∧ Odd w ∧ (w + 1) ∣ 4 * m
      · exact h2 m w hm2 hw5 hw hpaley.1 hpaley.2.1 hpaley.2.2
      · exact h3 m w hm2 hw5 hw hdyad hpaley

end OMA.R_WeighingMatrix_weighing_matrix_conjecture_R4
