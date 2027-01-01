import OMAStatements.S_oeis_a103995_c2
open OMA.S_oeis_a103995_c2 Finset

private def invTri (n m : ℕ) : ℚ :=
  (if n = m then 1 else 0) - ∑ k : Fin n, fibonomial n k * invTri k.val m
termination_by n
decreasing_by exact k.isLt

private lemma lower (n m : ℕ) (h : n < m) : invTri n m = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [invTri, if_neg h.ne, sum_eq_zero, sub_zero]
    intro k _
    rw [ih k k.isLt (lt_trans k.isLt h), mul_zero]

private lemma diagF (n : ℕ) : fibonomial n n = 1 := by
  have hn : fibFact n ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro j hj
    exact_mod_cast (Nat.fib_pos.mpr (mem_Icc.mp hj).1).ne'
  have hz : fibFact 0 = 1 := by simp [fibFact]
  simp [fibonomial, hz, hn]

private lemma leftProd (n m : ℕ) :
    ∑ k ∈ range (n + 1), fibonomial n k * invTri k m = if n = m then 1 else 0 := by
  rw [sum_range_succ, diagF, one_mul, add_comm, ← eq_sub_iff_add_eq,
    ← Fin.sum_univ_eq_sum_range (fun k => fibonomial n k * invTri k m)]
  rw [invTri]

private def block (N : ℕ) (T : ℕ → ℕ → ℚ) : Matrix (Fin N) (Fin N) ℚ :=
  Matrix.of fun i j => T i j

private lemma entry (N : ℕ) (A B : ℕ → ℕ → ℚ)
    (h : ∀ n m, n < m → A n m = 0) (i j : Fin N) :
    (block N A * block N B) i j =
      ∑ k ∈ range (i.val + 1), A i k * B k j := by
  rw [Matrix.mul_apply]
  change (∑ k : Fin N, A i k.val * B k.val j) = _
  rw [Fin.sum_univ_eq_sum_range (fun k => A i k * B k j)]
  symm
  apply sum_subset (range_mono i.isLt)
  intro k _ hk
  rw [h _ _ (le_of_not_gt (mt mem_range.mpr hk)), zero_mul]

private lemma blockProd (N : ℕ) (T : ℕ → ℕ → ℚ)
    (p : ∀ n m, ∑ k ∈ range (n + 1), fibonomial n k * T k m =
      if n = m then 1 else 0) :
    block N fibonomial * block N T = 1 := by
  ext i j
  rw [entry N fibonomial T (fun n m h => by simp [fibonomial, not_le.mpr h]), p, Matrix.one_apply]
  simp [Fin.ext_iff]

private lemma rightBlock (N : ℕ) : block N invTri * block N fibonomial = 1 :=
  mul_eq_one_comm.mp (blockProd N invTri leftProd)

private lemma existsUniqueTri : ∃! T, IsInverse T := by
  refine ⟨invTri, ⟨lower, leftProd, ?_⟩, ?_⟩
  · intro n m
    let N := n + m + 1
    let i : Fin N := ⟨n, by dsimp [N]; omega⟩
    let j : Fin N := ⟨m, by dsimp [N]; omega⟩
    have e := congrArg (fun M : Matrix (Fin N) (Fin N) ℚ => M i j) (rightBlock N)
    rw [entry _ _ _ lower, Matrix.one_apply] at e
    simpa [Fin.ext_iff, i, j] using e
  · intro T hT
    funext n m
    let N := n + m + 1
    have e : block N T = block N invTri := by
      calc
        _ = (block N invTri * block N fibonomial) * block N T := by rw [rightBlock, one_mul]
        _ = _ := by rw [mul_assoc, blockProd N T hT.2.1, mul_one]
    exact congrArg (fun M : Matrix (Fin N) (Fin N) ℚ =>
      M ⟨n, by dsimp [N]; omega⟩ ⟨m, by dsimp [N]; omega⟩) e

theorem OMA.solution : type_of% @OMA.S_oeis_a103995_c2.main := by
  refine ⟨existsUniqueTri, ?_⟩
  intro T hT
  constructor
  · have e := hT.2.1 0 0
    simpa [a, diagF] using e
  · intro n hn
    have e := hT.2.1 (n - 1) 0
    rw [sum_range_succ, diagF, one_mul, if_neg (by omega)] at e
    rw [show Icc 1 (n - 1) = Ico 1 n by ext; simp; omega,
      sum_Ico_eq_sum_range]
    unfold a
    simp only [Nat.add_sub_cancel_left]
    rw [← neg_eq_iff_add_eq_zero.mpr e]
    simp only [mul_comm]
