import OMAStatements.S_oeis_a123725_c2

open OMA.S_oeis_a123725_c2

private def T (z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![z, 1; 1, 0]

private theorem tm_append (l r : List ℝ) :
    tailMatrix (l ++ r) = tailMatrix l * tailMatrix r := by
  simp [tailMatrix, List.prod_append]

private theorem tm_det (l : List ℝ) : (tailMatrix l).det = (-1 : ℝ)^l.length := by
  induction l with
  | nil => simp [tailMatrix]
  | cons z l ih =>
    change (T z * tailMatrix l).det = _
    rw [Matrix.det_mul, ih, List.length_cons, pow_succ]
    simp [T, Matrix.det_fin_two, mul_comm]

private def reflectMatrix (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ := !![A 0 0, -A 1 0; -A 0 1, A 1 1]

private theorem tm_reverse (l : List ℝ) :
    tailMatrix (l.reverse.map Neg.neg) = (-1 : ℝ)^l.length • reflectMatrix (tailMatrix l) := by
  induction l with
  | nil =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [tailMatrix, reflectMatrix, Matrix.one_apply]
  | cons z l ih =>
    rw [List.reverse_cons, List.map_append, tm_append, ih]
    have ht : tailMatrix (List.map Neg.neg [z]) = T (-z) := by simp [tailMatrix, T]
    rw [ht]
    change ((-1 : ℝ)^l.length • reflectMatrix (tailMatrix l)) * T (-z) =
      (-1 : ℝ)^(l.length + 1) • reflectMatrix (T z * tailMatrix l)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [reflectMatrix, T, Matrix.mul_apply, Fin.sum_univ_two, pow_succ] <;> ring

private theorem q_mid (s x : ℝ) (k n : ℕ) : q s x k (2^n) = base s x (k+n) := by
  induction n generalizing k with
  | zero => rw [pow_zero, q]; simp
  | succ n ih =>
    have hp : 0 < (2 : ℕ)^n := by positivity
    rw [pow_succ, q.eq_1, if_neg (by omega : 2^n*2 ≠ 0),
      if_pos (by omega : (2^n*2)%2 = 0), Nat.mul_div_cancel _ (by decide : 0 < 2), ih]
    congr 1
    omega

private theorem q_reflect (s x : ℝ) (k n i : ℕ) (hi : 0 < i) (ht : i < 2^n) :
    q s x k (2^n + i) = -q s x k (2^n - i) := by
  induction n generalizing k i with
  | zero => simp at ht; omega
  | succ n ih =>
    cases n with
    | zero =>
      norm_num at ht ⊢
      have : i = 1 := by omega
      subst i
      change q s x k 3 = -q s x k 1
      rw [q.eq_1 s x k 3, q.eq_1 s x k 1]
      norm_num
    | succ n =>
      change i < 2^(n+1+1) at ht
      change q s x k (2^(n+1+1)+i) = -q s x k (2^(n+1+1)-i)
      rw [pow_succ] at ht ⊢
      have hp : (2 : ℕ)^(n+1) % 2 = 0 := by rw [pow_succ]; omega
      have hpow : (2 : ℕ)^(n+1) * 2 % 4 = 0 := by omega
      rw [q.eq_1 s x k (2^(n+1)*2+i), q.eq_1 s x k (2^(n+1)*2-i)]
      rw [if_neg (by omega : 2^(n+1)*2+i ≠ 0), if_neg (by omega : 2^(n+1)*2-i ≠ 0)]
      by_cases he : i % 2 = 0
      · rw [if_pos (by omega : (2^(n+1)*2+i)%2 = 0),
          if_pos (by omega : (2^(n+1)*2-i)%2 = 0)]
        rw [show (2^(n+1)*2+i)/2 = 2^(n+1)+i/2 by omega,
          show (2^(n+1)*2-i)/2 = 2^(n+1)-i/2 by omega]
        exact ih (k+1) (i/2) (by omega) (by omega)
      · rw [if_neg (by omega : (2^(n+1)*2+i)%2 ≠ 0),
          if_neg (by omega : (2^(n+1)*2-i)%2 ≠ 0)]
        by_cases hm : i % 4 = 1
        · rw [if_neg (by omega : (2^(n+1)*2-i)%4 ≠ 1), neg_neg,
            if_pos (by omega : (2^(n+1)*2+i)%4 = 1)]
        · rw [if_pos (by omega : (2^(n+1)*2-i)%4 = 1),
            if_neg (by omega : (2^(n+1)*2+i)%4 ≠ 1)]

private theorem block_succ (s x : ℝ) (n : ℕ) :
    block s x (n+1) =
      block s x n ++ [base s x n] ++ (block s x n).reverse.map Neg.neg := by
  have hp : 0 < (2 : ℕ)^n := by positivity
  apply List.ext_getElem
  · simp [block, pow_succ]; omega
  · intro i h₁ h₂
    simp only [block, List.length_map, List.length_range', List.length_append,
      List.length_reverse, List.length_singleton, pow_succ] at h₁ h₂
    simp only [block, List.getElem_map, List.getElem_range', one_mul]
    rw [List.getElem_append]
    split
    · rw [List.getElem_append]
      split
      · simp [List.getElem_range']
      · have hi : 1+i = 2^n := by
          simp only [List.length_append, List.length_map, List.length_range',
            List.length_singleton] at *
          omega
        rw [hi, q_mid]
        simp
    · simp only [List.getElem_map, List.getElem_reverse, List.getElem_range',
        List.length_map, List.length_range', List.length_append, List.length_singleton,
        one_mul]
      have hi : 2^n ≤ i := by
        simp only [List.length_append, List.length_map, List.length_range',
          List.length_singleton] at *
        omega
      rw [show 1 + i = 2^n + (i+1-2^n) by omega,
        q_reflect s x 0 n _ (by omega) (by omega)]
      congr 2
      omega

private theorem block_odd (s x : ℝ) (n : ℕ) :
    (-1 : ℝ)^(block s x (n+1)).length = -1 := by
  simp only [block, List.length_map, List.length_range', pow_succ]
  have hp : 0 < (2 : ℕ)^n := by positivity
  rw [show (2 : ℕ)^n * 2 - 1 = 2*(2^n - 1)+1 by omega,
    pow_succ, pow_mul (-1 : ℝ) 2 (2^n-1)]
  have hs : (-1 : ℝ)^(2 : ℕ) = 1 := by norm_num
  rw [hs, one_pow, one_mul]

private theorem step (s x : ℝ) (n : ℕ) :
    let A := tailMatrix (block s x (n+1))
    let B := tailMatrix (block s x (n+2))
    let m := base s x (n+1)
    B 0 0 = -m * A 0 0 ^ 2 ∧ B 1 0 = -m * A 0 0 * A 1 0 + 1 := by
  dsimp only
  rw [show n+2 = (n+1)+1 by omega, block_succ, tm_append, tm_append, tm_reverse, block_odd]
  have hd := tm_det (block s x (n+1))
  rw [block_odd, Matrix.det_fin_two] at hd
  have hT : tailMatrix [base s x (n+1)] = T (base s x (n+1)) := by
    simp [tailMatrix, T]
  rw [hT]
  generalize tailMatrix (block s x (n+1)) = A at *
  generalize base s x (n+1) = m
  constructor
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [T, reflectMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [T, reflectMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination -hd

private theorem formulas (s x : ℝ) (hx : x ≠ 0) (n : ℕ) :
    let A := tailMatrix (block s x n)
    A 0 0 = ((n:ℝ)+1)^s / x^(2^n-1 : ℕ) ∧
    1 + A 1 0 / A 0 0 = ∑ k ∈ Finset.range (n+1), x^(2^k-1 : ℕ) / ((k:ℝ)+1)^s := by
  induction n with
  | zero => simp [block, tailMatrix, Matrix.one_apply]
  | succ n ih =>
    cases n with
    | zero =>
      have hn : (2 : ℝ)^s ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
      have h₁ : block s x 1 = [base s x 0] := by
        rw [show (1 : ℕ) = 0+1 by rfl, block_succ]
        simp [block]
      dsimp only
      rw [h₁]
      norm_num [tailMatrix, base, Finset.sum_range_succ]
    | succ n =>
      dsimp only at ih ⊢
      obtain ⟨hD, hS⟩ := ih
      obtain ⟨hB, hC⟩ := step s x n
      rw [hB, hC, Finset.sum_range_succ, ← hS, hD]
      push_cast
      have hp : 0 < (2 : ℕ)^(n+1) := by positivity
      have he : 2^(n+1+1) - 1 = (2^(n+1)-1)*2+1 := by rw [pow_succ]; omega
      have hu : 0 < (n:ℝ)+1+1 := by positivity
      have hv : 0 < (n:ℝ)+1+1+1 := by positivity
      have hpow : (((n:ℝ)+1+1)^2)^s = (((n:ℝ)+1+1)^s)^2 := by
        rw [← Real.rpow_natCast_mul hu.le, Nat.cast_ofNat, mul_comm (2:ℝ) s,
          Real.rpow_mul hu.le, Real.rpow_two]
      have hm : -base s x (n+1) = ((n:ℝ)+1+1+1)^s / (((n:ℝ)+1+1)^s)^2 / x := by
        simp [base, Nat.cast_add, show (n:ℝ)+1+2 = (n:ℝ)+1+1+1 by ring,
          Real.div_rpow hv.le (pow_nonneg hu.le 2), hpow, neg_div]
      rw [hm]
      simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] at *
      rw [he, pow_succ x, pow_mul x]
      constructor <;> field_simp [ne_of_gt (Real.rpow_pos_of_pos hu s),
        ne_of_gt (Real.rpow_pos_of_pos hv s), hx] <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a123725_c2.main := by
  intro s x hx n
  obtain ⟨hD, hS⟩ := formulas s x hx n
  refine ⟨?_, hS⟩
  rw [hD]
  exact div_ne_zero (ne_of_gt (Real.rpow_pos_of_pos (by positivity : 0 < (n:ℝ)+1) s))
    (pow_ne_zero _ hx)
