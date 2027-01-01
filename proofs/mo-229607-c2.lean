import OMAStatements.S_mo_229607_c2

open PowerSeries

namespace MarkedTrees

private noncomputable def count (n : ℕ) (F : PowerSeries ℚ) : ℚ :=
  coeff n F * (n.factorial : ℚ)

private lemma count_add (n : ℕ) (F G : PowerSeries ℚ) :
    count n (F + G) = count n F + count n G := by
  simp only [count, map_add, add_mul]

private lemma count_mul (n k : ℕ) [k.AtLeastTwo] (F : PowerSeries ℚ) :
    count n (ofNat(k) * F) = ofNat(k) * count n F := by
  unfold count
  rw [← Nat.cast_ofNat, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]

private lemma count_one (n : ℕ) (hn : 1 ≤ n) : count n 1 = 0 := by
  simp [count, coeff_one, Nat.ne_of_gt hn]

private lemma count_hole (n : ℕ) (F : PowerSeries ℚ) :
    count n (derivative ℚ F) = count (n + 1) F := by
  simp only [count, coeff_derivative, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, mul_assoc]

private lemma count_leaf (n : ℕ) (F : PowerSeries ℚ) :
    count n (X * derivative ℚ F) = n * count n F := by
  cases n with
  | zero => simp [count]
  | succ m =>
    rw [show count (m + 1) (X * derivative ℚ F) =
        (↑m + 1 : ℚ) * count m (derivative ℚ F) by
          simp only [count, coeff_succ_X_mul, Nat.factorial_succ, Nat.cast_mul,
            Nat.cast_add, Nat.cast_one]
          ring, count_hole, Nat.cast_succ]

/- 用导数表示留下一个无标号叶孔的树。把一棵树放入孔中，就标记了
所放子树的根。V、B、T 分别标记任意顶点、二叉顶点、三叉顶点。
G 是无序二树森林。给森林留一个孔会区分两棵树，故 G' = V。 -/
private lemma pointing (F : PowerSeries ℚ)
    (hf : F = X + C (1 / 2 : ℚ) * F ^ 2 + C (1 / 6 : ℚ) * F ^ 3) :
    let G := C (1 / 2 : ℚ) * F ^ 2
    let H := derivative ℚ F
    let V := derivative ℚ G
    (3 * V + F + 1 = H + 3 * (X * H)) ∧
    (7 * V + 3 * (X * V) + 6 * 1 = 6 * H + F + 2 * G) := by
  let G := C (1 / 2 : ℚ) * F ^ 2
  let H := derivative ℚ F
  let V := F * H
  let B := G * H
  let T := (C (1 / 6 : ℚ) * F ^ 3) * H
  have half : 2 * C (1 / 2 : ℚ) = (1 : PowerSeries ℚ) := by
    simpa only [map_mul, map_ofNat, map_one] using
      congrArg (C (R := ℚ)) (show (2 : ℚ) * (1 / 2) = 1 by norm_num)
  have third : 3 * C (1 / 6 : ℚ) = C (1 / 2 : ℚ) := by
    simpa only [map_mul, map_ofNat] using
      congrArg (C (R := ℚ)) (show (3 : ℚ) * (1 / 6) = 1 / 2 by norm_num)
  have forest : 2 * G = F ^ 2 := by
    unfold G; rw [← mul_assoc, half, one_mul]
  have splitB : 2 * B = F * V := by
    change 2 * (G * H) = F * (F * H)
    rw [← mul_assoc, forest, sq, mul_assoc]
  have splitT : 3 * T = F * B := by
    dsimp [T, B, G]
    linear_combination (F ^ 3 * H) * third
  have holeG : derivative ℚ G = V := by
    dsimp [G, V, H]
    rw [Derivation.leibniz, derivative_C, derivative_pow]
    norm_num [smul_eq_mul]
    linear_combination (F * derivative ℚ F) * half
  have holeT : derivative ℚ (C (1 / 6 : ℚ) * F ^ 3) = B := by
    dsimp [B, G, H]
    rw [Derivation.leibniz, derivative_C, derivative_pow]
    norm_num [smul_eq_mul]
    linear_combination (F ^ 2 * derivative ℚ F) * third
  -- 新叶单独成树，或在一个顶点上方插入二叉父节点，或加入已有二叉顶点。
  have insertLeaf : H = 1 + V + B := by
    have h := congrArg (derivative ℚ) hf
    rw [map_add, map_add, derivative_X, holeG, holeT] at h
    exact h
  -- 按被标记顶点的度数分类，再按它是根或某个父节点的孩子分类。
  have degree : V = X * H + B + T := by
    change F * H = _
    exact (congrArg (· * H) hf).trans (by simp only [add_mul, B, G, T])
  have parent : V = F + 2 * B + 3 * T := by
    rw [splitB, splitT]
    exact (congrArg (F * ·) insertLeaf).trans (by ring)
  have tree : 3 * V + F + 1 = H + 3 * (X * H) := by
    linear_combination 3 * degree - parent - insertLeaf
  -- 另配一棵树得到森林的等式，标记二叉顶点的两个孩子可以互换。
  have pair : 7 * V + 3 * (X * V) + 6 * 1 = 6 * H + F + 2 * G := by
    have p : 3 * (F * V) + F ^ 2 + F = V + 3 * (X * V) := by
      have fv : F * H = V := rfl
      linear_combination F * tree + (1 + 3 * X) * fv
    linear_combination -p - 6 * insertLeaf - 3 * splitB - forest
  change (3 * derivative ℚ G + F + 1 = H + 3 * (X * H)) ∧
    (7 * derivative ℚ G + 3 * (X * derivative ℚ G) + 6 * 1 = 6 * H + F + 2 * G)
  rw [holeG]
  exact ⟨tree, pair⟩

end MarkedTrees

open MarkedTrees

theorem OMA.solution : type_of% @OMA.S_mo_229607_c2.main := by
  intro F h0 hf a b
  have ha : a 1 = 1 := by
    have h := congrArg (coeff 1) hf
    norm_num [coeff_C_mul, coeff_one_pow, h0] at h
    simpa [a] using h
  have hb : b 1 = 0 := by
    norm_num [b, coeff_C_mul, coeff_one_pow, h0]
  have marks (n : ℕ) (hn : 1 ≤ n) :
      3 * b (n + 1) + a n = a (n + 1) + 3 * (n : ℚ) * a n ∧
      7 * b (n + 1) + 3 * (n : ℚ) * b n = 6 * a (n + 1) + a n + 2 * b n := by
    obtain ⟨tree, pair⟩ := pointing F hf
    have t := congrArg (count n) tree
    have p := congrArg (count n) pair
    simp only [count_add, count_mul, count_one n hn, count_leaf, count_hole,
      mul_zero, add_zero, mul_assoc] at t p
    simp only [mul_assoc]
    exact ⟨t, p⟩
  refine ⟨ha, ?_, marks, ?_⟩
  · obtain ⟨t, p⟩ := marks 1 le_rfl
    rw [ha, Nat.cast_one] at t
    rw [ha, hb, Nat.cast_one] at p
    linarith
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
    obtain ⟨t, p⟩ := marks (m + 2) (by omega)
    have prev := (marks (m + 1) (by omega)).1
    -- 消去相邻两阶的 b，首项系数为 3 × 6 − 7 = 11。
    push_cast at t p prev ⊢
    linear_combination 7 * t - 3 * p + (3 * (m : ℚ) + 4) * prev
