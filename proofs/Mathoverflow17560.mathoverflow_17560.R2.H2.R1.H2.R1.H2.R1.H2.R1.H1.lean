import OMAReductions.R_Mathoverflow17560_mathoverflow_17560_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Mathoverflow17560.mathoverflow_17560.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @huurou
-- Credit: @sashaMSU (前区間の有理数による比較と補題)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/411261

-- 各行はmに対する下界と二組の分子・分母を表す。m=128のときだけ間に3^7が残る。
private def cuts17560 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(1207, 394, 61, 239, 37),
    (1229, 395, 61, 803, 124),
    (1251, 396, 61, 409, 63),
    (1273, 423, 65, 410, 63),
    (1295, 424, 65, 1383, 212),
    (1318, 752, 115, 412, 63),
    (1340, 544, 83, 780, 119),
    (1363, 519, 79, 611, 93),
    (1386, 349, 53, 270, 41),
    (1409, 7075, 1072, 33, 5),
    (1432, 635, 96, 807, 122),
    (1455, 590, 89, 179, 27),
    (1478, 485, 73, 877, 132),
    (1502, 779, 117, 273, 41),
    (1526, 10042, 1505, 367, 55),
    (1549, 341, 51, 448, 67),
    (1573, 1588, 237, 1119, 167),
    (1597, 2088, 311, 47, 7),
    (1621, 989, 147, 915, 136),
    (1646, 391, 58, 600, 89),
    (1670, 358, 53, 689, 102),
    (1695, 467, 69, 555, 82),
    (1720, 4001, 590, 373, 55),
    (1744, 231, 34, 1223, 180),
    (1769, 388, 57, 919, 135),
    (1794, 341, 50, 2162, 317),
    (1820, 2125, 311, 2576, 377),
    (1845, 575, 84, 842, 123),
    (1871, 1207, 176, 775, 113),
    (1896, 529, 77, 371, 54),
    (1922, 1466, 213, 764, 111),
    (1948, 131, 19, 986, 143),
    (1974, 815, 118, 297, 43),
    (2000, 851, 123, 256, 37),
    (2026, 499, 72, 901, 130),
    (2053, 1569, 226, 243, 35),
    (2079, 605, 87, 911, 131),
    (2106, 1017, 146, 613, 88),
    (2133, 307, 44, 621, 89),
    (2159, 601, 86, 3089, 442),
    (2186, 7, 1, 7, 1),
    (2214, 1255, 179, 610, 87),
    (2241, 316, 45, 625, 89),
    (2268, 211, 30, 1470, 209),
    (2296, 1113, 158, 317, 45),
    (2323, 642, 91, 1531, 217),
    (2351, 643, 91, 855, 121),
    (2379, 1755, 248, 92, 13),
    (2407, 730, 103, 567, 80)]

private theorem brackets17560 (m : ℕ) (lo : 87 < m) (hi : m < 137) :
    ∃ k p q r s : ℕ, k^q < 3^p ∧ 2^p ≤ m^q ∧
      3^r < (if k = 2186 then 2188 else k+1)^s ∧ m^s ≤ 2^r := by
  have check : ((List.range' 88 49).all fun i =>
      let (k,p,q,r,s) := cuts17560[i-88]?.getD (0,0,0,0,0)
      decide (k^q < 3^p ∧ 2^p ≤ i^q ∧
        3^r < (if k = 2186 then 2188 else k+1)^s ∧ i^s ≤ 2^r)) = true := by decide +kernel
  have H := List.all_eq_true.mp check m
    (List.mem_range'.mpr ⟨m-88,by omega,by omega⟩)
  generalize cuts17560[m-88]?.getD (0,0,0,0,0) = t at H
  obtain ⟨k,p,q,r,s⟩ := t
  exact ⟨k,p,q,r,s,of_decide_eq_true H⟩

theorem OMA.solution : OMA.R_Mathoverflow17560_mathoverflow_17560_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi nd m hm
  let x := Real.log n / Real.log 3
  have hn : (3:ℝ)^x = n := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    unfold x
    rw [mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<3)).ne',
      Real.exp_log (by exact_mod_cast (show 0 < n by omega))]
  have lower (k p q : ℕ) (h : k^q < 3^p) (g : 2^p ≤ m^q) : k < n := by
    have H : (2:ℝ)^(p:ℝ) ≤ 2^(x*q) := by
      rw [Real.rpow_natCast, Real.rpow_mul_natCast (by norm_num), show (2:ℝ)^x = m from hm]
      exact_mod_cast g
    have G := (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<3)).mpr
      ((Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)).mp H)
    rw [Real.rpow_natCast, Real.rpow_mul_natCast (by norm_num), hn] at G
    by_contra! hnk
    exact h.not_ge ((show 3^p ≤ n^q by exact_mod_cast G).trans (Nat.pow_le_pow_left hnk q))
  have upper (k p q : ℕ) (h : 3^p < k^q) (g : m^q ≤ 2^p) : n < k := by
    have H : (2:ℝ)^(x*q) ≤ 2^(p:ℝ) := by
      rw [Real.rpow_natCast, Real.rpow_mul_natCast (by norm_num), show (2:ℝ)^x = m from hm]
      exact_mod_cast g
    have G := (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<3)).mpr
      ((Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)).mp H)
    rw [Real.rpow_natCast, Real.rpow_mul_natCast (by norm_num), hn] at G
    by_contra! hkn
    exact h.not_ge ((Nat.pow_le_pow_left hkn q).trans (show n^q ≤ 3^p by exact_mod_cast G))
  have ml : 87 < m := by
    by_contra! h
    exact (upper 1186 960 149 (by decide +kernel)
      ((Nat.pow_le_pow_left h 149).trans (by decide +kernel))).not_ge (by omega)
  have mu : m < 137 := by
    by_contra! h
    exact (lower 2435 653 92 (by decide +kernel)
      (le_trans (by decide +kernel : 2^653 ≤ (137:ℕ)^92) (Nat.pow_le_pow_left h 92))).not_ge
      (by omega)
  obtain ⟨k,p,q,r,s,A,B,C,D⟩ := brackets17560 m ml mu
  have L := lower k p q A B
  have U := upper _ r s C D
  split at U <;> omega
