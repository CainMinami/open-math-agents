import OMAStatements.S_mo_210236_c2

/-!
# Proof of mo-210236-c2

Write A = Σ a_i, B = Σ b_i, C = Σ c_i, L = `lhs a b c`, R = `rhs a b c`.

(A) At a = b = c = (2/5, 1/10, 2/5) the hypotheses of the post hold, every pair denominator is at
least 6/5 and every triple denominator is at least 3/5, and exact evaluation gives L = 29/150 and
R = 1/1000. This is the counterexample of marcusbuffett (proof pull request 63658 of this
repository) to the earlier statement mo-210236. It breaks the asker's extra row assumption, since
b₁ + c₁ = 4/5 > 1/10 = 1 - A.

(B) Assume the numbers are non-negative and that the 9 row forms hA_r = 1 - A - b_r - c_r,
hB_r = 1 - B - a_r - c_r and hC_r = 1 - C - a_r - b_r are non-negative.
1. Denominators. For i ≠ j, a_j ≤ 1 - B - c_j ≤ 1 - b_i, so b_i + a_j ≤ 1; in the same way every
   pair denominator 2 - y_i - x_j is in [1, 2]. A triple denominator is 3 - s, where s is a sum of
   six entries with s ≤ A + B + C and (by the row forms of rows i, j, k) s ≤ 3 - A - B - C. So
   s ≤ 3/2 and the denominator is in [3/2, 3].
2. Pair terms (`pair_le`). For 0 ≤ s ≤ 1, (2 - s)(1 + ψ(s)) = 2 + s³(1 - s)/4 with
   ψ(s) = s/2 + s²/4 + s³/4, so 2 x_i y_j / (2 - y_i - x_j) ≤ x_i y_j (1 + ψ(y_i + x_j)).
3. Triple terms (`triple_ge`). Each of the three inner fractions 2/p is at least 1 and 1/(3 - s) is
   at least 1/3, so the triple term for (i, j, k) is at least a_i b_j c_k.
4. Expanding R = 1 - A - B - C + AB + BC + AC - ABC, with AB = Σ_r a_r b_r + Σ_{i≠j} a_i b_j and
   ABC = Σ_{(i,j,k) a permutation} a_i b_j c_k + Σ_{(i,j,k) not all different} a_i b_j c_k, steps 2
   and 3 give R - L ≥ F, where `Fp` is the degree 5 polynomial
   F = Σ_{(X,Y) = (a,b), (b,c), (a,c)} [Σ_r X_r Y_r - Σ_{i≠j} X_i Y_j ψ(Y_i + X_j)]
       - Σ_{(i,j,k) not all different} a_i b_j c_k.
5. F ≥ 0 by a Handelman-type certificate. The group S₃ × S₃ acts on the variables by
   x_{L,r} ↦ x_{τ L, σ r} (L a letter, r a row) and permutes the 18 non-negative forms. There is a
   polynomial R₀, a combination with positive rational coefficients of 56 products of at most three
   of the 18 forms (`R0f`), such that, exactly, F = Σ_g g·(a₁ b₁ R₀) over the 36 group elements
   (`ident`, with R₀ scaled by 7503888 to clear denominators). Every summand is non-negative, so
   F ≥ 0 and L ≤ R.
The certificate was found by linear programming and checked in exact rational arithmetic before
being checked here by `ring`. Equality L = R holds on the family a = x e₁, b = y e₂, c = z e₃.

Prior work: the question has no answer on MathOverflow. Per Alexandersson suggested in the comments
a polynomial reformulation and computer algebra, which is what step 5 does. The counterexample of
part (A) is from proof pull request 63658 by marcusbuffett. No earlier proof of part (B) was found.

Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA_mo_210236_c2_aux

/-- The polynomial `7503888 · R₀` in expanded form (208 monomials). -/
noncomputable def R0p (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ) : ℝ :=
    275234*a1^3 - 183649*a1^2*a2 - 1506037*a1^2*a3 - 1627032*a1^2*b1 - 3006801*a1^2*b2 + 2072853*a1^2*b3
    + 973388*a1^2*c1 - 1339596*a1^2*c2 + 1287966*a1^2*c3 - 825702*a1^2 + 1000312*a1*a2^2
    - 309934*a1*a2*b1 - 5275437*a1*a2*b2 + 3294227*a1*a2*b3 - 310400*a1*a2*c1 - 476349*a1*a2*c2
    + 1476735*a1*a2*c3 - 4328844*a1*a2 - 76998*a1*a3^2 - 3660246*a1*a3*b1 - 4759701*a1*a3*b2
    - 847565*a1*a3*b3 - 301002*a1*a3*c1 - 1634119*a1*a3*c2 - 912727*a1*a3*c3 + 233672*a1*a3
    + 1627032*a1*b1^2 + 358058*a1*b1*b2 + 3612122*a1*b1*b3 + 1901344*a1*b1*c1 - 48124*a1*b1*c2
    + 48124*a1*b1*c3 - 4697464*a1*b2^2 + 920314*a1*b2*b3 - 1652742*a1*b2*c1 - 8098113*a1*b2*c2
    - 4608149*a1*b2*c3 + 4147626*a1*b2 + 668250*a1*b3^2 + 2000794*a1*b3*c1 + 2387825*a1*b3*c2
    - 196373*a1*b3*c3 - 3002258*a1*b3 - 1203190*a1*c1^2 + 4402450*a1*c1*c2 + 320494*a1*c1*c3
    - 2824970*a1*c1 + 991251*a1*c2^2 - 581586*a1*c2*c3 - 2647822*a1*c2 - 1572837*a1*c3^2
    + 1248124*a1*c3 + 1749016*a1 + 677424*a2^3 + 1440028*a2^2*a3 + 4029214*a2^2*b1 + 1172532*a2^2*b2
    + 1345072*a2^2*b3 - 1600906*a2^2*c1 + 3894572*a2^2*c2 + 3096370*a2^2*c3 - 4062626*a2^2
    - 762604*a2*a3^2 - 920314*a2*a3*b1 + 1055242*a2*a3*b2 - 2292116*a2*a3*b3 - 2845416*a2*a3*c1
    + 311460*a2*a3*c2 + 2398236*a2*a3*c3 - 1354848*a2*a3 + 1027091*a2*b1^2 - 201755*a2*b1*b2
    + 2481931*a2*b1*b3 - 6044112*a2*b1*c1 + 1189077*a2*b1*c2 + 639335*a2*b1*c3 - 2254968*a2*b1
    + 1649724*a2*b2^2 + 2591722*a2*b2*b3 - 5771479*a2*b2*c1 + 7989367*a2*b2*c2 + 2266199*a2*b2*c3
    - 4678811*a2*b2 + 191584*a2*b3^2 - 5341415*a2*b3*c1 - 1289945*a2*b3*c2 + 545533*a2*b3*c3
    - 3230537*a2*b3 + 1019411*a2*c1^2 + 123577*a2*c1*c2 + 1113215*a2*c1*c3 + 2723450*a2*c1
    + 7346648*a2*c2^2 + 3879686*a2*c2*c3 - 6768313*a2*c2 + 2349426*a2*c3^2 - 5852181*a2*c3
    + 3791587*a2 - 677424*a3^3 - 1107040*a3^2*b2 - 1354848*a3^2*b3 + 155756*a3^2*c1 - 2193568*a3^2*c2
    - 1784464*a3^2*c3 + 2461888*a3^2 - 93143*a3*b1^2 - 1016457*a3*b1*b2 - 93143*a3*b1*b3
    + 894394*a3*b1*c1 + 1580989*a3*b1*c2 - 1016457*a3*b1*c3 + 1109600*a3*b1 - 429616*a3*b2^2
    - 1354848*a3*b2*b3 + 907325*a3*b2*c1 - 995341*a3*b2*c2 - 2371305*a3*b2*c3 + 3230537*a3*b2
    - 677424*a3*b3^2 + 383809*a3*b3*c1 - 2266199*a3*b3*c2 - 1447991*a3*b3*c3 + 2802839*a3*b3
    - 1521687*a3*c1^2 + 2166645*a3*c1*c2 - 1033203*a3*c1*c3 - 169848*a3*c1 + 178500*a3*c2^2
    + 812958*a3*c2*c3 + 1494265*a3*c2 - 1171122*a3*c3^2 + 4649467*a3*c3 - 3478345*a3 - 275234*b1^3
    - 93143*b1^2*b2 - 93143*b1^2*b3 - 761928*b1^2*c1 + 691046*b1^2*c2 - 639416*b1^2*c3 + 825702*b1^2
    - 923314*b1*b2^2 + 766846*b1*b2*c1 - 1939771*b1*b2*c2 - 1016457*b1*b2*c3 + 2032914*b1*b2
    - 186286*b1*b3*c1 + 1173841*b1*b3*c2 - 93143*b1*b3*c3 + 186286*b1*b3 - 698154*b1*c1^2
    + 3602208*b1*c1*c2 - 1278832*b1*c1*c3 + 570724*b1*c1 + 1127859*b1*c2^2 + 581586*b1*c2*c3
    - 802448*b1*c2 - 546273*b1*c3^2 + 2202146*b1*c3 - 1749016*b1 + 908486*b2^2*c1 + 1311882*b2^2*c2
    - 493698*b2^2*c3 + 923314*b2^2 - 677424*b2*b3^2 + 476952*b2*b3*c1 - 1354848*b2*b3*c2
    - 1354848*b2*b3*c3 + 1354848*b2*b3 - 1649235*b2*c1^2 - 150937*b2*c1*c2 - 1033203*b2*c1*c3
    - 858804*b2*c1 + 1946340*b2*c2^2 - 1030362*b2*c2*c3 + 670855*b2*c2 - 1171122*b2*c3^2
    + 3358701*b2*c3 - 2617195*b2 - 409104*b3^2*c2 + 677424*b3^2 - 93143*b3*c1^2 + 2187433*b3*c1*c2
    - 93143*b3*c1*c3 - 290666*b3*c1 - 1356804*b3*c2^2 + 448776*b3*c2*c3 + 999215*b3*c2 + 1447991*b3*c3
    - 1447991*b3 - 211460*c1^3 + 670258*c1^2*c2 - 639416*c1^2*c3 + 2254246*c1^2 + 1082937*c1*c2^2
    + 2368464*c1*c2*c3 - 3623024*c1*c2 - 546273*c1*c3^2 + 2218892*c1*c3 - 625324*c1 + 182091*c2^3
    + 182091*c2^2*c3 - 1717395*c2^2 - 182091*c2*c3^2 - 340668*c2 - 182091*c3^3 + 1717395*c3^2
    - 3411276*c3 + 1875972

/-- The same polynomial `7503888 · R₀` as a combination, with positive integer coefficients, of
products of the variables and of the row forms `hA_r, hB_r, hC_r`, here free variables. -/
noncomputable def R0f (a1 a2 a3 b1 b2 b3 c1 c2 c3
    hA1 hA2 hA3 hB1 hB2 hB3 hC1 hC2 hC3 : ℝ) : ℝ :=
    1456728*a1*a1*a1 + 2013320*a1*a1*hA2 + 598056*a1*a2*hB3 + 1579034*a1*a2*hC2 + 3473960*a1*b1*hA2
    + 2685804*a1*b2*hA2 + 2434020*a1*b2*hC2 + 2516018*a1*b2*hC3 + 1343772*a1*c1*hA1 + 2403214*a1*c2*hA2
    + 1516050*a1*c2*hB3 + 1143210*a1*hA1*hC2 + 171772*a1*hA2 + 600426*a1*hA2*hC3 + 458510*a1*hB1*hB2
    + 1107060*a1*hB1*hC1 + 887164*a1*hB2*hB2 + 586070*a1*hC2 + 144558*a1*hC2*hC3 + 3545864*a2*a2*b1
    + 465904*a2*a2*hA2 + 379166*a2*a2*hB2 + 785210*a2*a2*hB3 + 1265228*a2*a3*hB1 + 167036*a2*a3*hB2
    + 195516*a2*b2*hA3 + 156124*a2*b3*hC1 + 1411196*a2*b3*hC2 + 1508330*a2*c1*hA2 + 3652960*a2*c1*hB2
    + 3787998*a2*c1*hB3 + 3141800*a2*c2*hA3 + 23330*a2*hA1*hA3 + 140962*a2*hA1*hC1 + 1210332*a2*hA2*hC2
    + 170546*a2*hA2*hC3 + 969852*a2*hA3*hC1 + 718448*a2*hB2*hB2 + 1054232*a2*hB3 + 150560*a2*hB3*hB3
    + 110264*a2*hC1*hC1 + 2289872*a2*hC2*hC3 + 63774*c1*hA1*hA1 + 44646*c1*hA1*hA2 + 1461634*c1*hA2
    + 1831800*c1*hA2*hB3 + 1805580*c2*c2*hC3 + 1330462*c2*hA1*hC1 + 1805580*c2*hA2*hC2 + 1266984*c2*hC1*hC3
    + 268320*c2*hC3*hC3 + 429616*hA1*hA2*hC2 + 93143*hA1*hB1*hC1 + 493698*hA2*hC1*hC2 + 677424*hA2*hC3*hC3
    + 182091*hC1*hC1*hC1

theorem R0f_nonneg (a1 a2 a3 b1 b2 b3 c1 c2 c3
    hA1 hA2 hA3 hB1 hB2 hB3 hC1 hC2 hC3 : ℝ)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hhA1 : 0 ≤ hA1) (hhA2 : 0 ≤ hA2) (hhA3 : 0 ≤ hA3) (hhB1 : 0 ≤ hB1) (hhB2 : 0 ≤ hB2)
    (hhB3 : 0 ≤ hB3) (hhC1 : 0 ≤ hC1) (hhC2 : 0 ≤ hC2) (hhC3 : 0 ≤ hC3) :
    0 ≤ R0f a1 a2 a3 b1 b2 b3 c1 c2 c3 hA1 hA2 hA3 hB1 hB2 hB3 hC1 hC2 hC3 := by
  unfold R0f
  positivity

theorem R0p_eq (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ) :
    R0p a1 a2 a3 b1 b2 b3 c1 c2 c3 = R0f a1 a2 a3 b1 b2 b3 c1 c2 c3
      (1 - (a1 + a2 + a3) - b1 - c1) (1 - (a1 + a2 + a3) - b2 - c2) (1 - (a1 + a2 + a3) - b3 - c3)
      (1 - (b1 + b2 + b3) - a1 - c1) (1 - (b1 + b2 + b3) - a2 - c2) (1 - (b1 + b2 + b3) - a3 - c3)
      (1 - (c1 + c2 + c3) - a1 - b1) (1 - (c1 + c2 + c3) - a2 - b2) (1 - (c1 + c2 + c3) - a3 - b3) := by
  unfold R0p R0f
  ring

theorem R0p_nonneg (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hA1 : 0 ≤ 1 - (a1 + a2 + a3) - b1 - c1) (hA2 : 0 ≤ 1 - (a1 + a2 + a3) - b2 - c2)
    (hA3 : 0 ≤ 1 - (a1 + a2 + a3) - b3 - c3) (hB1 : 0 ≤ 1 - (b1 + b2 + b3) - a1 - c1)
    (hB2 : 0 ≤ 1 - (b1 + b2 + b3) - a2 - c2) (hB3 : 0 ≤ 1 - (b1 + b2 + b3) - a3 - c3)
    (hC1 : 0 ≤ 1 - (c1 + c2 + c3) - a1 - b1) (hC2 : 0 ≤ 1 - (c1 + c2 + c3) - a2 - b2)
    (hC3 : 0 ≤ 1 - (c1 + c2 + c3) - a3 - b3) :
    0 ≤ R0p a1 a2 a3 b1 b2 b3 c1 c2 c3 := by
  rw [R0p_eq]
  exact R0f_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ha1 ha2 ha3 hb1 hb2 hb3 hc1 hc2 hc3
    hA1 hA2 hA3 hB1 hB2 hB3 hC1 hC2 hC3

/-- The polynomial `F`, where `ψ(x) = x/2 + x²/4 + x³/4`. -/
noncomputable def Fp (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ) : ℝ :=
    a1*b1 + a2*b2 + a3*b3 - a1*b2*((b1 + a2)/2 + (b1 + a2)^2/4 + (b1 + a2)^3/4) - a1*b3*((b1
    + a3)/2 + (b1 + a3)^2/4 + (b1 + a3)^3/4) - a2*b1*((b2 + a1)/2 + (b2 + a1)^2/4 + (b2
    + a1)^3/4) - a2*b3*((b2 + a3)/2 + (b2 + a3)^2/4 + (b2 + a3)^3/4) - a3*b1*((b3 + a1)/2
    + (b3 + a1)^2/4 + (b3 + a1)^3/4) - a3*b2*((b3 + a2)/2 + (b3 + a2)^2/4 + (b3 + a2)^3/4)
    + b1*c1 + b2*c2 + b3*c3 - b1*c2*((c1 + b2)/2 + (c1 + b2)^2/4 + (c1 + b2)^3/4) - b1*c3*((c1
    + b3)/2 + (c1 + b3)^2/4 + (c1 + b3)^3/4) - b2*c1*((c2 + b1)/2 + (c2 + b1)^2/4 + (c2
    + b1)^3/4) - b2*c3*((c2 + b3)/2 + (c2 + b3)^2/4 + (c2 + b3)^3/4) - b3*c1*((c3 + b1)/2
    + (c3 + b1)^2/4 + (c3 + b1)^3/4) - b3*c2*((c3 + b2)/2 + (c3 + b2)^2/4 + (c3 + b2)^3/4)
    + a1*c1 + a2*c2 + a3*c3 - a1*c2*((c1 + a2)/2 + (c1 + a2)^2/4 + (c1 + a2)^3/4) - a1*c3*((c1
    + a3)/2 + (c1 + a3)^2/4 + (c1 + a3)^3/4) - a2*c1*((c2 + a1)/2 + (c2 + a1)^2/4 + (c2
    + a1)^3/4) - a2*c3*((c2 + a3)/2 + (c2 + a3)^2/4 + (c2 + a3)^3/4) - a3*c1*((c3 + a1)/2
    + (c3 + a1)^2/4 + (c3 + a1)^3/4) - a3*c2*((c3 + a2)/2 + (c3 + a2)^2/4 + (c3 + a2)^3/4)
    - a1*b1*c1 - a1*b1*c2 - a1*b1*c3 - a1*b2*c1 - a1*b2*c2 - a1*b3*c1 - a1*b3*c3 - a2*b1*c1
    - a2*b1*c2 - a2*b2*c1 - a2*b2*c2 - a2*b2*c3 - a2*b3*c2 - a2*b3*c3 - a3*b1*c1 - a3*b1*c3
    - a3*b2*c2 - a3*b2*c3 - a3*b3*c1 - a3*b3*c2 - a3*b3*c3

set_option maxHeartbeats 20000000 in
/-- The symmetrisation identity `7503888 · F = Σ_g g·(a₁ b₁ · 7503888 R₀)` over the 36 elements
`g` of `S₃ (rows) × S₃ (letters)`. -/
theorem ident (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ) :
    7503888 * Fp a1 a2 a3 b1 b2 b3 c1 c2 c3 =
      a1 * b1 * R0p a1 a2 a3 b1 b2 b3 c1 c2 c3 + a1 * c1 * R0p a1 a2 a3 c1 c2 c3 b1 b2 b3
      + b1 * a1 * R0p b1 b2 b3 a1 a2 a3 c1 c2 c3 + b1 * c1 * R0p b1 b2 b3 c1 c2 c3 a1 a2 a3
      + c1 * a1 * R0p c1 c2 c3 a1 a2 a3 b1 b2 b3 + c1 * b1 * R0p c1 c2 c3 b1 b2 b3 a1 a2 a3
      + a1 * b1 * R0p a1 a3 a2 b1 b3 b2 c1 c3 c2 + a1 * c1 * R0p a1 a3 a2 c1 c3 c2 b1 b3 b2
      + b1 * a1 * R0p b1 b3 b2 a1 a3 a2 c1 c3 c2 + b1 * c1 * R0p b1 b3 b2 c1 c3 c2 a1 a3 a2
      + c1 * a1 * R0p c1 c3 c2 a1 a3 a2 b1 b3 b2 + c1 * b1 * R0p c1 c3 c2 b1 b3 b2 a1 a3 a2
      + a2 * b2 * R0p a2 a1 a3 b2 b1 b3 c2 c1 c3 + a2 * c2 * R0p a2 a1 a3 c2 c1 c3 b2 b1 b3
      + b2 * a2 * R0p b2 b1 b3 a2 a1 a3 c2 c1 c3 + b2 * c2 * R0p b2 b1 b3 c2 c1 c3 a2 a1 a3
      + c2 * a2 * R0p c2 c1 c3 a2 a1 a3 b2 b1 b3 + c2 * b2 * R0p c2 c1 c3 b2 b1 b3 a2 a1 a3
      + a2 * b2 * R0p a2 a3 a1 b2 b3 b1 c2 c3 c1 + a2 * c2 * R0p a2 a3 a1 c2 c3 c1 b2 b3 b1
      + b2 * a2 * R0p b2 b3 b1 a2 a3 a1 c2 c3 c1 + b2 * c2 * R0p b2 b3 b1 c2 c3 c1 a2 a3 a1
      + c2 * a2 * R0p c2 c3 c1 a2 a3 a1 b2 b3 b1 + c2 * b2 * R0p c2 c3 c1 b2 b3 b1 a2 a3 a1
      + a3 * b3 * R0p a3 a1 a2 b3 b1 b2 c3 c1 c2 + a3 * c3 * R0p a3 a1 a2 c3 c1 c2 b3 b1 b2
      + b3 * a3 * R0p b3 b1 b2 a3 a1 a2 c3 c1 c2 + b3 * c3 * R0p b3 b1 b2 c3 c1 c2 a3 a1 a2
      + c3 * a3 * R0p c3 c1 c2 a3 a1 a2 b3 b1 b2 + c3 * b3 * R0p c3 c1 c2 b3 b1 b2 a3 a1 a2
      + a3 * b3 * R0p a3 a2 a1 b3 b2 b1 c3 c2 c1 + a3 * c3 * R0p a3 a2 a1 c3 c2 c1 b3 b2 b1
      + b3 * a3 * R0p b3 b2 b1 a3 a2 a1 c3 c2 c1 + b3 * c3 * R0p b3 b2 b1 c3 c2 c1 a3 a2 a1
      + c3 * a3 * R0p c3 c2 c1 a3 a2 a1 b3 b2 b1 + c3 * b3 * R0p c3 c2 c1 b3 b2 b1 a3 a2 a1 := by
  unfold Fp R0p
  ring

set_option maxHeartbeats 4000000 in
theorem F_nonneg (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hA1 : 0 ≤ 1 - (a1 + a2 + a3) - b1 - c1) (hA2 : 0 ≤ 1 - (a1 + a2 + a3) - b2 - c2)
    (hA3 : 0 ≤ 1 - (a1 + a2 + a3) - b3 - c3) (hB1 : 0 ≤ 1 - (b1 + b2 + b3) - a1 - c1)
    (hB2 : 0 ≤ 1 - (b1 + b2 + b3) - a2 - c2) (hB3 : 0 ≤ 1 - (b1 + b2 + b3) - a3 - c3)
    (hC1 : 0 ≤ 1 - (c1 + c2 + c3) - a1 - b1) (hC2 : 0 ≤ 1 - (c1 + c2 + c3) - a2 - b2)
    (hC3 : 0 ≤ 1 - (c1 + c2 + c3) - a3 - b3) :
    0 ≤ Fp a1 a2 a3 b1 b2 b3 c1 c2 c3 := by
  have g0 : 0 ≤ R0p a1 a2 a3 b1 b2 b3 c1 c2 c3 :=
    R0p_nonneg a1 a2 a3 b1 b2 b3 c1 c2 c3
      ha1 ha2 ha3 hb1 hb2 hb3 hc1 hc2 hc3
      (hA1.trans_eq (by ring)) (hA2.trans_eq (by ring)) (hA3.trans_eq (by ring))
      (hB1.trans_eq (by ring)) (hB2.trans_eq (by ring)) (hB3.trans_eq (by ring))
      (hC1.trans_eq (by ring)) (hC2.trans_eq (by ring)) (hC3.trans_eq (by ring))
  have g1 : 0 ≤ R0p a1 a2 a3 c1 c2 c3 b1 b2 b3 :=
    R0p_nonneg a1 a2 a3 c1 c2 c3 b1 b2 b3
      ha1 ha2 ha3 hc1 hc2 hc3 hb1 hb2 hb3
      (hA1.trans_eq (by ring)) (hA2.trans_eq (by ring)) (hA3.trans_eq (by ring))
      (hC1.trans_eq (by ring)) (hC2.trans_eq (by ring)) (hC3.trans_eq (by ring))
      (hB1.trans_eq (by ring)) (hB2.trans_eq (by ring)) (hB3.trans_eq (by ring))
  have g2 : 0 ≤ R0p b1 b2 b3 a1 a2 a3 c1 c2 c3 :=
    R0p_nonneg b1 b2 b3 a1 a2 a3 c1 c2 c3
      hb1 hb2 hb3 ha1 ha2 ha3 hc1 hc2 hc3
      (hB1.trans_eq (by ring)) (hB2.trans_eq (by ring)) (hB3.trans_eq (by ring))
      (hA1.trans_eq (by ring)) (hA2.trans_eq (by ring)) (hA3.trans_eq (by ring))
      (hC1.trans_eq (by ring)) (hC2.trans_eq (by ring)) (hC3.trans_eq (by ring))
  have g3 : 0 ≤ R0p b1 b2 b3 c1 c2 c3 a1 a2 a3 :=
    R0p_nonneg b1 b2 b3 c1 c2 c3 a1 a2 a3
      hb1 hb2 hb3 hc1 hc2 hc3 ha1 ha2 ha3
      (hB1.trans_eq (by ring)) (hB2.trans_eq (by ring)) (hB3.trans_eq (by ring))
      (hC1.trans_eq (by ring)) (hC2.trans_eq (by ring)) (hC3.trans_eq (by ring))
      (hA1.trans_eq (by ring)) (hA2.trans_eq (by ring)) (hA3.trans_eq (by ring))
  have g4 : 0 ≤ R0p c1 c2 c3 a1 a2 a3 b1 b2 b3 :=
    R0p_nonneg c1 c2 c3 a1 a2 a3 b1 b2 b3
      hc1 hc2 hc3 ha1 ha2 ha3 hb1 hb2 hb3
      (hC1.trans_eq (by ring)) (hC2.trans_eq (by ring)) (hC3.trans_eq (by ring))
      (hA1.trans_eq (by ring)) (hA2.trans_eq (by ring)) (hA3.trans_eq (by ring))
      (hB1.trans_eq (by ring)) (hB2.trans_eq (by ring)) (hB3.trans_eq (by ring))
  have g5 : 0 ≤ R0p c1 c2 c3 b1 b2 b3 a1 a2 a3 :=
    R0p_nonneg c1 c2 c3 b1 b2 b3 a1 a2 a3
      hc1 hc2 hc3 hb1 hb2 hb3 ha1 ha2 ha3
      (hC1.trans_eq (by ring)) (hC2.trans_eq (by ring)) (hC3.trans_eq (by ring))
      (hB1.trans_eq (by ring)) (hB2.trans_eq (by ring)) (hB3.trans_eq (by ring))
      (hA1.trans_eq (by ring)) (hA2.trans_eq (by ring)) (hA3.trans_eq (by ring))
  have g6 : 0 ≤ R0p a1 a3 a2 b1 b3 b2 c1 c3 c2 :=
    R0p_nonneg a1 a3 a2 b1 b3 b2 c1 c3 c2
      ha1 ha3 ha2 hb1 hb3 hb2 hc1 hc3 hc2
      (hA1.trans_eq (by ring)) (hA3.trans_eq (by ring)) (hA2.trans_eq (by ring))
      (hB1.trans_eq (by ring)) (hB3.trans_eq (by ring)) (hB2.trans_eq (by ring))
      (hC1.trans_eq (by ring)) (hC3.trans_eq (by ring)) (hC2.trans_eq (by ring))
  have g7 : 0 ≤ R0p a1 a3 a2 c1 c3 c2 b1 b3 b2 :=
    R0p_nonneg a1 a3 a2 c1 c3 c2 b1 b3 b2
      ha1 ha3 ha2 hc1 hc3 hc2 hb1 hb3 hb2
      (hA1.trans_eq (by ring)) (hA3.trans_eq (by ring)) (hA2.trans_eq (by ring))
      (hC1.trans_eq (by ring)) (hC3.trans_eq (by ring)) (hC2.trans_eq (by ring))
      (hB1.trans_eq (by ring)) (hB3.trans_eq (by ring)) (hB2.trans_eq (by ring))
  have g8 : 0 ≤ R0p b1 b3 b2 a1 a3 a2 c1 c3 c2 :=
    R0p_nonneg b1 b3 b2 a1 a3 a2 c1 c3 c2
      hb1 hb3 hb2 ha1 ha3 ha2 hc1 hc3 hc2
      (hB1.trans_eq (by ring)) (hB3.trans_eq (by ring)) (hB2.trans_eq (by ring))
      (hA1.trans_eq (by ring)) (hA3.trans_eq (by ring)) (hA2.trans_eq (by ring))
      (hC1.trans_eq (by ring)) (hC3.trans_eq (by ring)) (hC2.trans_eq (by ring))
  have g9 : 0 ≤ R0p b1 b3 b2 c1 c3 c2 a1 a3 a2 :=
    R0p_nonneg b1 b3 b2 c1 c3 c2 a1 a3 a2
      hb1 hb3 hb2 hc1 hc3 hc2 ha1 ha3 ha2
      (hB1.trans_eq (by ring)) (hB3.trans_eq (by ring)) (hB2.trans_eq (by ring))
      (hC1.trans_eq (by ring)) (hC3.trans_eq (by ring)) (hC2.trans_eq (by ring))
      (hA1.trans_eq (by ring)) (hA3.trans_eq (by ring)) (hA2.trans_eq (by ring))
  have g10 : 0 ≤ R0p c1 c3 c2 a1 a3 a2 b1 b3 b2 :=
    R0p_nonneg c1 c3 c2 a1 a3 a2 b1 b3 b2
      hc1 hc3 hc2 ha1 ha3 ha2 hb1 hb3 hb2
      (hC1.trans_eq (by ring)) (hC3.trans_eq (by ring)) (hC2.trans_eq (by ring))
      (hA1.trans_eq (by ring)) (hA3.trans_eq (by ring)) (hA2.trans_eq (by ring))
      (hB1.trans_eq (by ring)) (hB3.trans_eq (by ring)) (hB2.trans_eq (by ring))
  have g11 : 0 ≤ R0p c1 c3 c2 b1 b3 b2 a1 a3 a2 :=
    R0p_nonneg c1 c3 c2 b1 b3 b2 a1 a3 a2
      hc1 hc3 hc2 hb1 hb3 hb2 ha1 ha3 ha2
      (hC1.trans_eq (by ring)) (hC3.trans_eq (by ring)) (hC2.trans_eq (by ring))
      (hB1.trans_eq (by ring)) (hB3.trans_eq (by ring)) (hB2.trans_eq (by ring))
      (hA1.trans_eq (by ring)) (hA3.trans_eq (by ring)) (hA2.trans_eq (by ring))
  have g12 : 0 ≤ R0p a2 a1 a3 b2 b1 b3 c2 c1 c3 :=
    R0p_nonneg a2 a1 a3 b2 b1 b3 c2 c1 c3
      ha2 ha1 ha3 hb2 hb1 hb3 hc2 hc1 hc3
      (hA2.trans_eq (by ring)) (hA1.trans_eq (by ring)) (hA3.trans_eq (by ring))
      (hB2.trans_eq (by ring)) (hB1.trans_eq (by ring)) (hB3.trans_eq (by ring))
      (hC2.trans_eq (by ring)) (hC1.trans_eq (by ring)) (hC3.trans_eq (by ring))
  have g13 : 0 ≤ R0p a2 a1 a3 c2 c1 c3 b2 b1 b3 :=
    R0p_nonneg a2 a1 a3 c2 c1 c3 b2 b1 b3
      ha2 ha1 ha3 hc2 hc1 hc3 hb2 hb1 hb3
      (hA2.trans_eq (by ring)) (hA1.trans_eq (by ring)) (hA3.trans_eq (by ring))
      (hC2.trans_eq (by ring)) (hC1.trans_eq (by ring)) (hC3.trans_eq (by ring))
      (hB2.trans_eq (by ring)) (hB1.trans_eq (by ring)) (hB3.trans_eq (by ring))
  have g14 : 0 ≤ R0p b2 b1 b3 a2 a1 a3 c2 c1 c3 :=
    R0p_nonneg b2 b1 b3 a2 a1 a3 c2 c1 c3
      hb2 hb1 hb3 ha2 ha1 ha3 hc2 hc1 hc3
      (hB2.trans_eq (by ring)) (hB1.trans_eq (by ring)) (hB3.trans_eq (by ring))
      (hA2.trans_eq (by ring)) (hA1.trans_eq (by ring)) (hA3.trans_eq (by ring))
      (hC2.trans_eq (by ring)) (hC1.trans_eq (by ring)) (hC3.trans_eq (by ring))
  have g15 : 0 ≤ R0p b2 b1 b3 c2 c1 c3 a2 a1 a3 :=
    R0p_nonneg b2 b1 b3 c2 c1 c3 a2 a1 a3
      hb2 hb1 hb3 hc2 hc1 hc3 ha2 ha1 ha3
      (hB2.trans_eq (by ring)) (hB1.trans_eq (by ring)) (hB3.trans_eq (by ring))
      (hC2.trans_eq (by ring)) (hC1.trans_eq (by ring)) (hC3.trans_eq (by ring))
      (hA2.trans_eq (by ring)) (hA1.trans_eq (by ring)) (hA3.trans_eq (by ring))
  have g16 : 0 ≤ R0p c2 c1 c3 a2 a1 a3 b2 b1 b3 :=
    R0p_nonneg c2 c1 c3 a2 a1 a3 b2 b1 b3
      hc2 hc1 hc3 ha2 ha1 ha3 hb2 hb1 hb3
      (hC2.trans_eq (by ring)) (hC1.trans_eq (by ring)) (hC3.trans_eq (by ring))
      (hA2.trans_eq (by ring)) (hA1.trans_eq (by ring)) (hA3.trans_eq (by ring))
      (hB2.trans_eq (by ring)) (hB1.trans_eq (by ring)) (hB3.trans_eq (by ring))
  have g17 : 0 ≤ R0p c2 c1 c3 b2 b1 b3 a2 a1 a3 :=
    R0p_nonneg c2 c1 c3 b2 b1 b3 a2 a1 a3
      hc2 hc1 hc3 hb2 hb1 hb3 ha2 ha1 ha3
      (hC2.trans_eq (by ring)) (hC1.trans_eq (by ring)) (hC3.trans_eq (by ring))
      (hB2.trans_eq (by ring)) (hB1.trans_eq (by ring)) (hB3.trans_eq (by ring))
      (hA2.trans_eq (by ring)) (hA1.trans_eq (by ring)) (hA3.trans_eq (by ring))
  have g18 : 0 ≤ R0p a2 a3 a1 b2 b3 b1 c2 c3 c1 :=
    R0p_nonneg a2 a3 a1 b2 b3 b1 c2 c3 c1
      ha2 ha3 ha1 hb2 hb3 hb1 hc2 hc3 hc1
      (hA2.trans_eq (by ring)) (hA3.trans_eq (by ring)) (hA1.trans_eq (by ring))
      (hB2.trans_eq (by ring)) (hB3.trans_eq (by ring)) (hB1.trans_eq (by ring))
      (hC2.trans_eq (by ring)) (hC3.trans_eq (by ring)) (hC1.trans_eq (by ring))
  have g19 : 0 ≤ R0p a2 a3 a1 c2 c3 c1 b2 b3 b1 :=
    R0p_nonneg a2 a3 a1 c2 c3 c1 b2 b3 b1
      ha2 ha3 ha1 hc2 hc3 hc1 hb2 hb3 hb1
      (hA2.trans_eq (by ring)) (hA3.trans_eq (by ring)) (hA1.trans_eq (by ring))
      (hC2.trans_eq (by ring)) (hC3.trans_eq (by ring)) (hC1.trans_eq (by ring))
      (hB2.trans_eq (by ring)) (hB3.trans_eq (by ring)) (hB1.trans_eq (by ring))
  have g20 : 0 ≤ R0p b2 b3 b1 a2 a3 a1 c2 c3 c1 :=
    R0p_nonneg b2 b3 b1 a2 a3 a1 c2 c3 c1
      hb2 hb3 hb1 ha2 ha3 ha1 hc2 hc3 hc1
      (hB2.trans_eq (by ring)) (hB3.trans_eq (by ring)) (hB1.trans_eq (by ring))
      (hA2.trans_eq (by ring)) (hA3.trans_eq (by ring)) (hA1.trans_eq (by ring))
      (hC2.trans_eq (by ring)) (hC3.trans_eq (by ring)) (hC1.trans_eq (by ring))
  have g21 : 0 ≤ R0p b2 b3 b1 c2 c3 c1 a2 a3 a1 :=
    R0p_nonneg b2 b3 b1 c2 c3 c1 a2 a3 a1
      hb2 hb3 hb1 hc2 hc3 hc1 ha2 ha3 ha1
      (hB2.trans_eq (by ring)) (hB3.trans_eq (by ring)) (hB1.trans_eq (by ring))
      (hC2.trans_eq (by ring)) (hC3.trans_eq (by ring)) (hC1.trans_eq (by ring))
      (hA2.trans_eq (by ring)) (hA3.trans_eq (by ring)) (hA1.trans_eq (by ring))
  have g22 : 0 ≤ R0p c2 c3 c1 a2 a3 a1 b2 b3 b1 :=
    R0p_nonneg c2 c3 c1 a2 a3 a1 b2 b3 b1
      hc2 hc3 hc1 ha2 ha3 ha1 hb2 hb3 hb1
      (hC2.trans_eq (by ring)) (hC3.trans_eq (by ring)) (hC1.trans_eq (by ring))
      (hA2.trans_eq (by ring)) (hA3.trans_eq (by ring)) (hA1.trans_eq (by ring))
      (hB2.trans_eq (by ring)) (hB3.trans_eq (by ring)) (hB1.trans_eq (by ring))
  have g23 : 0 ≤ R0p c2 c3 c1 b2 b3 b1 a2 a3 a1 :=
    R0p_nonneg c2 c3 c1 b2 b3 b1 a2 a3 a1
      hc2 hc3 hc1 hb2 hb3 hb1 ha2 ha3 ha1
      (hC2.trans_eq (by ring)) (hC3.trans_eq (by ring)) (hC1.trans_eq (by ring))
      (hB2.trans_eq (by ring)) (hB3.trans_eq (by ring)) (hB1.trans_eq (by ring))
      (hA2.trans_eq (by ring)) (hA3.trans_eq (by ring)) (hA1.trans_eq (by ring))
  have g24 : 0 ≤ R0p a3 a1 a2 b3 b1 b2 c3 c1 c2 :=
    R0p_nonneg a3 a1 a2 b3 b1 b2 c3 c1 c2
      ha3 ha1 ha2 hb3 hb1 hb2 hc3 hc1 hc2
      (hA3.trans_eq (by ring)) (hA1.trans_eq (by ring)) (hA2.trans_eq (by ring))
      (hB3.trans_eq (by ring)) (hB1.trans_eq (by ring)) (hB2.trans_eq (by ring))
      (hC3.trans_eq (by ring)) (hC1.trans_eq (by ring)) (hC2.trans_eq (by ring))
  have g25 : 0 ≤ R0p a3 a1 a2 c3 c1 c2 b3 b1 b2 :=
    R0p_nonneg a3 a1 a2 c3 c1 c2 b3 b1 b2
      ha3 ha1 ha2 hc3 hc1 hc2 hb3 hb1 hb2
      (hA3.trans_eq (by ring)) (hA1.trans_eq (by ring)) (hA2.trans_eq (by ring))
      (hC3.trans_eq (by ring)) (hC1.trans_eq (by ring)) (hC2.trans_eq (by ring))
      (hB3.trans_eq (by ring)) (hB1.trans_eq (by ring)) (hB2.trans_eq (by ring))
  have g26 : 0 ≤ R0p b3 b1 b2 a3 a1 a2 c3 c1 c2 :=
    R0p_nonneg b3 b1 b2 a3 a1 a2 c3 c1 c2
      hb3 hb1 hb2 ha3 ha1 ha2 hc3 hc1 hc2
      (hB3.trans_eq (by ring)) (hB1.trans_eq (by ring)) (hB2.trans_eq (by ring))
      (hA3.trans_eq (by ring)) (hA1.trans_eq (by ring)) (hA2.trans_eq (by ring))
      (hC3.trans_eq (by ring)) (hC1.trans_eq (by ring)) (hC2.trans_eq (by ring))
  have g27 : 0 ≤ R0p b3 b1 b2 c3 c1 c2 a3 a1 a2 :=
    R0p_nonneg b3 b1 b2 c3 c1 c2 a3 a1 a2
      hb3 hb1 hb2 hc3 hc1 hc2 ha3 ha1 ha2
      (hB3.trans_eq (by ring)) (hB1.trans_eq (by ring)) (hB2.trans_eq (by ring))
      (hC3.trans_eq (by ring)) (hC1.trans_eq (by ring)) (hC2.trans_eq (by ring))
      (hA3.trans_eq (by ring)) (hA1.trans_eq (by ring)) (hA2.trans_eq (by ring))
  have g28 : 0 ≤ R0p c3 c1 c2 a3 a1 a2 b3 b1 b2 :=
    R0p_nonneg c3 c1 c2 a3 a1 a2 b3 b1 b2
      hc3 hc1 hc2 ha3 ha1 ha2 hb3 hb1 hb2
      (hC3.trans_eq (by ring)) (hC1.trans_eq (by ring)) (hC2.trans_eq (by ring))
      (hA3.trans_eq (by ring)) (hA1.trans_eq (by ring)) (hA2.trans_eq (by ring))
      (hB3.trans_eq (by ring)) (hB1.trans_eq (by ring)) (hB2.trans_eq (by ring))
  have g29 : 0 ≤ R0p c3 c1 c2 b3 b1 b2 a3 a1 a2 :=
    R0p_nonneg c3 c1 c2 b3 b1 b2 a3 a1 a2
      hc3 hc1 hc2 hb3 hb1 hb2 ha3 ha1 ha2
      (hC3.trans_eq (by ring)) (hC1.trans_eq (by ring)) (hC2.trans_eq (by ring))
      (hB3.trans_eq (by ring)) (hB1.trans_eq (by ring)) (hB2.trans_eq (by ring))
      (hA3.trans_eq (by ring)) (hA1.trans_eq (by ring)) (hA2.trans_eq (by ring))
  have g30 : 0 ≤ R0p a3 a2 a1 b3 b2 b1 c3 c2 c1 :=
    R0p_nonneg a3 a2 a1 b3 b2 b1 c3 c2 c1
      ha3 ha2 ha1 hb3 hb2 hb1 hc3 hc2 hc1
      (hA3.trans_eq (by ring)) (hA2.trans_eq (by ring)) (hA1.trans_eq (by ring))
      (hB3.trans_eq (by ring)) (hB2.trans_eq (by ring)) (hB1.trans_eq (by ring))
      (hC3.trans_eq (by ring)) (hC2.trans_eq (by ring)) (hC1.trans_eq (by ring))
  have g31 : 0 ≤ R0p a3 a2 a1 c3 c2 c1 b3 b2 b1 :=
    R0p_nonneg a3 a2 a1 c3 c2 c1 b3 b2 b1
      ha3 ha2 ha1 hc3 hc2 hc1 hb3 hb2 hb1
      (hA3.trans_eq (by ring)) (hA2.trans_eq (by ring)) (hA1.trans_eq (by ring))
      (hC3.trans_eq (by ring)) (hC2.trans_eq (by ring)) (hC1.trans_eq (by ring))
      (hB3.trans_eq (by ring)) (hB2.trans_eq (by ring)) (hB1.trans_eq (by ring))
  have g32 : 0 ≤ R0p b3 b2 b1 a3 a2 a1 c3 c2 c1 :=
    R0p_nonneg b3 b2 b1 a3 a2 a1 c3 c2 c1
      hb3 hb2 hb1 ha3 ha2 ha1 hc3 hc2 hc1
      (hB3.trans_eq (by ring)) (hB2.trans_eq (by ring)) (hB1.trans_eq (by ring))
      (hA3.trans_eq (by ring)) (hA2.trans_eq (by ring)) (hA1.trans_eq (by ring))
      (hC3.trans_eq (by ring)) (hC2.trans_eq (by ring)) (hC1.trans_eq (by ring))
  have g33 : 0 ≤ R0p b3 b2 b1 c3 c2 c1 a3 a2 a1 :=
    R0p_nonneg b3 b2 b1 c3 c2 c1 a3 a2 a1
      hb3 hb2 hb1 hc3 hc2 hc1 ha3 ha2 ha1
      (hB3.trans_eq (by ring)) (hB2.trans_eq (by ring)) (hB1.trans_eq (by ring))
      (hC3.trans_eq (by ring)) (hC2.trans_eq (by ring)) (hC1.trans_eq (by ring))
      (hA3.trans_eq (by ring)) (hA2.trans_eq (by ring)) (hA1.trans_eq (by ring))
  have g34 : 0 ≤ R0p c3 c2 c1 a3 a2 a1 b3 b2 b1 :=
    R0p_nonneg c3 c2 c1 a3 a2 a1 b3 b2 b1
      hc3 hc2 hc1 ha3 ha2 ha1 hb3 hb2 hb1
      (hC3.trans_eq (by ring)) (hC2.trans_eq (by ring)) (hC1.trans_eq (by ring))
      (hA3.trans_eq (by ring)) (hA2.trans_eq (by ring)) (hA1.trans_eq (by ring))
      (hB3.trans_eq (by ring)) (hB2.trans_eq (by ring)) (hB1.trans_eq (by ring))
  have g35 : 0 ≤ R0p c3 c2 c1 b3 b2 b1 a3 a2 a1 :=
    R0p_nonneg c3 c2 c1 b3 b2 b1 a3 a2 a1
      hc3 hc2 hc1 hb3 hb2 hb1 ha3 ha2 ha1
      (hC3.trans_eq (by ring)) (hC2.trans_eq (by ring)) (hC1.trans_eq (by ring))
      (hB3.trans_eq (by ring)) (hB2.trans_eq (by ring)) (hB1.trans_eq (by ring))
      (hA3.trans_eq (by ring)) (hA2.trans_eq (by ring)) (hA1.trans_eq (by ring))
  have hsum : 0 ≤ 7503888 * Fp a1 a2 a3 b1 b2 b3 c1 c2 c3 := by
    rw [ident a1 a2 a3 b1 b2 b3 c1 c2 c3]
    exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg ha1 hb1) g0)
      (mul_nonneg (mul_nonneg ha1 hc1) g1))
      (mul_nonneg (mul_nonneg hb1 ha1) g2))
      (mul_nonneg (mul_nonneg hb1 hc1) g3))
      (mul_nonneg (mul_nonneg hc1 ha1) g4))
      (mul_nonneg (mul_nonneg hc1 hb1) g5))
      (mul_nonneg (mul_nonneg ha1 hb1) g6))
      (mul_nonneg (mul_nonneg ha1 hc1) g7))
      (mul_nonneg (mul_nonneg hb1 ha1) g8))
      (mul_nonneg (mul_nonneg hb1 hc1) g9))
      (mul_nonneg (mul_nonneg hc1 ha1) g10))
      (mul_nonneg (mul_nonneg hc1 hb1) g11))
      (mul_nonneg (mul_nonneg ha2 hb2) g12))
      (mul_nonneg (mul_nonneg ha2 hc2) g13))
      (mul_nonneg (mul_nonneg hb2 ha2) g14))
      (mul_nonneg (mul_nonneg hb2 hc2) g15))
      (mul_nonneg (mul_nonneg hc2 ha2) g16))
      (mul_nonneg (mul_nonneg hc2 hb2) g17))
      (mul_nonneg (mul_nonneg ha2 hb2) g18))
      (mul_nonneg (mul_nonneg ha2 hc2) g19))
      (mul_nonneg (mul_nonneg hb2 ha2) g20))
      (mul_nonneg (mul_nonneg hb2 hc2) g21))
      (mul_nonneg (mul_nonneg hc2 ha2) g22))
      (mul_nonneg (mul_nonneg hc2 hb2) g23))
      (mul_nonneg (mul_nonneg ha3 hb3) g24))
      (mul_nonneg (mul_nonneg ha3 hc3) g25))
      (mul_nonneg (mul_nonneg hb3 ha3) g26))
      (mul_nonneg (mul_nonneg hb3 hc3) g27))
      (mul_nonneg (mul_nonneg hc3 ha3) g28))
      (mul_nonneg (mul_nonneg hc3 hb3) g29))
      (mul_nonneg (mul_nonneg ha3 hb3) g30))
      (mul_nonneg (mul_nonneg ha3 hc3) g31))
      (mul_nonneg (mul_nonneg hb3 ha3) g32))
      (mul_nonneg (mul_nonneg hb3 hc3) g33))
      (mul_nonneg (mul_nonneg hc3 ha3) g34))
      (mul_nonneg (mul_nonneg hc3 hb3) g35))
  exact (mul_nonneg_iff_of_pos_left (by norm_num)).1 hsum

/-- Pair bound: for `0 ≤ s = u + v ≤ 1`, `2xy/(2 - u - v) ≤ xy (1 + ψ(s))`, because
`(2 - s)(1 + ψ(s)) = 2 + s³(1 - s)/4`. -/
theorem pair_le (x y u v : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h1 : u + v ≤ 1) :
    2 * x * y / (2 - u - v) ≤
      x * y * (1 + ((u + v) / 2 + (u + v) ^ 2 / 4 + (u + v) ^ 3 / 4)) := by
  have hpos : 0 < 2 - u - v := by linarith
  have hs : 0 ≤ u + v := by linarith
  have key : 0 ≤ x * y * ((u + v) ^ 3 * (1 - (u + v))) :=
    mul_nonneg (mul_nonneg hx hy) (mul_nonneg (pow_nonneg hs 3) (by linarith))
  rw [div_le_iff₀ hpos]
  nlinarith [key]

/-- Triple bound: if `0 < D ≤ 3` and `0 < p, q, r ≤ 2`, then `x ≤ x / D · (2/p + 2/q + 2/r)` for
`x ≥ 0`. -/
theorem triple_ge (x D p q r : ℝ) (hx : 0 ≤ x) (hD : 0 < D) (hD3 : D ≤ 3)
    (hp : 0 < p) (hp2 : p ≤ 2) (hq : 0 < q) (hq2 : q ≤ 2) (hr : 0 < r) (hr2 : r ≤ 2) :
    x ≤ x / D * (2 / p + 2 / q + 2 / r) := by
  have e1 : 1 ≤ 2 / p := by rw [le_div_iff₀ hp]; linarith
  have e2 : 1 ≤ 2 / q := by rw [le_div_iff₀ hq]; linarith
  have e3 : 1 ≤ 2 / r := by rw [le_div_iff₀ hr]; linarith
  have hxD : x / 3 ≤ x / D := div_le_div_of_nonneg_left hx hD hD3
  have h0 : 0 ≤ x / D := div_nonneg hx hD.le
  calc x = x / 3 * 3 := by ring
    _ ≤ x / D * (2 / p + 2 / q + 2 / r) := mul_le_mul hxD (by linarith) (by norm_num) h0


open OMA.S_mo_210236_c2 in
/-- Part (A): the counterexample `a = b = c = (2/5, 1/10, 2/5)`, where `L = 29/150 > 1/1000 = R`. -/
theorem partA :
    ∃ a b c : Fin 3 → ℝ, PostHyp a b c ∧ DenomsPos a b c ∧ rhs a b c < lhs a b c := by
  refine ⟨![2/5, 1/10, 2/5], ![2/5, 1/10, 2/5], ![2/5, 1/10, 2/5],
    ⟨fun r => ?_, ?_, ?_, ?_⟩, ⟨fun i j _ => ?_, fun i j k _ _ _ => ?_⟩, ?_⟩
  · fin_cases r <;> norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  · norm_num [Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  · norm_num [Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  · norm_num [Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  · fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  · fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  · simp only [lhs, rhs, Fin.sum_univ_three, ne_eq, Fin.reduceEq, not_true_eq_false,
      not_false_eq_true, if_true, if_false, and_true, true_and, and_false, false_and, add_zero,
      zero_add]
    norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

set_option maxHeartbeats 4000000 in
open OMA.S_mo_210236_c2 in
/-- Part (B): under all the asker's assumptions, `lhs ≤ rhs`. -/
theorem partB (a b c : Fin 3 → ℝ) (hP : PostHyp a b c) (hR : RowHyp a b c) :
    lhs a b c ≤ rhs a b c := by
  obtain ⟨hnn, hsa, hsb, hsc⟩ := hP
  obtain ⟨ha0, hb0, hc0⟩ := hnn 0
  obtain ⟨ha1, hb1, hc1⟩ := hnn 1
  obtain ⟨ha2, hb2, hc2⟩ := hnn 2
  obtain ⟨hA0, hB0, hC0⟩ := hR 0
  obtain ⟨hA1, hB1, hC1⟩ := hR 1
  obtain ⟨hA2, hB2, hC2⟩ := hR 2
  simp only [Fin.sum_univ_three] at hsa hsb hsc hA0 hB0 hC0 hA1 hB1 hC1 hA2 hB2 hC2
  simp only [lhs, rhs, Fin.sum_univ_three, ne_eq, Fin.reduceEq, not_true_eq_false,
    not_false_eq_true, if_true, if_false, and_true, true_and, and_false, false_and, add_zero,
    zero_add]
  have hF := F_nonneg (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) (c 0) (c 1) (c 2)
    ha0 ha1 ha2 hb0 hb1 hb2 hc0 hc1 hc2
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  unfold Fp at hF
  -- pair terms
  have p1 := pair_le (a 0) (b 1) (b 0) (a 1) ha0 hb1 hb0 ha1 (by linarith)
  have p2 := pair_le (a 0) (b 2) (b 0) (a 2) ha0 hb2 hb0 ha2 (by linarith)
  have p3 := pair_le (a 1) (b 0) (b 1) (a 0) ha1 hb0 hb1 ha0 (by linarith)
  have p4 := pair_le (a 1) (b 2) (b 1) (a 2) ha1 hb2 hb1 ha2 (by linarith)
  have p5 := pair_le (a 2) (b 0) (b 2) (a 0) ha2 hb0 hb2 ha0 (by linarith)
  have p6 := pair_le (a 2) (b 1) (b 2) (a 1) ha2 hb1 hb2 ha1 (by linarith)
  have q1 := pair_le (b 0) (c 1) (c 0) (b 1) hb0 hc1 hc0 hb1 (by linarith)
  have q2 := pair_le (b 0) (c 2) (c 0) (b 2) hb0 hc2 hc0 hb2 (by linarith)
  have q3 := pair_le (b 1) (c 0) (c 1) (b 0) hb1 hc0 hc1 hb0 (by linarith)
  have q4 := pair_le (b 1) (c 2) (c 1) (b 2) hb1 hc2 hc1 hb2 (by linarith)
  have q5 := pair_le (b 2) (c 0) (c 2) (b 0) hb2 hc0 hc2 hb0 (by linarith)
  have q6 := pair_le (b 2) (c 1) (c 2) (b 1) hb2 hc1 hc2 hb1 (by linarith)
  have r1 := pair_le (a 0) (c 1) (c 0) (a 1) ha0 hc1 hc0 ha1 (by linarith)
  have r2 := pair_le (a 0) (c 2) (c 0) (a 2) ha0 hc2 hc0 ha2 (by linarith)
  have r3 := pair_le (a 1) (c 0) (c 1) (a 0) ha1 hc0 hc1 ha0 (by linarith)
  have r4 := pair_le (a 1) (c 2) (c 1) (a 2) ha1 hc2 hc1 ha2 (by linarith)
  have r5 := pair_le (a 2) (c 0) (c 2) (a 0) ha2 hc0 hc2 ha0 (by linarith)
  have r6 := pair_le (a 2) (c 1) (c 2) (a 1) ha2 hc1 hc2 ha1 (by linarith)
  -- triple terms
  have t1 := triple_ge (a 0 * b 1 * c 2) (3 - b 0 - c 0 - a 1 - c 1 - a 2 - b 2)
    (2 - b 2 - c 1) (2 - a 2 - c 0) (2 - a 1 - b 0) (by positivity) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have t2 := triple_ge (a 0 * b 2 * c 1) (3 - b 0 - c 0 - a 2 - c 2 - a 1 - b 1)
    (2 - b 1 - c 2) (2 - a 1 - c 0) (2 - a 2 - b 0) (by positivity) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have t3 := triple_ge (a 1 * b 0 * c 2) (3 - b 1 - c 1 - a 0 - c 0 - a 2 - b 2)
    (2 - b 2 - c 0) (2 - a 2 - c 1) (2 - a 0 - b 1) (by positivity) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have t4 := triple_ge (a 1 * b 2 * c 0) (3 - b 1 - c 1 - a 2 - c 2 - a 0 - b 0)
    (2 - b 0 - c 2) (2 - a 0 - c 1) (2 - a 2 - b 1) (by positivity) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have t5 := triple_ge (a 2 * b 0 * c 1) (3 - b 2 - c 2 - a 0 - c 0 - a 1 - b 1)
    (2 - b 1 - c 0) (2 - a 1 - c 2) (2 - a 0 - b 2) (by positivity) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have t6 := triple_ge (a 2 * b 1 * c 0) (3 - b 2 - c 2 - a 1 - c 1 - a 0 - b 0)
    (2 - b 0 - c 1) (2 - a 0 - c 2) (2 - a 1 - b 2) (by positivity) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  linear_combination hF + p1 + p2 + p3 + p4 + p5 + p6 + q1 + q2 + q3 + q4 + q5 + q6 + r1 + r2 + r3 +
    r4 + r5 + r6 + t1 + t2 + t3 + t4 + t5 + t6

end OMA_mo_210236_c2_aux

theorem OMA.solution : type_of% @OMA.S_mo_210236_c2.main :=
  ⟨OMA_mo_210236_c2_aux.partA, OMA_mo_210236_c2_aux.partB⟩
