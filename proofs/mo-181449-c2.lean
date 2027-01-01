import OMAStatements.S_mo_181449_c2

open Polynomial Filter Finset OMA.S_mo_181449_c2

namespace Bounds181449

private lemma linDeg (a : ℕ) : (C a + X : ℕ[X]).natDegree = 1 := by
  rw [natDegree_add_eq_right_of_natDegree_lt (by simp), natDegree_X]

private lemma linNe (a : ℕ) : (C a + X : ℕ[X]) ≠ 0 := by
  intro h
  have e := linDeg a; rw [h, natDegree_zero] at e; contradiction

private lemma degAdd (R : ℕ[X]) (h : R ≠ 0) :
    (1 + X * R).natDegree = 1 + R.natDegree := by
  have e := natDegree_mul (X_ne_zero (R := ℕ)) h
  rw [natDegree_X] at e
  rw [natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_one, e]; omega), e]

private noncomputable def q (Q : ℕ[X]) (x : ℝ) := (Q.map (Nat.castRingHom ℝ)).eval x

private lemma qpos (Q : ℕ[X]) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ q Q x := by
  unfold q
  rw [eval_eq_sum_range]
  apply sum_nonneg
  intro i _
  simp only [coeff_map, show ∀ n : ℕ, Nat.castRingHom ℝ n = (n : ℝ) from fun _ => rfl]
  positivity

private lemma growth (Q : ℕ[X]) {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : 1 ≤ r) (h : x ≤ r*y) {d : ℕ} (hd : Q.natDegree ≤ d) :
    q Q x ≤ r^d * q Q y := by
  unfold q
  rw [eval_eq_sum_range, eval_eq_sum_range, mul_sum]
  apply sum_le_sum
  intro i hi
  have hi' : i ≤ d := le_trans (Nat.le_of_lt_succ (mem_range.mp hi))
    (natDegree_map_le.trans hd)
  simp only [coeff_map, show ∀ n : ℕ, Nat.castRingHom ℝ n = (n : ℝ) from fun _ => rfl]
  rw [mul_left_comm (r^d)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ (r*y)^i := pow_le_pow_left₀ hx h i
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr hi') (by positivity)

private lemma form (d : ℕ) (Q : ℕ[X]) (x : ℝ) :
    value (1 + X * Q.comp (C d + X)) x = 1 - x * q Q (d - x) := by
  simp [value, q, Polynomial.map_comp, eval_comp, sub_eq_add_neg]

private lemma bounds (d : ℕ) (hd : 2 ≤ d) (Q : ℕ[X])
    (deg : (1 + X * Q.comp (C d + X)).natDegree = d) :
    -Real.log d ≤ Real.log (ratio d (1 + X * Q.comp (C d + X))) ∧
    Real.log (ratio d (1 + X * Q.comp (C d + X))) ≤ Real.log (1 + Real.exp 4 * 2) := by
  have D : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have nz : Q.comp (C d + X) ≠ 0 := by
    intro e
    rw [e, mul_zero, add_zero, natDegree_one] at deg
    omega
  rw [degAdd _ nz, natDegree_comp, linDeg, mul_one] at deg
  have dq : Q.natDegree ≤ d := by omega
  let P := 1 + X * Q.comp (C d + X)
  let M := (range (d+1)).sup' (show (range (d+1)).Nonempty from ⟨0, by simp⟩)
    (fun k => |value P k|)
  have node (k : ℕ) (hk : k ≤ d) : |1 - k * q Q (d - k)| ≤ M := by
    rw [← form]
    exact le_sup' (fun j : ℕ => |value P j|) (mem_range.mpr (Nat.lt_succ_of_le hk))
  have m : 1 ≤ M := by simpa using node 0 (Nat.zero_le _)
  have m' : q Q (d - 1) ≤ 2*M := by
    have t := (abs_le.mp (node 1 (by omega))).1
    push_cast at t
    linarith
  have mp : 0 < M := by linarith
  have dp : (0 : ℝ) < d := by linarith
  have qp := qpos Q (show (0 : ℝ) ≤ d + 1 by linarith)
  have A : 0 < 1 + q Q (d+1) := by linarith
  have low : M ≤ d * (1 + q Q (d+1)) := by
    apply sup'_le
    intro k hk
    have K : (k : ℝ) ≤ d := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk)
    have u := qpos Q (sub_nonneg.mpr K)
    have v := growth Q (sub_nonneg.mpr K) (show (0 : ℝ) ≤ d+1 by linarith)
      (le_refl 1) (by linarith) dq
    rw [one_pow, one_mul] at v
    dsimp [P]
    rw [form, abs_le]
    constructor
    · nlinarith [mul_le_mul K v u dp.le]
    · nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) u]
  have high : 1 + q Q (d+1) ≤ (1 + Real.exp 4 * 2) * M := by
    have e := Real.add_one_le_exp (4 / d)
    have r : 1 ≤ Real.exp (4/d) := by linarith [show (0 : ℝ) ≤ 4/d by positivity]
    have b : (d : ℝ)+1 ≤ Real.exp (4/d) * (d-1) := by
      apply le_trans _ (mul_le_mul_of_nonneg_right e (by linarith : (0 : ℝ) ≤ d-1))
      field_simp
      linarith
    have g := growth Q (by linarith) (by linarith) r b dq
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ dp.ne'] at g
    linarith [mul_le_mul_of_nonneg_left m' (Real.exp_pos 4).le]
  change _ ≤ Real.log (|value P (-1)| / M) ∧ Real.log (|value P (-1)| / M) ≤ _
  have val : value P (-1) = 1 + q Q (d+1) := by unfold P; rw [form]; simp
  rw [val, abs_of_pos A]
  constructor
  · rw [← Real.log_inv]
    apply Real.log_le_log (by positivity)
    rw [inv_eq_one_div, div_le_div_iff₀ dp mp, one_mul, mul_comm]
    exact low
  · exact Real.log_le_log (by positivity) ((div_le_iff₀ mp).mpr high)

private lemma positiveCase (P : ℕ → ℕ[X]) (h : ∀ d ≥ 2, (P d).natDegree = d ∧
      ∃ Q : ℕ[X], P d = 1 + X * Q.comp (C d + X)) :
    Tendsto (fun d => Real.log (ratio d (P d)) / (d : ℝ)) atTop (nhds 0) := by
  have t : Tendsto (fun d : ℕ => -Real.log d / (d : ℝ)) atTop (nhds 0) := by
    simpa [Function.comp_def, neg_div] using
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).neg
  have s : Tendsto (fun d : ℕ => Real.log (1 + Real.exp 4 * 2) / (d : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' t s
  all_goals
    filter_upwards [eventually_ge_atTop 2] with d hd
    obtain ⟨deg,Q,e⟩ := h d hd
    rw [e] at deg ⊢
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
  · exact (bounds d hd Q deg).1
  · exact (bounds d hd Q deg).2

-- 取 1 到 2n+1 的全部节点，唯独留下中点 n+1。
private noncomputable def blockP (n a : ℕ) : ℕ[X] := ∏ i ∈ range n, (C (a+i) + X : ℕ[X])

private noncomputable def spike (n : ℕ) : ℕ[X] := 1 + X * (blockP n 1 * blockP n (n+2))

private lemma blockNe (n a : ℕ) : blockP n a ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => linNe _

private lemma blockDeg (n a : ℕ) : (blockP n a).natDegree = n := by
  unfold blockP
  rw [natDegree_prod _ _ (fun _ _ => linNe _)]
  simp only [linDeg, sum_const, card_range, smul_eq_mul, mul_one]

private lemma spikeDeg (n : ℕ) : (spike n).natDegree = 2*n+1 := by
  unfold spike
  rw [degAdd _ (mul_ne_zero (blockNe _ _) (blockNe _ _)),
    natDegree_mul (blockNe _ _) (blockNe _ _), blockDeg, blockDeg]
  omega

private noncomputable def blockV (n a : ℕ) (x : ℝ) :=
  ∏ i ∈ range n, ((a : ℝ) + i - x)

private lemma spikeVal (n : ℕ) (x : ℝ) :
    value (spike n) x = 1 - x * (blockV n 1 x * blockV n (n+2) x) := by
  simp [value, spike, blockP, Polynomial.map_prod, eval_prod, blockV, sub_eq_add_neg]

private lemma vanishes (n a k : ℕ) (l : a ≤ k) (u : k < a+n) :
    blockV n a k = 0 := by
  apply prod_eq_zero (mem_range.mpr (show k-a < n by omega))
  rw [Nat.cast_sub l]
  ring

private noncomputable def B (n : ℕ) := ∏ i ∈ range n, ((i : ℝ)+1)

private lemma Bpos (n : ℕ) : 1 ≤ B n :=
  one_le_prod fun i _ => by simp

private lemma middle (n : ℕ) :
    |blockV n 1 (n+1)| = B n ∧ |blockV n (n+2) (n+1)| = B n := by
  unfold blockV B
  constructor
  · rw [Finset.abs_prod, ← prod_range_reflect (fun i => (i : ℝ)+1) n]
    apply prod_congr rfl
    intro i hi
    have h := mem_range.mp hi
    have h' : (i : ℝ) < n := by exact_mod_cast h
    rw [Nat.cast_one, abs_of_nonpos (by linarith), Nat.cast_sub (by omega),
      Nat.cast_sub (by omega), Nat.cast_one]
    ring
  · rw [Finset.abs_prod]
    apply prod_congr rfl
    intro i _
    push_cast
    rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i])]
    ring

private lemma nodes (n k : ℕ) (hk : k ≤ 2*n+1) :
    |value (spike n) k| ≤ 2 * ((n : ℝ)+1) * (B n * B n) := by
  have b := Bpos n
  have t : 1 ≤ ((n : ℝ)+1) * (B n * B n) :=
    one_le_mul_of_one_le_of_one_le (by simp) (one_le_mul_of_one_le_of_one_le b b)
  rw [spikeVal]
  by_cases h : k = n+1
  · subst k
    push_cast
    apply le_trans (abs_sub _ _)
    rw [abs_one, abs_mul, abs_mul, (middle n).1, (middle n).2, abs_of_nonneg (by positivity)]
    linarith
  have e : (k : ℝ) * (blockV n 1 k * blockV n (n+2) k) = 0 := by
    by_cases z : k = 0
    · simp [z]
    by_cases l : k < n+1
    · rw [vanishes n 1 k (by omega) (by omega), zero_mul, mul_zero]
    · rw [vanishes n (n+2) k (by omega) (by omega), mul_zero, mul_zero]
  rw [e, sub_zero, abs_one]
  linarith

private lemma outside (n : ℕ) :
    2^n * (((n : ℝ)+1) * (B n * B n)) ≤ |value (spike n) (-1)| := by
  have l : blockV n 1 (-1) = B n * ((n : ℝ)+1) := by
    have e := prod_range_succ' (fun i => (i : ℝ)+1) n
    rw [prod_range_succ] at e
    unfold B
    rw [e, Nat.cast_zero, zero_add, mul_one]
    apply prod_congr rfl
    intro i _
    push_cast
    ring
  have r : 2^n * B n ≤ blockV n (n+2) (-1) := by
    unfold B blockV
    have e : (2:ℝ)^n = ∏ _i ∈ range n, (2:ℝ) := by simp
    rw [e, ← prod_mul_distrib]
    apply prod_le_prod (fun _ _ => by positivity)
    intro i hi
    have t : (i : ℝ) < n := by exact_mod_cast mem_range.mp hi
    push_cast
    linarith
  have b : 0 ≤ B n := le_trans zero_le_one (Bpos n)
  rw [spikeVal, l]
  apply le_trans _ (le_abs_self _)
  linarith [mul_le_mul_of_nonneg_left r (show 0 ≤ B n * ((n : ℝ)+1) by positivity)]

private lemma exponential (n : ℕ) (h : 2 ≤ n) :
    (11/10 : ℝ)^(2*n+1) * 2 ≤ 2^n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
    rw [show 2*(n+1)+1 = 2*n+1+2 by omega, pow_add, pow_succ (2:ℝ)]
    linarith [show (0 : ℝ) ≤ 2^n by positivity]

private lemma large (n : ℕ) (hn : 2 ≤ n) :
    (11/10 : ℝ)^(2*n+1) ≤ ratio (2*n+1) (spike n) := by
  let M := (range (2*n+1+1)).sup' (show (range (2*n+1+1)).Nonempty from ⟨0, by simp⟩)
    (fun k => |value (spike n) k|)
  have m : 0 < M := by
    have t : |value (spike n) (↑(0:ℕ))| ≤ M :=
      le_sup' (fun j : ℕ => |value (spike n) j|) (mem_range.mpr (by omega))
    rw [Nat.cast_zero, spikeVal, zero_mul, sub_zero, abs_one] at t
    exact lt_of_lt_of_le zero_lt_one t
  have u : M ≤ 2 * ((n : ℝ)+1) * (B n * B n) :=
    sup'_le _ _ fun k hk => nodes n k (Nat.le_of_lt_succ (mem_range.mp hk))
  apply (le_div_iff₀ m).mpr
  apply le_trans (mul_le_mul_of_nonneg_left u (by positivity))
  apply le_trans _ (outside n)
  have b : 0 ≤ B n := le_trans zero_le_one (Bpos n)
  linarith [mul_le_mul_of_nonneg_right (exponential n hn)
    (show 0 ≤ ((n : ℝ)+1) * (B n * B n) by positivity)]

end Bounds181449

open Bounds181449

theorem OMA.solution : type_of% @OMA.S_mo_181449_c2.main := by
  refine ⟨positiveCase, 11/10, by norm_num, ?_⟩
  intro N
  let n := N+2
  refine ⟨2*n+1, by omega, spike n, spikeDeg n, ?_, large n (by omega)⟩
  simp [spike, coeff_mul]
