import OMAStatements.S_mo_277864_c2
open Real Filter Finset OMA.S_mo_277864_c2

private theorem smallSin (x : ℝ) (z : ℤ) {b : ℝ} (h : |x - z| ≤ b) :
    |sin (π * x)| ≤ π * b := by
  have H := Real.abs_sin_le_abs (x := π * x - z * π)
  rw [sin_sub_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul,
    show π * x - z * π = π * (x - z) by ring, abs_mul, abs_of_pos pi_pos] at H
  exact H.trans (mul_le_mul_of_nonneg_left h pi_pos.le)

private theorem lowerSin {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) :
    2 * x ≤ sin (π * x) ∨ 2 * (1-x) ≤ sin (π * x) := by
  rcases le_total x (1/2) with h | h
  · left
    convert le_sin_mul (x := 2*x) (by linarith) (by linarith) using 2
    ring
  · right
    rw [← sin_pi_sub]
    convert le_sin_mul (x := 2*(1-x)) (by linarith) (by linarith) using 2
    ring

private theorem upperRow {n l : ℕ} (hn : 2 ≤ n) (hl : 2 ≤ l) (hs : (l : ℝ)^2 ≤ n) :
    ∃ k ∈ modes n, value n l k ≤ π^2 / n := by
  obtain ⟨k,hk,hkn,h⟩ := exists_nat_abs_mul_sub_round_le (l / (n : ℝ))
    (show 0 < n-1 by omega)
  refine ⟨k, mem_Ico.mpr ⟨hk, by omega⟩, ?_⟩
  have N : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have L : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have np : (0 : ℝ) < n := by linarith
  have lp : (0 : ℝ) < l := by linarith
  let x := k / (n : ℝ)
  have a : 1 / (n : ℝ) ≤ x := by
    exact div_le_div_of_nonneg_right (by exact_mod_cast hk) np.le
  have b : 1 / (n : ℝ) ≤ 1 - x := by
    rw [le_sub_comm]
    unfold x
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ np, one_mul]
    exact_mod_cast (show k+1 ≤ n by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_add_cancel,
    show (k : ℝ) * (l / (n : ℝ)) = l*x by unfold x; ring] at h
  let z := round ((l : ℝ)*x)
  have hz : |(l : ℝ)*x - z| ≤ 1 / n := h
  have hd : 1 / (n : ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) N
  have aux : 1 / (n : ℝ) < l * (1 / (n : ℝ)) := by
    exact lt_mul_of_one_lt_left (by positivity) (by linarith)
  have zlo : 1 ≤ z := by
    by_contra! hh
    have zz : (z : ℝ) ≤ 0 := by exact_mod_cast (show z ≤ 0 by omega)
    linarith [(abs_le.mp hz).2, mul_le_mul_of_nonneg_left a lp.le]
  have zhi : z ≤ (l : ℤ)-1 := by
    by_contra! hh
    have zz : (l : ℝ) ≤ z := by exact_mod_cast (show (l : ℤ) ≤ z by omega)
    linarith [(abs_le.mp hz).1, mul_le_mul_of_nonneg_left b lp.le]
  have zl : (1 : ℝ) ≤ z := by exact_mod_cast zlo
  have zu : (z : ℝ) ≤ l-1 := by exact_mod_cast zhi
  have xp : 0 < x := lt_of_lt_of_le (by positivity) a
  have xy : x < 1 := by linarith [show (0 : ℝ) < 1/n by positivity]
  have d : 1 ≤ l * sin (π*x) := by
    rcases lowerSin xp.le xy.le with u|u
    · linarith [mul_le_mul_of_nonneg_left u lp.le, (abs_le.mp hz).1]
    · linarith [mul_le_mul_of_nonneg_left u lp.le, (abs_le.mp hz).2]
  have sp := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos xp) (by nlinarith [pi_pos])
  have r : |sin (l * (π*x)) / sin (π*x)| ≤ π*l/n := by
    rw [abs_div, abs_of_pos sp, div_le_iff₀ sp, show (l : ℝ)*(π*x) = π*(l*x) by ring]
    refine (smallSin _ z hz).trans ?_
    convert mul_le_mul_of_nonneg_left d (show 0 ≤ π / (n : ℝ) by positivity) using 1 <;> ring
  unfold value
  refine (sq_le_sq.mpr (r.trans (le_abs_self _))).trans ?_
  rw [div_pow, mul_pow, div_le_div_iff₀ (by positivity) np]
  nlinarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ π^2 * n by positivity)]

private theorem twoSides (x y : ℝ) (h : sin x ≠ 0) :
    cos y ^ 2 ≤ (sin (y-x) / sin x)^2 ∨ cos y ^ 2 ≤ (sin (y+x) / sin x)^2 := by
  rw [sin_sub, sin_add, sub_div, add_div, mul_div_cancel_right₀ _ h]
  generalize sin y * cos x / sin x = t
  by_contra! hb
  nlinarith [sq_nonneg t]

private theorem lowerCol {n m A k : ℕ} (hm : 0 < m)
    (ha : ⌈(log n)^2⌉₊ < A) (hb : m*A+1 ≤ ⌊√(n : ℝ)⌋₊)
    (hk : k ∈ modes n) :
    ∃ l ∈ lengths n, 1 - (π / (m+1 : ℝ))^2 ≤ value n l k := by
  obtain ⟨hk1,hkn⟩ := mem_Ico.mp hk
  have np : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let x := π * (k / (n : ℝ))
  have sp : 0 < sin x := by
    apply sin_pos_of_pos_of_lt_pi
    · have : 0 < k := hk1
      unfold x
      positivity
    · exact mul_lt_of_lt_one_right pi_pos ((div_lt_one np).mpr (by exact_mod_cast hkn))
  obtain ⟨j,hj,hjm,h⟩ := exists_nat_abs_mul_sub_round_le (A * (k / (n : ℝ))) hm
  let d := j*A
  have da : A ≤ d := Nat.le_mul_of_pos_left A hj
  have db : d ≤ m*A := Nat.mul_le_mul_right A hjm
  have s := smallSin _ _ h
  rw [show π * (j * (A * (k / (n : ℝ)))) = d*x by
        unfold d x; push_cast; ring, ← mul_div_assoc, mul_one] at s
  have c : 1 - (π / (m+1 : ℝ))^2 ≤ cos (d*x)^2 := by
    linarith [sin_sq_add_cos_sq (d*x), sq_le_sq.mpr (s.trans (le_abs_self _))]
  rcases twoSides x (d*x) sp.ne' with u|u
  · refine ⟨d-1, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    change _ ≤ (sin (((d-1 : ℕ) : ℝ)*x) / sin x)^2
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, sub_mul, one_mul]
    exact c.trans u
  · refine ⟨d+1, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    change _ ≤ (sin (((d+1 : ℕ) : ℝ)*x) / sin x)^2
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact c.trans u

private theorem upperCol {n m : ℕ} (hn : 2 ≤ n) (hm : m+1 ≤ n)
    (he : (π / (m+1 : ℝ))^2 < 1/2) :
    ∃ k ∈ modes n, ∀ l, value n l k ≤ 1 + 2*(π / (m+1 : ℝ))^2 := by
  let k := n/2
  have ka : 2*k ≤ n := by unfold k; omega
  have kb : n ≤ 2*k+1 := by unfold k; omega
  refine ⟨k, mem_Ico.mpr ⟨by unfold k; omega, by unfold k; omega⟩, fun l => ?_⟩
  have a : 2*(k : ℝ) ≤ n := by exact_mod_cast ka
  have b : (n : ℝ) ≤ 2*k+1 := by exact_mod_cast kb
  have np : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let x := π * (k / (n : ℝ))
  have t : |π / 2 - x| ≤ π / (m+1 : ℝ) := by
    refine le_trans ?_ (div_le_div_of_nonneg_left pi_pos.le (by positivity)
      (show (m : ℝ)+1 ≤ n by exact_mod_cast hm))
    unfold x
    rw [← mul_div_assoc, abs_le]
    constructor <;> field_simp <;> nlinarith [pi_pos]
  have co : |cos x| ≤ π / (m+1 : ℝ) := by
    rw [← sin_pi_div_two_sub]
    exact Real.abs_sin_le_abs.trans t
  let e := (π / (m+1 : ℝ))^2
  have se : 1-e ≤ sin x ^ 2 := by
    unfold e
    linarith [sin_sq_add_cos_sq x, sq_le_sq.mpr (co.trans (le_abs_self _))]
  have ep : 0 ≤ e := by unfold e; positivity
  change e < 1/2 at he
  change (sin (l*x) / sin x)^2 ≤ 1 + 2*e
  rw [div_pow, div_le_iff₀ (by linarith : 0 < sin x ^ 2)]
  nlinarith [sin_sq_add_cos_sq (l*x), sq_nonneg (cos (l*x))]

private theorem room (m : ℕ) (hm : 0 < m) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ ⌈(log n)^2⌉₊ ∧
      m*(⌈(log n)^2⌉₊+1)+1 ≤ ⌊√(n : ℝ)⌋₊ := by
  have mp : (0 : ℝ) < m := by exact_mod_cast hm
  have small := (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1/2 by norm_num)).bound
    (show 0 < 1/(2*(m : ℝ)) by positivity)
  have natTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [natTop.eventually small,
    (tendsto_log_atTop.comp natTop).eventually (eventually_ge_atTop 2),
    (tendsto_sqrt_atTop.comp natTop).eventually (eventually_ge_atTop (4*m+2 : ℝ))]
    with n h hl hs
  change 2 ≤ log n at hl
  change 4*(m : ℝ)+2 ≤ √(n : ℝ) at hs
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (log n)),
    abs_of_nonneg (sqrt_nonneg _)] at h
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at h
  constructor
  · have hh : (2 : ℝ) ≤ ↑⌈(log n)^2⌉₊ := by
      nlinarith [Nat.le_ceil ((log n)^2)]
    exact_mod_cast hh
  · apply Nat.le_floor
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (sq_nonneg (log n))).le mp.le]

theorem OMA.solution : type_of% @OMA.S_mo_277864_c2.main := by
  intro ε hε
  have natTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun m : ℕ => (π / (m+1 : ℝ))^2) atTop (nhds 0) := by
    have t : Tendsto (fun m : ℕ => π / (m+1 : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n => le_add_of_nonneg_right
        (show (0 : ℝ) ≤ 1 by norm_num)) natTop)
    simpa using t.pow 2
  obtain ⟨m,hm,he⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (lim.eventually (gt_mem_nhds (show 0 < min (1/2) (ε/2) by positivity)))).exists
  obtain ⟨he1,he2⟩ := lt_min_iff.mp he
  have decay : Tendsto (fun n : ℕ => π^2 / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop natTop
  filter_upwards [room m hm, eventually_ge_atTop (m+1), decay.eventually (gt_mem_nhds hε)]
    with n hr hn hd
  obtain ⟨ha,hb⟩ := hr
  have hn2 : 2 ≤ n := by omega
  have hmul := Nat.le_mul_of_pos_left (⌈(log n)^2⌉₊+1) hm
  have hl : (lengths n).Nonempty :=
    ⟨⌈(log n)^2⌉₊, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨k,hk,hu⟩ := upperCol hn2 hn he1
  have H : (modes n).Nonempty := ⟨k,hk⟩
  have row : maxMin n hl H ≤ π^2 / n := by
    apply sup'_le
    intro l h
    obtain ⟨h1,h2⟩ := mem_Icc.mp h
    have sl : (l : ℝ) ≤ √(n : ℝ) :=
      (Nat.cast_le.mpr h2).trans (Nat.floor_le (sqrt_nonneg _))
    have sq : (l : ℝ)^2 ≤ n := by
      nlinarith [sq_sqrt (Nat.cast_nonneg n), Nat.cast_nonneg (α := ℝ) l]
    obtain ⟨i,hi,r⟩ := upperRow hn2 (ha.trans h1) sq
    exact (inf'_le _ hi).trans r
  refine ⟨hl,H,?_,row,row.trans_lt hd,?_⟩
  · obtain ⟨l,h⟩ := hl
    unfold maxMin
    refine le_trans ?_ (le_sup' _ h)
    apply le_inf'
    intro i _
    exact sq_nonneg _
  · have lo : 1 - (π / (m+1 : ℝ))^2 ≤ minMax n hl H := by
      apply le_inf'
      intro i hi
      obtain ⟨l,h,r⟩ := lowerCol hm (Nat.lt_succ_self _) hb hi
      exact r.trans (le_sup' (fun l => value n l i) h)
    have up : minMax n hl H ≤ 1 + 2*(π / (m+1 : ℝ))^2 := by
      unfold minMax
      refine le_trans (inf'_le _ hk) ?_
      exact sup'_le _ _ fun l _ => hu l
    rw [abs_lt]
    constructor <;> linarith
