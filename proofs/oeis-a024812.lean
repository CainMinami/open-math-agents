import OMAStatements.S_oeis_a024812
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Michal Buran recorded the counterexample to Colin Barker's recurrence in OEIS A024812.
The original Lean disproof is PR #24156, with earlier proof revisions #37278, #54396
and #124097. We keep the finite preimage count and certify its floor table by rational
interval arithmetic applied directly to Mathlib's sine and cosine error bounds.
-/

open OMA.S_oeis_a024812

private noncomputable def cotVal (m : ℕ) : ℝ :=
  Real.cos (Real.pi / (2 * (m : ℝ))) / Real.sin (Real.pi / (2 * (m : ℝ)))

private def tab : List ℕ :=
  [0, 0, 1, 1, 2, 3, 3, 4, 5, 5, 6, 6, 7, 8, 8, 9, 10, 10, 11, 12, 12, 13, 13, 14, 15, 15,
   16, 17, 17, 18, 19, 19, 20, 20, 21, 22, 22, 23, 24, 24, 25, 26, 26, 27, 27, 28, 29, 29,
   30, 31, 31, 32, 33, 33, 34, 35]


private def lo (m : ℕ) : ℚ := 3.14159 / (2 * m)
private def hi (m : ℕ) : ℚ := 3.14160 / (2 * m)

set_option maxRecDepth 8192 in
private lemma rows : ∀ m ∈ Finset.Icc 3 55,
    let n : ℚ := tab.getD m 0
    let l := lo m
    let u := hi m
    n * (u - l^3/6 + u^5/100) ≤ 1 - u^2/2 ∧
      1 - l^2/2 + u^4*(5/96) < (n+1)*(l-u^3/6) := by decide +kernel

private lemma floor_cotVal_eq {m : ℕ} (hm1 : 1 ≤ m) (hm55 : m ≤ 55) :
    ⌊cotVal m⌋ = (tab.getD m 0 : ℤ) := by
  by_cases h1 : m = 1
  · subst m; simp [cotVal, tab]
  by_cases h2 : m = 2
  · subst m
    norm_num [cotVal, tab, Real.cos_pi_div_four, Real.sin_pi_div_four,
      div_self (by positivity : Real.sqrt 2 / 2 ≠ 0)]
  have hm3 : 3 ≤ m := by omega
  have hm : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  let x := Real.pi / (2 * m)
  let l : ℝ := lo m
  let u : ℝ := hi m
  let n : ℕ := tab.getD m 0
  have hl : 0 ≤ l := by dsimp [l, lo]; positivity
  have hden : (0 : ℝ) < 2*m := by linarith
  have hlx : l ≤ x := by
    dsimp [l, lo, x]
    push_cast
    exact div_le_div_of_nonneg_right (by linarith [Real.pi_gt_d6]) hden.le
  have hxu : x ≤ u := by
    dsimp [u, hi, x]
    push_cast
    exact div_le_div_of_nonneg_right (by linarith [Real.pi_lt_d4]) hden.le
  have hx : 0 < x := div_pos Real.pi_pos hden
  have hx1 : |x| ≤ 1 := by
    rw [abs_of_pos hx, div_le_one hden]
    linarith [Real.pi_lt_d4]
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx (by
    rw [abs_of_pos hx] at hx1; linarith [Real.pi_gt_three])
  have sb := (abs_le.mp (Real.sin_bound hx1)).2
  have cb := (abs_le.mp (Real.cos_bound hx1)).2
  rw [abs_of_pos hx] at sb cb
  have lowSin : l-u^3/6 ≤ Real.sin x := calc
    _ ≤ x-x^3/6 := by gcongr
    _ ≤ _ := Real.sin_ge_sub_cube hx.le
  have highSin : Real.sin x ≤ u-l^3/6+u^5/100 := calc
    _ ≤ x-x^3/6+x^5/100 := by linarith
    _ ≤ _ := by gcongr
  have lowCos : 1-u^2/2 ≤ Real.cos x := calc
    _ ≤ 1-x^2/2 := by gcongr
    _ ≤ _ := Real.one_sub_sq_div_two_le_cos
  have highCos : Real.cos x ≤ 1-l^2/2+u^4*(5/96) := calc
    _ ≤ 1-x^2/2+x^4*(5/96) := by linarith
    _ ≤ _ := by gcongr
  obtain ⟨r₁,r₂⟩ := rows m (Finset.mem_Icc.mpr ⟨hm3, hm55⟩)
  have lower : (n : ℝ)*(u-l^3/6+u^5/100) ≤ 1-u^2/2 := by
    dsimp [n,u,l]; exact_mod_cast r₁
  have upper : 1-l^2/2+u^4*(5/96) < ((n : ℝ)+1)*(l-u^3/6) := by
    have h := (Rat.cast_lt (K := ℝ)).2 r₂
    push_cast at h
    exact h
  apply Int.floor_eq_iff.mpr
  change ((n : ℤ) : ℝ) ≤ Real.cos x / Real.sin x ∧ Real.cos x / Real.sin x < ((n : ℤ) : ℝ)+1
  push_cast
  exact ⟨(le_div_iff₀ hs).mpr ((mul_le_mul_of_nonneg_left highSin (Nat.cast_nonneg n)).trans
    (lower.trans lowCos)), (div_lt_iff₀ hs).mpr (highCos.trans_lt (upper.trans_le
    (mul_le_mul_of_nonneg_left lowSin (by positivity))))⟩

-- From m = 56 on, a single quadratic bound suffices.
private lemma tail {m : ℕ} (hm : 56 ≤ m) : 35 ≤ ⌊cotVal m⌋ := by
  let x := Real.pi / (2 * (m : ℝ))
  have hm' : (56 : ℝ) ≤ m := by exact_mod_cast hm
  have hx : 0 < x := by unfold x; positivity
  have hu : x ≤ 9/320 := by
    unfold x
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2*m)]
    linarith [Real.pi_lt_d4]
  have hs := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_gt_three])
  apply Int.le_floor.mpr
  change ((35 : ℤ) : ℝ) ≤ Real.cos x / Real.sin x
  rw [le_div_iff₀ hs]
  push_cast
  nlinarith [Real.sin_le hx.le,Real.one_sub_sq_div_two_le_cos (x := x)]

private def preim (n : ℕ) : Finset ℕ := (Finset.Icc 1 55).filter fun m => tab.getD m 0 = n

private abbrev hit (n : ℕ) := 1 ≤ n ∧ (preim n).card = 1

private lemma hits {n : ℕ} (hn : n ≤ 34) : HasUniqueCotPreimage n ↔ hit n := by
  have hm (m : ℕ) : m ∈ preim n ↔ 1 ≤ m ∧ ⌊cotVal m⌋ = (n : ℤ) := by
    simp only [preim,Finset.mem_filter,Finset.mem_Icc]
    by_cases h : 1 ≤ m ∧ m ≤ 55
    · rw [floor_cotVal_eq h.1 h.2]
      omega
    · by_cases h' : 1 ≤ m
      · have := tail (m := m) (by omega)
        omega
      · omega
  simp only [hit,Finset.card_eq_one_iff_existsUnique,hm,HasUniqueCotPreimage,cotVal]

private lemma term (k v : ℕ) (h : v ≤ 34 ∧ hit v ∧ ((Finset.range v).filter hit).card = k-1) :
    a024812 k = v := by
  classical
  have hc : Nat.count HasUniqueCotPreimage v = k-1 := by
    rw [Nat.count_eq_card_filter_range,← h.2.2]
    congr 1
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    exact and_congr_right fun hj => hits (by omega)
  rw [a024812,← hc]
  exact Nat.nth_count ((hits h.1).mpr h.2.1)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a024812.main) := by
  intro h
  have e := h 15 (by decide)
  norm_num at e
  rw [term 15 34 (by decide),term 11 25 (by decide),
      term 14 32 (by decide),term 12 28 (by decide)] at e
  omega
