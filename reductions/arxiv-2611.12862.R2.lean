import OMAStatements.S_arxiv_2611_12862

-- Credit: @djinyus
-- Source: Jinzheng Li, Yuqi Li and Hao-Yu Sun, https://arxiv.org/abs/2611.12862
/-!
Theorems 1.1–1.3. For the quantitative estimates it suffices to treat
powers of two in BOTH radii. To keep the large-force condition after
rounding the data radius, take the next dyadic above 3^24 R for the force.
Only the absolute constants change. The norm-uniform qualitative assertion
then follows without any additional existence hypothesis.
-/
namespace OMA.R_arxiv_2611_12862_R2
open OMA.S_arxiv_2611_12862
open scoped NNReal ENNReal

theorem shrink {M F M' F' T : ℝ≥0}
    (hm : (M : ℝ) ≤ M') (hf : (F : ℝ) ≤ F') (h : IsSufficient M' F' T) :
    IsSufficient M F T := by
  intro ν α hν ratio v f hv hforce init force
  apply h ν α hν ratio v f hv hforce
  · apply init.trans
    apply ENNReal.ofReal_le_ofReal
    gcongr
  · apply force.trans
    apply ENNReal.ofReal_le_ofReal
    gcongr

theorem dyadic (x : ℝ) :
    ∃ n : ℕ, x ≤ (2:ℝ)^n ∧ (2:ℝ)^n ≤ 2 * max 1 x := by
  obtain ⟨n,lo,hi⟩ := exists_nat_pow_near (le_max_left 1 x) (by norm_num : (1:ℝ) < 2)
  refine ⟨n+1, (le_max_right _ _).trans hi.le, ?_⟩
  rw [pow_succ, mul_comm]
  gcongr

-- Dyadic radii and a sequence of positive losses tending to zero.
def H1 : Prop :=
  ∀ i j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ∃ T : ℝ≥0,
    IsSufficient (2^m) (2^i) T ∧
      (T : ℝ) ≤ C * (1 + (2:ℝ)^m) ^ ((9876:ℝ)/719 + 1/((j:ℝ)+1))

-- Dyadic radii inside the original large-force region.
def H2 : Prop :=
  ∃ C C₀ R₀ : ℝ, 0 < C ∧ 0 < C₀ ∧ 0 < R₀ ∧ ∀ m i : ℕ,
    let X := Real.exp (Real.exp 1) + (2:ℝ)^m
    let R := X + (2:ℝ)^i
    max R₀ (X ^ (24:ℕ)) ≤ R → ∃ T : ℝ≥0,
      IsSufficient (2^m) (2^i) T ∧
        (T : ℝ) ≤ C * X ^ ((1719:ℝ)/719) * R ^ (3:ℕ) *
          Real.exp (C₀ * Real.log R / Real.log (Real.log R))

def H3 : Prop := UnforcedBall

def H4 : Prop := ForcedRectangles

theorem fixed (h : H1) : FixedForceBound := by
  intro F ε hε
  obtain ⟨i,fi,_⟩ := dyadic F
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨C,c,all⟩ := h i j
  let b := (9876:ℝ)/719 + ε
  have hb : 0 ≤ b := by unfold b; positivity
  refine ⟨C * (3:ℝ)^b, by positivity, ?_⟩
  intro M
  obtain ⟨m,lo,hi⟩ := dyadic M
  obtain ⟨T,ok,cap⟩ := all m
  refine ⟨T,shrink (by simpa using lo) (by simpa using fi) ok,cap.trans ?_⟩
  have a : max 1 (M:ℝ) ≤ 1 + M := max_le (by simp) (by simp)
  have w : 1 + (2:ℝ)^m ≤ 3 * (1 + (M:ℝ)) := by linarith [M.coe_nonneg]
  rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (by positivity)]
  apply mul_le_mul_of_nonneg_left _ c.le
  exact (Real.rpow_le_rpow_of_exponent_le (by simp) (show (9876:ℝ)/719 + 1/((j:ℝ)+1) ≤ b by unfold b; linarith)).trans
    (Real.rpow_le_rpow (by positivity) w hb)

theorem log_cost (R S K D : ℝ) (big : Real.exp 1 < R)
    (kr : K ≤ R) (lo : R ≤ S) (hi : S ≤ K * R) (hd : 0 < D) :
    D * Real.log S / Real.log (Real.log S) ≤
      (2*D) * Real.log R / Real.log (Real.log R) := by
  have hr : 1 < R := by linarith [Real.exp_one_gt_two]
  have lr : 1 < Real.log R := (Real.lt_log_iff_exp_lt (by linarith)).mpr big
  have le := Real.log_le_log (by linarith : 0 < R) lo
  have sq : S ≤ R^2 := by rw [sq]; exact hi.trans (mul_le_mul_of_nonneg_right kr (by linarith))
  have up := Real.log_le_log (by linarith : 0 < S) sq
  rw [Real.log_pow] at up
  norm_num at up
  have lpos := Real.log_pos lr
  have pos : 0 < Real.log S := by linarith
  calc
    _ ≤ D * Real.log S / Real.log (Real.log R) := by
      exact div_le_div_of_nonneg_left (by positivity) lpos (Real.log_le_log (by linarith) le)
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ lpos.le
      nlinarith

theorem joint (h : H2) : LargeForceBound := by
  obtain ⟨C,D,A,c,d,a,all⟩ := h
  let b := (1719:ℝ)/719
  let K := 3 + 2 * (3:ℝ)^24
  have kb : 0 < K := by unfold K; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  refine ⟨C * (3:ℝ)^b * K^3, 2*D, max A K, by positivity, by positivity, by positivity, ?_⟩
  intro M F X R U reg
  have ex : 1 < Real.exp 1 := by linarith [Real.exp_one_gt_two]
  have e : Real.exp 1 < Real.exp (Real.exp 1) := Real.exp_lt_exp.mpr ex
  have xm : (M:ℝ) ≤ X := by unfold X; linarith
  have xe : Real.exp 1 < X := by unfold X; linarith [M.coe_nonneg]
  have xr : X ≤ R := by unfold R; linarith [F.coe_nonneg]
  have xp : 0 < X := by linarith
  have rp : 1 ≤ R := by linarith
  have kr : K ≤ R := (le_max_right A K).trans ((le_max_left _ _).trans reg)
  have ar : A ≤ R := (le_max_left A K).trans ((le_max_left _ _).trans reg)
  have x24 : X ^ (24:ℕ) ≤ R := (le_max_right _ _).trans reg
  obtain ⟨m,ml,mu⟩ := dyadic M
  let Y := Real.exp (Real.exp 1) + (2:ℝ)^m
  have xy : X ≤ Y := by unfold X Y; linarith
  have yu : Y ≤ 3 * X := by
    have hmax : max 1 (M:ℝ) ≤ X := max_le (by linarith) xm
    have ec : Real.exp (Real.exp 1) ≤ X := by unfold X; linarith [M.coe_nonneg]
    unfold Y
    linarith
  let B := (3:ℝ)^24 * R
  have rb : R ≤ B := le_mul_of_one_le_left (by linarith) (by norm_num)
  obtain ⟨i,il,iu⟩ := dyadic B
  rw [max_eq_right (rp.trans rb)] at iu
  have fi : (F:ℝ) ≤ (2:ℝ)^i := by
    have fr : (F:ℝ) ≤ R := by unfold R; linarith
    exact fr.trans (rb.trans il)
  let S := Y + (2:ℝ)^i
  have rs : R ≤ S := by unfold S; linarith
  have su : S ≤ K * R := by
    unfold K S
    unfold B at iu
    linarith
  have yr : Y ^ (24:ℕ) ≤ S := by
    calc
      _ ≤ (3 * X) ^ (24:ℕ) := by gcongr
      _ = 3 ^ (24:ℕ) * X ^ (24:ℕ) := mul_pow ..
      _ ≤ B := by unfold B; gcongr
      _ ≤ S := by unfold S; linarith
  obtain ⟨T,ok,cap⟩ := all m i (max_le (ar.trans rs) yr)
  refine ⟨T,shrink (by simpa using ml) (by simpa using fi) ok,cap.trans ?_⟩
  have up : Y ^ b ≤ (3:ℝ)^b * U := by
    unfold U
    rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) xp.le]
    exact Real.rpow_le_rpow (by linarith) yu hb
  have lc := log_cost R S K D (xe.trans_le xr) kr rs su d
  change C * Y ^ b * S ^ (3:ℕ) * Real.exp _ ≤ _
  have ys : 0 < S := by linarith
  have yp : 0 < Y := by linarith
  have pu : 0 < U := by unfold U; positivity
  calc
    _ ≤ C * ((3:ℝ)^b * U) * (K * R) ^ (3:ℕ) *
        Real.exp (2*D * Real.log R / Real.log (Real.log R)) := by gcongr
    _ = _ := by ring

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2611_12862.main := by
  intro grid force ball boxes
  have fixed_all := fixed grid
  refine ⟨?_, fixed_all, joint force, ball, boxes⟩
  intro M F
  obtain ⟨_,_,bound⟩ := fixed_all F 1 one_pos
  obtain ⟨T,ok,_⟩ := bound M
  exact ⟨T,ok⟩

end OMA.R_arxiv_2611_12862_R2
