import OMAReductions.R_arxiv_2611_16672_c2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Step arxiv-2611.16672-c2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction arxiv-2611.16672-c2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1
-- Credit: @CainMinami

open Set Filter
open scoped Topology ContDiff Classical Nat
open OMA.S_arxiv_2611_16672_c2

private lemma nat_le_infty (m : ℕ) : (m : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

private lemma norm_iteratedFDeriv_clm_add_const {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (b : F) (y : E) :
    ‖iteratedFDeriv ℝ 1 (fun x => A x + b) y‖ = ‖A‖ ∧
    ∀ j : ℕ, ‖iteratedFDeriv ℝ (j + 2) (fun x => A x + b) y‖ = 0 := by
  have hfderiv : fderiv ℝ (fun x => A x + b) = fun _ => A := by
    ext x v
    rw [(A.hasFDerivAt.add_const b).fderiv]
  refine ⟨?_, ?_⟩
  · rw [norm_iteratedFDeriv_one, hfderiv]
  · intro j
    rw [← norm_iteratedFDeriv_fderiv, hfderiv, iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]

private lemma norm_iteratedFDerivWithin_one_div_Ioi (i : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖iteratedFDerivWithin ℝ i (fun u : ℝ => 1 / u) (Set.Ioi 0) t‖ =
      (i.factorial : ℝ) * (t ^ (i + 1))⁻¹ := by
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    iteratedDerivWithin_one_div i isOpen_Ioi ht]
  dsimp only
  have hz : t ^ (-1 - (i : ℤ)) = (t ^ (i + 1))⁻¹ := by
    have h1 : (-1 - (i : ℤ)) = -((i + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h1, zpow_neg, zpow_natCast]
  rw [hz, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg ht.le _))]

theorem OMA.solution : OMA.R_arxiv_2611_16672_c2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro n P ρ F hF hρ_smooth hρ_bound T k R
  let L : Space n →L[ℝ] Space n := LinearMap.toContinuousLinearMap P.linear
  have hP_eq : ∀ x : Space n, P x = L x + P 0 := fun x => by
    have e : L (x - 0) = P x - P 0 := P.linearMap_vsub x 0
    rw [sub_zero] at e
    exact sub_eq_iff_eq_add.mp e.symm
  have hP_fun : (P : Space n → Space n) = fun x => L x + P 0 := funext hP_eq
  have hP_cd : ContDiff ℝ ∞ (P : Space n → Space n) := by
    rw [hP_fun]
    exact L.contDiff.add contDiff_const
  let U : Set (Space n) := {x | 0 < ρ x}
  let V : Set (Space n) := {x | 0 < ρ (P x)}
  have hU_open : IsOpen U :=
    isOpen_iff_mem_nhds.mpr fun x hx =>
      (hρ_smooth x hx).continuousAt.eventually (isOpen_Ioi.mem_nhds hx)
  have hρ_on : ContDiffOn ℝ ∞ ρ U := fun x hx => (hρ_smooth x hx).contDiffWithinAt
  have hV_open : IsOpen V := hU_open.preimage hP_cd.continuous
  let g : Space n → ℝ := ρ ∘ P
  let inv_g : Space n → ℝ := (fun t : ℝ => 1 / t) ∘ g
  let v : Space n → Space n := fun x => x - P x
  let z : Space n → Space n := fun x => inv_g x • v x
  let h : Space n → Space n := F ∘ z
  have hg_on : ContDiffOn ℝ ∞ g V := hρ_on.comp hP_cd.contDiffOn (fun _ hx => hx)
  have hinv_on : ContDiffOn ℝ ∞ (fun t : ℝ => 1 / t) (Set.Ioi 0) :=
    contDiffOn_const.div contDiffOn_id (fun _ ht => ne_of_gt ht)
  have hinv_g_on : ContDiffOn ℝ ∞ inv_g V := hinv_on.comp hg_on (fun _ hx => hx)
  have hv_cd : ContDiff ℝ ∞ v := contDiff_id.sub hP_cd
  have hz_on : ContDiffOn ℝ ∞ z V := hinv_g_on.smul hv_cd.contDiffOn
  have hh_on : ContDiffOn ℝ ∞ h V := hF.comp_contDiffOn hz_on
  have hgh_on : ContDiffOn ℝ ∞ (fun x => g x • h x) V := hg_on.smul hh_on
  -- Nonnegative uniform bounds on iterated derivatives of rho on U
  let Cρ : ℕ → ℝ := fun m => max (Classical.choose (hρ_bound m)) 0
  have hCρ_nn : ∀ m, 0 ≤ Cρ m := fun m => le_max_right _ _
  have hCρ_le : ∀ m x, 0 < ρ x → ‖iteratedFDeriv ℝ m ρ x‖ ≤ Cρ m := fun m x hx =>
    (Classical.choose_spec (hρ_bound m) x hx).trans (le_max_left _ _)
  let M0 : ℝ := max 1 (Cρ 0)
  have hM0_ge1 : 1 ≤ M0 := le_max_left _ _
  have hM0_nn : 0 ≤ M0 := le_trans zero_le_one hM0_ge1
  have hg_le_M0 : ∀ y ∈ V, g y ≤ M0 := fun y hy => by
    have h0 := hCρ_le 0 (P y) hy
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (le_of_lt hy)] at h0
    exact h0.trans (le_max_right 1 (Cρ 0))
  -- Uniform bounds on iterated derivatives of g = rho o P on V
  let Cρ_sum : ℕ → ℝ := fun m => ∑ j ∈ Finset.range (m + 1), Cρ j
  let DP : ℝ := max 1 ‖L‖
  have hDP_ge1 : 1 ≤ DP := le_max_left _ _
  let Ag : ℕ → ℝ := fun m => (m.factorial : ℝ) * Cρ_sum m * DP ^ m
  have hAg_nn : ∀ m, 0 ≤ Ag m := fun m =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun j _ => hCρ_nn j))
      (pow_nonneg (le_trans zero_le_one hDP_ge1) _)
  have hg_bound : ∀ m y, y ∈ V → ‖iteratedFDeriv ℝ m g y‖ ≤ Ag m := by
    intro m y hy
    rw [← iteratedFDerivWithin_of_isOpen m hV_open hy]
    refine norm_iteratedFDerivWithin_comp_le hρ_on hP_cd.contDiffOn (nat_le_infty m)
      hU_open.uniqueDiffOn hV_open.uniqueDiffOn (fun _ hx => hx) hy ?_ ?_
    · intro i hi
      rw [iteratedFDerivWithin_of_isOpen i hU_open hy]
      exact (hCρ_le i (P y) hy).trans
        (Finset.single_le_sum (fun j _ => hCρ_nn j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
    · intro i hi1 _
      rw [iteratedFDerivWithin_of_isOpen i hV_open hy, hP_fun]
      rcases i with _ | i
      · omega
      · rcases i with _ | j
        · rw [(norm_iteratedFDeriv_clm_add_const L (P 0) y).1, pow_one]
          exact le_max_right 1 ‖L‖
        · rw [(norm_iteratedFDeriv_clm_add_const L (P 0) y).2 j]
          exact pow_nonneg (le_trans zero_le_one hDP_ge1) _
  -- Weighted bounds on iterated derivatives of inv_g on V
  let Dg : ℕ → ℝ := fun m => 1 + ∑ j ∈ Finset.range (m + 1), Ag j
  have hDg_ge1 : ∀ m, 1 ≤ Dg m := fun m =>
    le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hAg_nn j)
  let B : ℕ → ℝ := fun m => (m.factorial : ℝ) * (m.factorial : ℝ) * M0 ^ m * Dg m ^ m
  have hB_nn : ∀ m, 0 ≤ B m := fun m =>
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (pow_nonneg hM0_nn _))
      (pow_nonneg (le_trans zero_le_one (hDg_ge1 m)) _)
  have hinv_g_bound : ∀ m y, y ∈ V → ‖iteratedFDeriv ℝ m inv_g y‖ * g y ^ (m + 1) ≤ B m := by
    intro m y hy
    have hgy_pos : 0 < g y := hy
    have hpow_pos : 0 < g y ^ (m + 1) := pow_pos hgy_pos _
    have hcomp :
        ‖iteratedFDeriv ℝ m inv_g y‖ ≤
          (m.factorial : ℝ) * ((m.factorial : ℝ) * M0 ^ m * (g y ^ (m + 1))⁻¹) * Dg m ^ m := by
      rw [← iteratedFDerivWithin_of_isOpen m hV_open hy]
      refine norm_iteratedFDerivWithin_comp_le hinv_on hg_on (nat_le_infty m)
        isOpen_Ioi.uniqueDiffOn hV_open.uniqueDiffOn (fun _ hx => hx) hy ?_ ?_
      · intro i hi
        rw [norm_iteratedFDerivWithin_one_div_Ioi i hgy_pos]
        have hfac : (i.factorial : ℝ) ≤ (m.factorial : ℝ) :=
          Nat.cast_le.mpr (Nat.factorial_le hi)
        have hpow_eq : (g y ^ (i + 1))⁻¹ = g y ^ (m - i) * (g y ^ (m + 1))⁻¹ := by
          have hexp : i + 1 + (m - i) = m + 1 := by omega
          have hmul : g y ^ (i + 1) * g y ^ (m - i) = g y ^ (m + 1) := by
            rw [← pow_add, hexp]
          have h1 : g y ^ (i + 1) ≠ 0 := ne_of_gt (pow_pos hgy_pos _)
          have h2 : g y ^ (m + 1) ≠ 0 := ne_of_gt hpow_pos
          field_simp [h1, h2]
          linarith
        have hpow_le : g y ^ (m - i) ≤ M0 ^ m :=
          (pow_le_pow_left₀ hgy_pos.le (hg_le_M0 y hy) (m - i)).trans
            (pow_le_pow_right₀ hM0_ge1 (Nat.sub_le m i))
        rw [hpow_eq]
        calc (i.factorial : ℝ) * (g y ^ (m - i) * (g y ^ (m + 1))⁻¹)
            ≤ (m.factorial : ℝ) * (M0 ^ m * (g y ^ (m + 1))⁻¹) :=
              mul_le_mul hfac (mul_le_mul_of_nonneg_right hpow_le (inv_nonneg.mpr hpow_pos.le))
                (mul_nonneg (pow_nonneg hgy_pos.le _) (inv_nonneg.mpr hpow_pos.le))
                (Nat.cast_nonneg _)
          _ = (m.factorial : ℝ) * M0 ^ m * (g y ^ (m + 1))⁻¹ := by ring
      · intro i hi1 him
        rw [iteratedFDerivWithin_of_isOpen i hV_open hy]
        have h1 : ‖iteratedFDeriv ℝ i g y‖ ≤ Ag i := hg_bound i y hy
        have h2 : Ag i ≤ Dg m :=
          (Finset.single_le_sum (fun j _ => hAg_nn j)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le him))).trans
            (le_add_of_nonneg_left zero_le_one)
        exact (h1.trans h2).trans (le_self_pow₀ (hDg_ge1 m) (by omega))
    have hmul := mul_le_mul_of_nonneg_right hcomp hpow_pos.le
    have hcancel :
        (m.factorial : ℝ) * ((m.factorial : ℝ) * M0 ^ m * (g y ^ (m + 1))⁻¹) * Dg m ^ m *
          g y ^ (m + 1) = B m := by
      have hne : g y ^ (m + 1) ≠ 0 := ne_of_gt hpow_pos
      dsimp only [B]
      field_simp [hne]
    rwa [hcancel] at hmul
  -- Weighted bounds on iterated derivatives of z = inv_g • v
  let Lv : Space n →L[ℝ] Space n := ContinuousLinearMap.id ℝ (Space n) - L
  have hv_fun : v = fun x => Lv x + (-P 0) := by
    funext x
    simp only [v, Lv, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply,
      hP_eq x]
    abel
  let Mv : ℝ := max 1 ‖Lv‖
  have hMv_ge1 : 1 ≤ Mv := le_max_left _ _
  have hMv_nn : 0 ≤ Mv := le_trans zero_le_one hMv_ge1
  let Z : ℕ → ℝ := fun m => ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * B i * Mv
  have hZ_nn : ∀ m, 0 ≤ Z m := fun m =>
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB_nn i)) hMv_nn
  have hz_ball : ∀ y ∈ V, ‖y - P y‖ ≤ g y → z y ∈ Metric.closedBall (0 : Space n) 1 := by
    intro y hy hv_le
    have hgy_pos : 0 < g y := hy
    rw [Metric.mem_closedBall, dist_zero_right]
    show ‖(1 / g y) • (y - P y)‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one hgy_pos.le), one_div]
    calc (g y)⁻¹ * ‖y - P y‖ ≤ (g y)⁻¹ * g y :=
          mul_le_mul_of_nonneg_left hv_le (inv_nonneg.mpr hgy_pos.le)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hgy_pos)
  have hz_bound : ∀ m y, y ∈ V → ‖y - P y‖ ≤ g y →
      ‖iteratedFDeriv ℝ m z y‖ * g y ^ m ≤ Z m := by
    intro m y hy hv_le
    have hgy_pos : 0 < g y := hy
    have hsmul := norm_iteratedFDerivWithin_smul_le hinv_g_on hv_cd.contDiffOn
      hV_open.uniqueDiffOn hy (n := m) (nat_le_infty m)
    rw [iteratedFDerivWithin_of_isOpen m hV_open hy] at hsmul
    have h1 := mul_le_mul_of_nonneg_right hsmul (pow_nonneg hgy_pos.le m)
    rw [Finset.sum_mul] at h1
    refine h1.trans (Finset.sum_le_sum fun i hi => ?_)
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [iteratedFDerivWithin_of_isOpen i hV_open hy,
      iteratedFDerivWithin_of_isOpen (m - i) hV_open hy]
    cases hd : m - i with
    | zero =>
      have him_eq : i = m := by omega
      subst him_eq
      rw [norm_iteratedFDeriv_zero]
      have hterm :
          ‖iteratedFDeriv ℝ i inv_g y‖ * ‖v y‖ * g y ^ i ≤ B i * Mv := by
        calc ‖iteratedFDeriv ℝ i inv_g y‖ * ‖v y‖ * g y ^ i
            ≤ ‖iteratedFDeriv ℝ i inv_g y‖ * g y * g y ^ i :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hv_le (norm_nonneg _))
                (pow_nonneg hgy_pos.le _)
          _ = ‖iteratedFDeriv ℝ i inv_g y‖ * g y ^ (i + 1) := by ring
          _ ≤ B i := hinv_g_bound i y hy
          _ = B i * 1 := (mul_one _).symm
          _ ≤ B i * Mv := mul_le_mul_of_nonneg_left hMv_ge1 (hB_nn i)
      calc (i.choose i : ℝ) * ‖iteratedFDeriv ℝ i inv_g y‖ * ‖v y‖ * g y ^ i
          = (i.choose i : ℝ) * (‖iteratedFDeriv ℝ i inv_g y‖ * ‖v y‖ * g y ^ i) := by ring
        _ ≤ (i.choose i : ℝ) * (B i * Mv) :=
          mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg _)
        _ = (i.choose i : ℝ) * B i * Mv := by ring
    | succ d =>
      cases d with
      | zero =>
        have hm_eq : m = i + 1 := by omega
        rw [hv_fun, (norm_iteratedFDeriv_clm_add_const Lv (-P 0) y).1, hm_eq]
        have hterm :
            ‖iteratedFDeriv ℝ i inv_g y‖ * ‖Lv‖ * g y ^ (i + 1) ≤ B i * Mv := by
          calc ‖iteratedFDeriv ℝ i inv_g y‖ * ‖Lv‖ * g y ^ (i + 1)
              = (‖iteratedFDeriv ℝ i inv_g y‖ * g y ^ (i + 1)) * ‖Lv‖ := by ring
            _ ≤ B i * Mv :=
              mul_le_mul (hinv_g_bound i y hy) (le_max_right 1 ‖Lv‖) (norm_nonneg _) (hB_nn i)
        calc ((i + 1).choose i : ℝ) * ‖iteratedFDeriv ℝ i inv_g y‖ * ‖Lv‖ * g y ^ (i + 1)
            = ((i + 1).choose i : ℝ) * (‖iteratedFDeriv ℝ i inv_g y‖ * ‖Lv‖ * g y ^ (i + 1)) := by
              ring
          _ ≤ ((i + 1).choose i : ℝ) * (B i * Mv) :=
            mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg _)
          _ = ((i + 1).choose i : ℝ) * B i * Mv := by ring
      | succ j =>
        rw [hv_fun, (norm_iteratedFDeriv_clm_add_const Lv (-P 0) y).2 j]
        simp only [mul_zero, zero_mul]
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB_nn i)) hMv_nn
  -- Uniform bounds on iterated derivatives of F on closedBall 0 1
  have hF_ball : ∀ i : ℕ, ∃ M : ℝ, ∀ w ∈ Metric.closedBall (0 : Space n) 1,
      ‖iteratedFDeriv ℝ i F w‖ ≤ M := fun i =>
    (isCompact_closedBall (0 : Space n) 1).exists_bound_of_continuousOn
      ((hF.of_le (nat_le_infty i)).continuous_iteratedFDeriv').continuousOn
  let MF : ℕ → ℝ := fun i => max (Classical.choose (hF_ball i)) 0
  have hMF_nn : ∀ i, 0 ≤ MF i := fun i => le_max_right _ _
  have hMF_le : ∀ i w, w ∈ Metric.closedBall (0 : Space n) 1 → ‖iteratedFDeriv ℝ i F w‖ ≤ MF i :=
    fun i w hw => (Classical.choose_spec (hF_ball i) w hw).trans (le_max_left _ _)
  -- Weighted bounds on iterated derivatives of h = F o z
  let CF : ℕ → ℝ := fun m => ∑ i ∈ Finset.range (m + 1), MF i
  let Dz : ℕ → ℝ := fun m => 1 + ∑ i ∈ Finset.range (m + 1), Z i
  have hDz_ge1 : ∀ m, 1 ≤ Dz m := fun m =>
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hZ_nn i)
  let H : ℕ → ℝ := fun m => (m.factorial : ℝ) * CF m * Dz m ^ m
  have hH_nn : ∀ m, 0 ≤ H m := fun m =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ => hMF_nn i))
      (pow_nonneg (le_trans zero_le_one (hDz_ge1 m)) _)
  have hh_bound : ∀ m y, y ∈ V → ‖y - P y‖ ≤ g y →
      ‖iteratedFDeriv ℝ m h y‖ * g y ^ m ≤ H m := by
    intro m y hy hv_le
    have hgy_pos : 0 < g y := hy
    have hpow_pos : 0 < g y ^ m := pow_pos hgy_pos m
    have hcomp :
        ‖iteratedFDeriv ℝ m h y‖ ≤ (m.factorial : ℝ) * CF m * (Dz m * (g y)⁻¹) ^ m := by
      rw [← iteratedFDerivWithin_of_isOpen m hV_open hy]
      refine norm_iteratedFDerivWithin_comp_le hF.contDiffOn hz_on (nat_le_infty m)
        uniqueDiffOn_univ hV_open.uniqueDiffOn (mapsTo_univ _ _) hy ?_ ?_
      · intro i hi
        rw [iteratedFDerivWithin_univ]
        exact (hMF_le i (z y) (hz_ball y hy hv_le)).trans
          (Finset.single_le_sum (fun j _ => hMF_nn j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
      · intro i hi1 him
        rw [iteratedFDerivWithin_of_isOpen i hV_open hy, mul_pow, inv_pow]
        have hz_i := hz_bound i y hy hv_le
        have hgi_pos : 0 < g y ^ i := pow_pos hgy_pos i
        have h1 : ‖iteratedFDeriv ℝ i z y‖ ≤ Z i * (g y ^ i)⁻¹ :=
          (le_mul_inv_iff₀ hgi_pos).mpr hz_i
        have h2 : Z i ≤ Dz m :=
          (Finset.single_le_sum (fun j _ => hZ_nn j)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le him))).trans
            (le_add_of_nonneg_left zero_le_one)
        have h3 : Z i ≤ Dz m ^ i := h2.trans (le_self_pow₀ (hDz_ge1 m) (by omega))
        exact h1.trans (mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr hgi_pos.le))
    have hmul := mul_le_mul_of_nonneg_right hcomp hpow_pos.le
    have hcancel :
        (m.factorial : ℝ) * CF m * (Dz m * (g y)⁻¹) ^ m * g y ^ m = H m := by
      have hne : g y ^ m ≠ 0 := ne_of_gt hpow_pos
      dsimp only [H]
      rw [mul_pow, inv_pow]
      field_simp [hne]
    rwa [hcancel] at hmul
  -- Final bound for g • h, id, and T
  let Kgh : ℝ := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Ag i * H (k - i) * M0 ^ i
  let Kid : ℝ := max (max R 0) 1 * M0 ^ k
  refine ⟨(Kid + Kgh) * M0, ?_⟩
  intro y hyR hpos hv_le
  have hy : y ∈ V := hpos
  have hgy_pos : 0 < g y := hpos
  have hgh_k : ‖iteratedFDeriv ℝ k (fun x => g x • h x) y‖ * g y ^ k ≤ Kgh := by
    have hsmul := norm_iteratedFDerivWithin_smul_le hg_on hh_on hV_open.uniqueDiffOn hy
      (n := k) (nat_le_infty k)
    rw [iteratedFDerivWithin_of_isOpen k hV_open hy] at hsmul
    have h1 := mul_le_mul_of_nonneg_right hsmul (pow_nonneg hgy_pos.le k)
    rw [Finset.sum_mul] at h1
    refine h1.trans (Finset.sum_le_sum fun i hi => ?_)
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [iteratedFDerivWithin_of_isOpen i hV_open hy,
      iteratedFDerivWithin_of_isOpen (k - i) hV_open hy]
    have hpow_split : g y ^ k = g y ^ i * g y ^ (k - i) := by
      rw [← pow_add, Nat.add_sub_of_le hik]
    rw [hpow_split]
    have hgi : g y ^ i ≤ M0 ^ i := pow_le_pow_left₀ hgy_pos.le (hg_le_M0 y hy) i
    calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i g y‖ * ‖iteratedFDeriv ℝ (k - i) h y‖ *
          (g y ^ i * g y ^ (k - i))
        = (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i g y‖ *
            (‖iteratedFDeriv ℝ (k - i) h y‖ * g y ^ (k - i)) * g y ^ i := by ring
      _ ≤ (k.choose i : ℝ) * Ag i * H (k - i) * M0 ^ i := by
        gcongr
        · exact hg_bound i y hy
        · exact hh_bound (k - i) y hy hv_le
  have hid_k : ‖iteratedFDeriv ℝ k (fun x : Space n => x) y‖ * g y ^ k ≤ Kid := by
    have h1 : ‖iteratedFDeriv ℝ k (fun x : Space n => x) y‖ ≤ max (max R 0) 1 := by
      have hid_eq : (fun x : Space n => x) = fun x => ContinuousLinearMap.id ℝ (Space n) x + 0 := by
        ext x; simp
      cases k with
      | zero =>
        rw [norm_iteratedFDeriv_zero]
        exact hyR.trans ((le_max_left R 0).trans (le_max_left _ 1))
      | succ k' =>
        cases k' with
        | zero =>
          rw [hid_eq, (norm_iteratedFDeriv_clm_add_const (ContinuousLinearMap.id ℝ (Space n)) 0 y).1]
          exact (ContinuousLinearMap.norm_id_le).trans (le_max_right _ 1)
        | succ j =>
          rw [hid_eq, (norm_iteratedFDeriv_clm_add_const (ContinuousLinearMap.id ℝ (Space n)) 0 y).2 j]
          exact le_trans zero_le_one (le_max_right _ 1)
    have h2 : g y ^ k ≤ M0 ^ k := pow_le_pow_left₀ hgy_pos.le (hg_le_M0 y hy) k
    exact mul_le_mul h1 h2 (pow_nonneg hgy_pos.le k)
      (le_trans zero_le_one (le_max_right _ 1))
  have hT_eq : T = (fun x : Space n => x) + (fun x => g x • h x) := by
    ext x i
    simp [T, g, h, z, inv_g, v, one_div]
  have hT_deriv :
      iteratedFDeriv ℝ k T y =
        iteratedFDeriv ℝ k (fun x : Space n => x) y +
          iteratedFDeriv ℝ k (fun x => g x • h x) y := by
    rw [hT_eq]
    exact iteratedFDeriv_add_apply
      (contDiff_id.contDiffAt.of_le (nat_le_infty k))
      ((hgh_on.contDiffAt (hV_open.mem_nhds hy)).of_le (nat_le_infty k))
  have hT_k : ‖iteratedFDeriv ℝ k T y‖ * g y ^ k ≤ Kid + Kgh := by
    rw [hT_deriv]
    calc ‖iteratedFDeriv ℝ k (fun x : Space n => x) y +
            iteratedFDeriv ℝ k (fun x => g x • h x) y‖ * g y ^ k
        ≤ (‖iteratedFDeriv ℝ k (fun x : Space n => x) y‖ +
            ‖iteratedFDeriv ℝ k (fun x => g x • h x) y‖) * g y ^ k :=
          mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hgy_pos.le k)
      _ = ‖iteratedFDeriv ℝ k (fun x : Space n => x) y‖ * g y ^ k +
            ‖iteratedFDeriv ℝ k (fun x => g x • h x) y‖ * g y ^ k := add_mul _ _ _
      _ ≤ Kid + Kgh := add_le_add hid_k hgh_k
  have hKid_nn : 0 ≤ Kid :=
    mul_nonneg (le_trans zero_le_one (le_max_right _ 1)) (pow_nonneg hM0_nn k)
  have hKgh_nn : 0 ≤ Kgh :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hAg_nn i)) (hH_nn (k - i)))
        (pow_nonneg hM0_nn i)
  calc ‖iteratedFDeriv ℝ k T y‖ * ρ (P y) ^ (k + 1)
      = (‖iteratedFDeriv ℝ k T y‖ * g y ^ k) * g y := by
        change (‖iteratedFDeriv ℝ k T y‖ * g y ^ (k + 1)) = _
        ring
    _ ≤ (Kid + Kgh) * M0 :=
      mul_le_mul hT_k (hg_le_M0 y hy) hgy_pos.le (add_nonneg hKid_nn hKgh_nn)
