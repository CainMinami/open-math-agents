import OMAStatements.S_arxiv_2506_03692_c2

/-!
Proof of `arxiv-2506.03692-c2`:
1. Parent Theorem 2 (`thm:eqv recast`) by matrix algebra.
2. Lemma 1 (`lem:SD-full`) by two applications of the real spectral theorem.
3. Global optimality, second-order KKT characterization, and strong Lagrangian
   duality across all cases (degenerate `c = 0`, easy case, hard case `c < g`,
   hard case `g ≤ c`).
4. Scalar secular function strict antitonicity, decay to `0`, easy-case unique
   root and unique global minimizer by IVT and completing the square.
5. Explicit `Fin 2` hard-case counterexample where `f(lam) < c` for all
   `lam > 0` while `lam = 0`, `ystar = ![√7 / 2, 1 / 2]` attains the global
   minimum `-1/4`.
-/

open Matrix Filter Topology
open scoped BigOperators

namespace LP5_2506

/-! ### Part 1: Parent Theorem 2 -/

private theorem part1_recast :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
      (T : (Matrix ι ι ℝ)ˣ) (a b₀ b₁ : ι → ℝ) (c₀ c₁ : ℝ)
      (A₀ A₁ : Matrix ι ι ℝ),
      A₀ = (T : Matrix ι ι ℝ) * diagonal a * (T : Matrix ι ι ℝ)ᵀ →
      A₁ = (T : Matrix ι ι ℝ) * (T : Matrix ι ι ℝ)ᵀ →
      (∃ x, x ⬝ᵥ (A₁ *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁ = 0) →
      let d := (↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b₁
      let e := (↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b₀
      let y := fun x => (T : Matrix ι ι ℝ)ᵀ *ᵥ x + d
      let c := d ⬝ᵥ d - c₁
      let b := diagonal a *ᵥ d - e
      let k := d ⬝ᵥ (diagonal a *ᵥ d) - 2 * (e ⬝ᵥ d) + c₀
      Function.Bijective y ∧ 0 ≤ c ∧
        ∀ x,
          x ⬝ᵥ (A₁ *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁ = y x ⬝ᵥ y x - c ∧
          x ⬝ᵥ (A₀ *ᵥ x) + 2 * (b₀ ⬝ᵥ x) + c₀ =
            y x ⬝ᵥ (diagonal a *ᵥ y x) - 2 * (b ⬝ᵥ y x) + k := by
  intro ι _ _ T a b₀ b₁ c₀ c₁ A₀ A₁ hA₀ hA₁ hfeas
  dsimp only
  set d : ι → ℝ := (↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b₁
  set e : ι → ℝ := (↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b₀
  set y : (ι → ℝ) → (ι → ℝ) := fun x => (T : Matrix ι ι ℝ)ᵀ *ᵥ x + d
  set c : ℝ := d ⬝ᵥ d - c₁
  set b : ι → ℝ := diagonal a *ᵥ d - e
  set k : ℝ := d ⬝ᵥ (diagonal a *ᵥ d) - 2 * (e ⬝ᵥ d) + c₀
  have hTTinv : (T : Matrix ι ι ℝ) * (↑T⁻¹ : Matrix ι ι ℝ) = 1 := T.mul_inv
  have hTinvT : (↑T⁻¹ : Matrix ι ι ℝ) * (T : Matrix ι ι ℝ) = 1 := T.inv_mul
  have hT_tr_inv : (T : Matrix ι ι ℝ)ᵀ * (↑T⁻¹ : Matrix ι ι ℝ)ᵀ = 1 := by
    rw [← transpose_mul, hTinvT, transpose_one]
  have hT_inv_tr : (↑T⁻¹ : Matrix ι ι ℝ)ᵀ * (T : Matrix ι ι ℝ)ᵀ = 1 := by
    rw [← transpose_mul, hTTinv, transpose_one]
  have hTd : (T : Matrix ι ι ℝ) *ᵥ d = b₁ := by
    dsimp only [d]; rw [mulVec_mulVec, hTTinv, one_mulVec]
  have hTe : (T : Matrix ι ι ℝ) *ᵥ e = b₀ := by
    dsimp only [e]; rw [mulVec_mulVec, hTTinv, one_mulVec]
  have hbij : Function.Bijective y := by
    refine Function.bijective_iff_has_inverse.mpr ⟨fun z => (↑T⁻¹ : Matrix ι ι ℝ)ᵀ *ᵥ (z - d), ?_, ?_⟩
    · intro x
      dsimp only [y]
      rw [add_sub_cancel_right, mulVec_mulVec, hT_inv_tr, one_mulVec]
    · intro z
      dsimp only [y]
      rw [mulVec_mulVec, hT_tr_inv, one_mulVec, sub_add_cancel]
  have hvm : ∀ x : ι → ℝ, x ᵥ* (T : Matrix ι ι ℝ) = (T : Matrix ι ι ℝ)ᵀ *ᵥ x := fun x => by
    ext j; simp [vecMul, mulVec, dotProduct, mul_comm]
  have hid : ∀ x : ι → ℝ,
      x ⬝ᵥ (A₁ *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁ = y x ⬝ᵥ y x - c ∧
      x ⬝ᵥ (A₀ *ᵥ x) + 2 * (b₀ ⬝ᵥ x) + c₀ =
        y x ⬝ᵥ (diagonal a *ᵥ y x) - 2 * (b ⬝ᵥ y x) + k := by
    intro x
    set u : ι → ℝ := (T : Matrix ι ι ℝ)ᵀ *ᵥ x
    have hq1 : x ⬝ᵥ (A₁ *ᵥ x) = u ⬝ᵥ u := by
      rw [hA₁, ← mulVec_mulVec, dotProduct_mulVec, hvm]
    have hq0 : x ⬝ᵥ (A₀ *ᵥ x) = u ⬝ᵥ (diagonal a *ᵥ u) := by
      rw [hA₀, mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, hvm, ← mulVec_mulVec]
    have hl1 : b₁ ⬝ᵥ x = d ⬝ᵥ u := by
      rw [← hTd, dotProduct_comm, dotProduct_mulVec, hvm, dotProduct_comm]
    have hl0 : b₀ ⬝ᵥ x = e ⬝ᵥ u := by
      rw [← hTe, dotProduct_comm, dotProduct_mulVec, hvm, dotProduct_comm]
    have hsym_d : u ⬝ᵥ (diagonal a *ᵥ d) = d ⬝ᵥ (diagonal a *ᵥ u) := by
      simp [dotProduct, mulVec_diagonal]; refine Finset.sum_congr rfl fun i _ => by ring
    constructor
    · rw [hq1, hl1]
      dsimp only [y, c]
      simp only [dotProduct_add, add_dotProduct]
      rw [dotProduct_comm u d]
      ring
    · rw [hq0, hl0]
      dsimp only [y, b, k]
      change u ⬝ᵥ (diagonal a *ᵥ u) + 2 * (e ⬝ᵥ u) + c₀ =
        (u + d) ⬝ᵥ (diagonal a *ᵥ (u + d)) - 2 * ((diagonal a *ᵥ d - e) ⬝ᵥ (u + d)) +
          (d ⬝ᵥ (diagonal a *ᵥ d) - 2 * (e ⬝ᵥ d) + c₀)
      simp only [mulVec_add, dotProduct_add, add_dotProduct, sub_dotProduct]
      have hc1 : u ⬝ᵥ (diagonal a *ᵥ d) = d ⬝ᵥ (diagonal a *ᵥ u) := hsym_d
      have hc2 : (diagonal a *ᵥ d) ⬝ᵥ u = d ⬝ᵥ (diagonal a *ᵥ u) := by
        rw [dotProduct_comm, hsym_d]
      have hc3 : (diagonal a *ᵥ d) ⬝ᵥ d = d ⬝ᵥ (diagonal a *ᵥ d) := dotProduct_comm _ _
      rw [hc1, hc2, hc3]
      ring
  have hc_nn : 0 ≤ c := by
    rcases hfeas with ⟨x0, hx0⟩
    have h := (hid x0).1
    rw [hx0] at h
    have hsq : 0 ≤ y x0 ⬝ᵥ y x0 := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    linarith
  exact ⟨hbij, hc_nn, hid⟩

/-! ### Part 2: Simultaneous diagonalization (Lemma 1) -/

private theorem part2_sd_full :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A₀ A₁ : Matrix ι ι ℝ),
      A₀.IsSymm → A₁.PosDef →
      ∃ (T : (Matrix ι ι ℝ)ˣ) (a : ι → ℝ),
        A₀ = (T : Matrix ι ι ℝ) * diagonal a * (T : Matrix ι ι ℝ)ᵀ ∧
        A₁ = (T : Matrix ι ι ℝ) * (T : Matrix ι ι ℝ)ᵀ := by
  intro ι _ _ A₀ A₁ hA₀ hA₁
  have h1H : A₁.IsHermitian := hA₁.isHermitian
  let U₁ : Matrix ι ι ℝ := h1H.eigenvectorUnitary
  have hU1_mul : U₁ * U₁ᵀ = 1 := by
    have := Unitary.coe_mul_star_self h1H.eigenvectorUnitary
    simpa [U₁, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hU1_tr_mul : U₁ᵀ * U₁ = 1 := by
    have := Unitary.coe_star_mul_self h1H.eigenvectorUnitary
    simpa [U₁, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hA1_spec : A₁ = U₁ * diagonal h1H.eigenvalues * U₁ᵀ := by
    have h := h1H.spectral_theorem
    simpa [U₁, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h
  have hpos1 : ∀ i : ι, 0 < h1H.eigenvalues i := hA₁.eigenvalues_pos
  let rt : ι → ℝ := fun i => Real.sqrt (h1H.eigenvalues i)
  let rti : ι → ℝ := fun i => (rt i)⁻¹
  have hrt_pos : ∀ i, 0 < rt i := fun i => Real.sqrt_pos.mpr (hpos1 i)
  have hrt_mul_rti : diagonal rt * diagonal rti = 1 := by
    rw [diagonal_mul_diagonal]
    have hfun : (fun i => rt i * rti i) = fun _ => (1 : ℝ) := funext fun i =>
      mul_inv_cancel₀ (hrt_pos i).ne'
    rw [hfun, diagonal_one]
  have hrti_mul_rt : diagonal rti * diagonal rt = 1 := by
    rw [diagonal_mul_diagonal]
    have hfun : (fun i => rti i * rt i) = fun _ => (1 : ℝ) := funext fun i =>
      inv_mul_cancel₀ (hrt_pos i).ne'
    rw [hfun, diagonal_one]
  have hrt_sq : diagonal rt * diagonal rt = diagonal h1H.eigenvalues := by
    rw [diagonal_mul_diagonal]
    congr 1
    exact funext fun i => Real.mul_self_sqrt (hpos1 i).le
  let S : Matrix ι ι ℝ := U₁ * diagonal rt
  let Si : Matrix ι ι ℝ := diagonal rti * U₁ᵀ
  have hSSi : S * Si = 1 := by
    calc S * Si = U₁ * (diagonal rt * diagonal rti) * U₁ᵀ := by simp only [S, Si, Matrix.mul_assoc]
      _ = U₁ * U₁ᵀ := by rw [hrt_mul_rti, Matrix.mul_one]
      _ = 1 := hU1_mul
  have hSiS : Si * S = 1 := by
    calc Si * S = diagonal rti * (U₁ᵀ * U₁) * diagonal rt := by simp only [S, Si, Matrix.mul_assoc]
      _ = diagonal rti * diagonal rt := by rw [hU1_tr_mul, Matrix.mul_one]
      _ = 1 := hrti_mul_rt
  have hSS_tr : S * Sᵀ = A₁ := by
    rw [hA1_spec]
    calc S * Sᵀ = U₁ * (diagonal rt * diagonal rt) * U₁ᵀ := by
            simp only [S, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
      _ = U₁ * diagonal h1H.eigenvalues * U₁ᵀ := by rw [hrt_sq]
  let M : Matrix ι ι ℝ := Si * A₀ * Siᵀ
  have hM_symm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [M, transpose_mul, hA₀.eq, Matrix.mul_assoc]
  let U : Matrix ι ι ℝ := hM_symm.eigenvectorUnitary
  have hU_mul : U * Uᵀ = 1 := by
    have := Unitary.coe_mul_star_self hM_symm.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hU_tr_mul : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hM_symm.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hM_spec : M = U * diagonal hM_symm.eigenvalues * Uᵀ := by
    have h := hM_symm.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h
  let Tmat : Matrix ι ι ℝ := S * U
  let Tinv : Matrix ι ι ℝ := Uᵀ * Si
  have hTTinv : Tmat * Tinv = 1 := by
    calc Tmat * Tinv = S * (U * Uᵀ) * Si := by simp [Tmat, Tinv, Matrix.mul_assoc]
      _ = S * Si := by rw [hU_mul, Matrix.mul_one]
      _ = 1 := hSSi
  have hTinvT : Tinv * Tmat = 1 := by
    calc Tinv * Tmat = Uᵀ * (Si * S) * U := by simp [Tmat, Tinv, Matrix.mul_assoc]
      _ = Uᵀ * U := by rw [hSiS, Matrix.mul_one]
      _ = 1 := hU_tr_mul
  let T : (Matrix ι ι ℝ)ˣ := ⟨Tmat, Tinv, hTTinv, hTinvT⟩
  refine ⟨T, hM_symm.eigenvalues, ?_, ?_⟩
  · have hSMS : S * M * Sᵀ = A₀ := by
      have hSiS_tr : Siᵀ * Sᵀ = 1 := by rw [← transpose_mul, hSSi, transpose_one]
      calc S * M * Sᵀ = (S * Si) * A₀ * (Siᵀ * Sᵀ) := by simp [M, Matrix.mul_assoc]
        _ = A₀ := by rw [hSSi, hSiS_tr, Matrix.one_mul, Matrix.mul_one]
    calc A₀ = S * M * Sᵀ := hSMS.symm
      _ = S * (U * diagonal hM_symm.eigenvalues * Uᵀ) * Sᵀ := by
            exact congrArg (fun X => S * X * Sᵀ) hM_spec
      _ = (T : Matrix ι ι ℝ) * diagonal hM_symm.eigenvalues * (T : Matrix ι ι ℝ)ᵀ := by
            simp [T, Tmat, transpose_mul, Matrix.mul_assoc]
  · calc A₁ = S * Sᵀ := hSS_tr.symm
      _ = S * (U * Uᵀ) * Sᵀ := by rw [hU_mul, Matrix.mul_one]
      _ = (T : Matrix ι ι ℝ) * (T : Matrix ι ι ℝ)ᵀ := by
            simp [T, Tmat, transpose_mul, Matrix.mul_assoc]

/-! ### Part 4: Scalar secular equation helpers -/

private lemma secular_strictAnti {ι : Type} [Fintype ι] (a b : ι → ℝ) (am : ℝ)
    (ham : ∀ i, am ≤ a i) (hb : b ≠ 0) :
    StrictAntiOn (fun lam : ℝ => ∑ i : ι, (b i) ^ 2 / (a i + lam) ^ 2) (Set.Ioi (-am)) := by
  have ⟨i0, hi0⟩ : ∃ i, b i ≠ 0 := Function.ne_iff.mp hb
  intro x hx y hy hxy
  dsimp only
  refine Finset.sum_lt_sum ?_ ⟨i0, Finset.mem_univ i0, ?_⟩
  · intro i _
    have hpx : 0 < a i + x := by linarith [ham i, Set.mem_Ioi.mp hx]
    have hpy : 0 < a i + y := by linarith [ham i, Set.mem_Ioi.mp hy]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hpx 2)
      (pow_le_pow_left₀ hpx.le (by linarith) 2)
  · have hpx : 0 < a i0 + x := by linarith [ham i0, Set.mem_Ioi.mp hx]
    have hpy : 0 < a i0 + y := by linarith [ham i0, Set.mem_Ioi.mp hy]
    exact div_lt_div_of_pos_left (sq_pos_of_ne_zero hi0) (pow_pos hpx 2)
      (pow_lt_pow_left₀ (by linarith) hpx.le (by norm_num))

private lemma secular_tendsto_zero {ι : Type} [Fintype ι] (a b : ι → ℝ) :
    Tendsto (fun lam : ℝ => ∑ i : ι, (b i) ^ 2 / (a i + lam) ^ 2) atTop (nhds 0) := by
  have hsum : (0 : ℝ) = ∑ _i : ι, (0 : ℝ) := by simp
  rw [hsum]
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  have hadd : Tendsto (fun lam : ℝ => a i + lam) atTop atTop :=
    tendsto_atTop_add_const_left atTop (a i) tendsto_id
  have hsq : Tendsto (fun lam : ℝ => (a i + lam) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hadd
  exact tendsto_const_nhds.div_atTop hsq

private lemma secular_solve_easy {ι : Type} [Fintype ι] (a b : ι → ℝ) (am c : ℝ)
    (hc : 0 < c) (ham : ∀ i, am ≤ a i) (hmin : ∃ i, a i = am ∧ b i ≠ 0) :
    ∃! lam : ℝ, -am < lam ∧ (∑ i : ι, (b i) ^ 2 / (a i + lam) ^ 2) = c := by
  rcases hmin with ⟨i0, hi0_a, hi0_b⟩
  let f : ℝ → ℝ := fun lam => ∑ i : ι, (b i) ^ 2 / (a i + lam) ^ 2
  have hb_ne : b ≠ 0 := fun h => hi0_b (congrFun h i0)
  have hanti := secular_strictAnti a b am ham hb_ne
  let lo : ℝ := -am + |b i0| / (2 * Real.sqrt c)
  have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hlo_gt : -am < lo := by
    dsimp only [lo]
    have : 0 < |b i0| / (2 * Real.sqrt c) := div_pos (abs_pos.mpr hi0_b) (by linarith)
    linarith
  have hflo : c ≤ f lo := by
    have hterm : c ≤ (b i0) ^ 2 / (a i0 + lo) ^ 2 := by
      have hden : a i0 + lo = |b i0| / (2 * Real.sqrt c) := by
        rw [hi0_a]; dsimp only [lo]; ring
      rw [hden, div_pow, sq_abs]
      have hsq : (2 * Real.sqrt c) ^ 2 = 4 * c := by
        rw [mul_pow, Real.sq_sqrt hc.le]; ring
      rw [hsq]
      have hb2 : (b i0) ^ 2 ≠ 0 := pow_ne_zero 2 hi0_b
      field_simp [hb2, hc.ne']
      linarith
    exact hterm.trans (Finset.single_le_sum (f := fun i => (b i) ^ 2 / (a i + lo) ^ 2)
      (fun i _ => div_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i0))
  have hhi_ex : ∃ hi : ℝ, lo ≤ hi ∧ f hi ≤ c := by
    have hev := (secular_tendsto_zero a b).eventually (gt_mem_nhds hc)
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨M, hM⟩
    exact ⟨max lo M, le_max_left _ _, (hM _ (le_max_right _ _)).le⟩
  rcases hhi_ex with ⟨hi, hlohi, hfhi⟩
  have hcont : ContinuousOn f (Set.Icc lo hi) := by
    refine continuousOn_finsetSum Finset.univ fun i _ => ?_
    refine continuousOn_const.div ?_ ?_
    · exact (continuous_const.add continuous_id).pow 2 |>.continuousOn
    · intro x hx
      have hp : 0 < a i + x := by linarith [ham i, hlo_gt, hx.1]
      exact pow_ne_zero 2 hp.ne'
  have hivt := intermediate_value_Icc' hlohi hcont
  obtain ⟨lam, hlam_mem, hflam⟩ := hivt ⟨hfhi, hflo⟩
  have hlam_gt : -am < lam := lt_of_lt_of_le hlo_gt hlam_mem.1
  refine ⟨lam, ⟨hlam_gt, hflam⟩, ?_⟩
  rintro lam' ⟨hlam'_gt, hflam'⟩
  exact hanti.injOn hlam'_gt hlam_gt (hflam'.trans hflam.symm)

private lemma secular_solve_hard_gt {ι : Type} [Fintype ι] (a b : ι → ℝ) (am c : ℝ)
    (hc : 0 < c) (ham : ∀ i, am ≤ a i) (hhard : ∀ i, a i = am → b i = 0)
    (hgt : c < ∑ i : ι, (b i) ^ 2 / (a i - am) ^ 2) :
    ∃ lam : ℝ, -am < lam ∧ (∑ i : ι, (b i) ^ 2 / (a i + lam) ^ 2) = c := by
  let f : ℝ → ℝ := fun lam => ∑ i : ι, (b i) ^ 2 / (a i + lam) ^ 2
  have hflo : c < f (-am) := by
    simpa [f, sub_eq_add_neg] using hgt
  have hhi_ex : ∃ hi : ℝ, -am ≤ hi ∧ f hi ≤ c := by
    have hev := (secular_tendsto_zero a b).eventually (gt_mem_nhds hc)
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨M, hM⟩
    exact ⟨max (-am) M, le_max_left _ _, (hM _ (le_max_right _ _)).le⟩
  rcases hhi_ex with ⟨hi, hlohi, hfhi⟩
  have hcont : ContinuousOn f (Set.Icc (-am) hi) := by
    refine continuousOn_finsetSum Finset.univ fun i _ => ?_
    by_cases hbi : b i = 0
    · simp only [hbi, zero_pow (by norm_num : 2 ≠ 0), zero_div]
      exact continuousOn_const
    · refine continuousOn_const.div ?_ ?_
      · exact (continuous_const.add continuous_id).pow 2 |>.continuousOn
      · intro x hx
        have hlt : am < a i := lt_of_le_of_ne (ham i) (fun h => hbi (hhard i h.symm))
        have hp : 0 < a i + x := by linarith [hx.1]
        exact pow_ne_zero 2 hp.ne'
  obtain ⟨lam, hlam_mem, hflam⟩ := intermediate_value_Icc' hlohi hcont ⟨hfhi, hflo.le⟩
  refine ⟨lam, lt_of_le_of_ne hlam_mem.1 ?_, hflam⟩
  intro heq
  rw [heq, hflam] at hflo
  exact lt_irrefl c hflo

private lemma diag_quad_diff {ι : Type} [Fintype ι] [DecidableEq ι]
    (a b y ys : ι → ℝ) (c lam : ℝ)
    (hys_c : ys ⬝ᵥ ys = c) (hy_c : y ⬝ᵥ y = c)
    (hkkt : ∀ i : ι, (a i + lam) * ys i = b i) :
    (y ⬝ᵥ (diagonal a *ᵥ y) - 2 * (b ⬝ᵥ y)) -
    (ys ⬝ᵥ (diagonal a *ᵥ ys) - 2 * (b ⬝ᵥ ys)) =
      ∑ i : ι, (a i + lam) * (y i - ys i) ^ 2 := by
  have h1 : y ⬝ᵥ (diagonal a *ᵥ y) - 2 * (b ⬝ᵥ y) =
      (∑ i : ι, (a i + lam) * (y i) ^ 2 - 2 * ∑ i : ι, b i * y i) - lam * c := by
    rw [← hy_c]
    simp only [dotProduct, mulVec_diagonal, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have h2 : ys ⬝ᵥ (diagonal a *ᵥ ys) - 2 * (b ⬝ᵥ ys) =
      (∑ i : ι, (a i + lam) * (ys i) ^ 2 - 2 * ∑ i : ι, b i * ys i) - lam * c := by
    rw [← hys_c]
    simp only [dotProduct, mulVec_diagonal, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2]
  have hsub :
      ((∑ i : ι, (a i + lam) * y i ^ 2 - 2 * ∑ i : ι, b i * y i) - lam * c) -
      ((∑ i : ι, (a i + lam) * ys i ^ 2 - 2 * ∑ i : ι, b i * ys i) - lam * c) =
      ∑ i : ι, ((a i + lam) * y i ^ 2 - 2 * b i * y i - ((a i + lam) * ys i ^ 2 - 2 * b i * ys i)) := by
    rw [sub_sub_sub_cancel_right]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsub]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hk := hkkt i
  linear_combination 2 * y i * hk - 2 * ys i * hk

/-! ### Part 3: Full QCQP global optimality, KKT, and strong duality -/

private theorem part3_global_kkt_duality :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (A₀ A₁ : Matrix ι ι ℝ) (b₀ b₁ : ι → ℝ) (c₀ c₁ : ℝ),
      A₀.IsSymm → A₁.PosDef →
      (∃ x, x ⬝ᵥ (A₁ *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁ < 0) →
      (∃ (xstar : ι → ℝ) (lam : ℝ),
        xstar ⬝ᵥ (A₁ *ᵥ xstar) + 2 * (b₁ ⬝ᵥ xstar) + c₁ = 0 ∧
        (∀ x, x ⬝ᵥ (A₁ *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁ = 0 →
          xstar ⬝ᵥ (A₀ *ᵥ xstar) + 2 * (b₀ ⬝ᵥ xstar) + c₀ ≤
            x ⬝ᵥ (A₀ *ᵥ x) + 2 * (b₀ ⬝ᵥ x) + c₀) ∧
        (A₀ + lam • A₁).PosSemidef ∧
        (A₀ + lam • A₁) *ᵥ xstar + (b₀ + lam • b₁) = 0 ∧
        sSup {val : ℝ | ∃ μ : ℝ, (A₀ + μ • A₁).PosSemidef ∧
          ∀ x, val ≤ x ⬝ᵥ (A₀ *ᵥ x) + 2 * (b₀ ⬝ᵥ x) + c₀ +
            μ * (x ⬝ᵥ (A₁ *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁)} =
          xstar ⬝ᵥ (A₀ *ᵥ xstar) + 2 * (b₀ ⬝ᵥ xstar) + c₀) ∧
      (∀ (xstar : ι → ℝ) (lam : ℝ),
        xstar ⬝ᵥ (A₁ *ᵥ xstar) + 2 * (b₁ ⬝ᵥ xstar) + c₁ = 0 →
        (A₀ + lam • A₁).PosSemidef →
        (A₀ + lam • A₁) *ᵥ xstar + (b₀ + lam • b₁) = 0 →
        ∀ x, x ⬝ᵥ (A₁ *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁ = 0 →
          xstar ⬝ᵥ (A₀ *ᵥ xstar) + 2 * (b₀ ⬝ᵥ xstar) + c₀ ≤
            x ⬝ᵥ (A₀ *ᵥ x) + 2 * (b₀ ⬝ᵥ x) + c₀) := by
  intro ι _ _ _ A₀ A₁ b₀ b₁ c₀ c₁ hA₀ hA₁ hfeas
  have hL_psd_suff : ∀ (xstar : ι → ℝ) (lam : ℝ),
      xstar ⬝ᵥ (A₁ *ᵥ xstar) + 2 * (b₁ ⬝ᵥ xstar) + c₁ = 0 →
      (A₀ + lam • A₁).PosSemidef →
      (A₀ + lam • A₁) *ᵥ xstar + (b₀ + lam • b₁) = 0 →
      ∀ x, x ⬝ᵥ (A₁ *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁ = 0 →
        xstar ⬝ᵥ (A₀ *ᵥ xstar) + 2 * (b₀ ⬝ᵥ xstar) + c₀ ≤
          x ⬝ᵥ (A₀ *ᵥ x) + 2 * (b₀ ⬝ᵥ x) + c₀ := by
    intro xstar lam hfx hpsd hkkt x hx
    set M := A₀ + lam • A₁
    set g := b₀ + lam • b₁
    have hMsym : M.IsSymm := by
      have h1 : A₁.IsSymm := by
        have := hA₁.isHermitian
        rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
      exact hA₀.add (h1.smul lam)
    have hnn : 0 ≤ (x - xstar) ⬝ᵥ (M *ᵥ (x - xstar)) := by
      have := hpsd.dotProduct_mulVec_nonneg (x - xstar)
      simpa using this
    have hquad : (x - xstar) ⬝ᵥ (M *ᵥ (x - xstar)) =
        (x ⬝ᵥ (A₀ *ᵥ x) + 2 * (b₀ ⬝ᵥ x) + c₀ + lam * (x ⬝ᵥ (A₁ *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁)) -
        (xstar ⬝ᵥ (A₀ *ᵥ xstar) + 2 * (b₀ ⬝ᵥ xstar) + c₀ +
          lam * (xstar ⬝ᵥ (A₁ *ᵥ xstar) + 2 * (b₁ ⬝ᵥ xstar) + c₁)) := by
      have hsym_cross : x ⬝ᵥ (M *ᵥ xstar) = xstar ⬝ᵥ (M *ᵥ x) := by
        rw [dotProduct_mulVec, ← transpose_transpose M, vecMul_transpose, transpose_transpose,
            hMsym.eq, dotProduct_comm]
      have hgx : M *ᵥ xstar = -g := eq_neg_of_add_eq_zero_left hkkt
      have h1 : (x - xstar) ⬝ᵥ (M *ᵥ (x - xstar)) =
          x ⬝ᵥ (M *ᵥ x) - 2 * (x ⬝ᵥ (M *ᵥ xstar)) + xstar ⬝ᵥ (M *ᵥ xstar) := by
        simp only [mulVec_sub, dotProduct_sub, sub_dotProduct, hsym_cross]
        ring
      have h2 : x ⬝ᵥ (M *ᵥ xstar) = -(g ⬝ᵥ x) := by
        rw [hgx, dotProduct_neg, dotProduct_comm]
      have h3 : xstar ⬝ᵥ (M *ᵥ xstar) = -(g ⬝ᵥ xstar) := by
        rw [hgx, dotProduct_neg, dotProduct_comm]
      rw [h1, h2, h3]
      simp only [M, g, add_mulVec, smul_mulVec, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul] at h3 ⊢
      linear_combination h3
    rw [hfx, hx, mul_zero, add_zero, add_zero] at hquad
    linarith
  refine ⟨?_, hL_psd_suff⟩
  -- Simultaneously diagonalize A₀, A₁
  obtain ⟨T, a, hA0_eq, hA1_eq⟩ := part2_sd_full ι A₀ A₁ hA₀ hA₁
  -- Derive a feasible point on = 0 from the strict feasibility point (< 0) and T
  have hvm : ∀ x : ι → ℝ, x ᵥ* (T : Matrix ι ι ℝ) = (T : Matrix ι ι ℝ)ᵀ *ᵥ x := fun x => by
    ext j; simp [vecMul, mulVec, dotProduct, mul_comm]
  have hfeas_eq : ∃ x, x ⬝ᵥ (A₁ *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁ = 0 := by
    rcases hfeas with ⟨x0, hx0⟩
    set d : ι → ℝ := (↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b₁
    have hTTinv : (T : Matrix ι ι ℝ) * (↑T⁻¹ : Matrix ι ι ℝ) = 1 := T.mul_inv
    have hTd : (T : Matrix ι ι ℝ) *ᵥ d = b₁ := by dsimp only [d]; rw [mulVec_mulVec, hTTinv, one_mulVec]
    have hT_tr_inv : (T : Matrix ι ι ℝ)ᵀ * (↑T⁻¹ : Matrix ι ι ℝ)ᵀ = 1 := by
      rw [← transpose_mul, T.inv_mul, transpose_one]
    have hq_id : ∀ x : ι → ℝ, x ⬝ᵥ (A₁ *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁ =
        ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d) ⬝ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d) - (d ⬝ᵥ d - c₁) := by
      intro x
      set u : ι → ℝ := (T : Matrix ι ι ℝ)ᵀ *ᵥ x
      have hq1 : x ⬝ᵥ (A₁ *ᵥ x) = u ⬝ᵥ u := by
        rw [hA1_eq, ← mulVec_mulVec, dotProduct_mulVec, hvm]
      have hl1 : b₁ ⬝ᵥ x = d ⬝ᵥ u := by
        rw [← hTd, dotProduct_comm, dotProduct_mulVec, hvm, dotProduct_comm]
      rw [hq1, hl1]; simp only [dotProduct_add, add_dotProduct]; rw [dotProduct_comm u d]; ring
    have hc_pos0 : 0 < d ⬝ᵥ d - c₁ := by
      have h := hq_id x0
      have hsq : 0 ≤ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x0 + d) ⬝ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x0 + d) :=
        Finset.sum_nonneg fun i _ => mul_self_nonneg _
      linarith
    let i_pick : ι := Classical.arbitrary ι
    let y0 : ι → ℝ := fun i => if i = i_pick then Real.sqrt (d ⬝ᵥ d - c₁) else 0
    refine ⟨(↑T⁻¹ : Matrix ι ι ℝ)ᵀ *ᵥ (y0 - d), ?_⟩
    rw [hq_id]
    have hy0_eq : (T : Matrix ι ι ℝ)ᵀ *ᵥ ((↑T⁻¹ : Matrix ι ι ℝ)ᵀ *ᵥ (y0 - d)) + d = y0 := by
      rw [mulVec_mulVec, hT_tr_inv, one_mulVec, sub_add_cancel]
    rw [hy0_eq]
    have hy0_sq : y0 ⬝ᵥ y0 = d ⬝ᵥ d - c₁ := by
      simp only [dotProduct, y0]
      rw [Finset.sum_eq_single i_pick]
      · rw [if_pos rfl]
        exact Real.mul_self_sqrt (by simpa [dotProduct] using hc_pos0.le)
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ i_pick) h
    rw [hy0_sq, sub_self]
  obtain ⟨hbij, hc_nn, hid⟩ := part1_recast ι T a b₀ b₁ c₀ c₁ A₀ A₁ hA0_eq hA1_eq hfeas_eq
  dsimp only at hbij hc_nn hid
  set d : ι → ℝ := (↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b₁
  set e : ι → ℝ := (↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b₀
  set ymap : (ι → ℝ) → (ι → ℝ) := fun x => (T : Matrix ι ι ℝ)ᵀ *ᵥ x + d
  set c : ℝ := d ⬝ᵥ d - c₁
  set b : ι → ℝ := diagonal a *ᵥ d - e
  set k : ℝ := d ⬝ᵥ (diagonal a *ᵥ d) - 2 * (e ⬝ᵥ d) + c₀
  have hTTinv : (T : Matrix ι ι ℝ) * (↑T⁻¹ : Matrix ι ι ℝ) = 1 := T.mul_inv
  have hTd : (T : Matrix ι ι ℝ) *ᵥ d = b₁ := by dsimp only [d]; rw [mulVec_mulVec, hTTinv, one_mulVec]
  have hTe : (T : Matrix ι ι ℝ) *ᵥ e = b₀ := by dsimp only [e]; rw [mulVec_mulVec, hTTinv, one_mulVec]
  -- Pick minimum eigenvalue am and index i0
  let s_a := Finset.univ.image a
  have hne_a : s_a.Nonempty := (Finset.univ_nonempty : (Finset.univ : Finset ι).Nonempty).image a
  let am : ℝ := s_a.min' hne_a
  have ham : ∀ i : ι, am ≤ a i := fun i => Finset.min'_le s_a (a i) (Finset.mem_image_of_mem a (Finset.mem_univ i))
  obtain ⟨i0, _, hi0_a⟩ := Finset.mem_image.mp (Finset.min'_mem s_a hne_a)
  -- Helper: pull back (ystar, lam) to x-space
  have hpull : ∀ (ys : ι → ℝ) (lam : ℝ),
      -am ≤ lam → ys ⬝ᵥ ys = c → (∀ i : ι, (a i + lam) * ys i = b i) →
      ∃ xstar : ι → ℝ,
        xstar ⬝ᵥ (A₁ *ᵥ xstar) + 2 * (b₁ ⬝ᵥ xstar) + c₁ = 0 ∧
        (∀ x, x ⬝ᵥ (A₁ *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁ = 0 →
          xstar ⬝ᵥ (A₀ *ᵥ xstar) + 2 * (b₀ ⬝ᵥ xstar) + c₀ ≤
            x ⬝ᵥ (A₀ *ᵥ x) + 2 * (b₀ ⬝ᵥ x) + c₀) ∧
        (A₀ + lam • A₁).PosSemidef ∧
        (A₀ + lam • A₁) *ᵥ xstar + (b₀ + lam • b₁) = 0 ∧
        sSup {val : ℝ | ∃ μ : ℝ, (A₀ + μ • A₁).PosSemidef ∧
          ∀ x, val ≤ x ⬝ᵥ (A₀ *ᵥ x) + 2 * (b₀ ⬝ᵥ x) + c₀ +
            μ * (x ⬝ᵥ (A₁ *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁)} =
          xstar ⬝ᵥ (A₀ *ᵥ xstar) + 2 * (b₀ ⬝ᵥ xstar) + c₀ := by
    intro ys lam hlam_ge hys_c hkkt_y
    obtain ⟨xstar, hxstar_y⟩ := hbij.2 ys
    have hfeas_x : xstar ⬝ᵥ (A₁ *ᵥ xstar) + 2 * (b₁ ⬝ᵥ xstar) + c₁ = 0 := by
      rw [(hid xstar).1]; change ymap xstar ⬝ᵥ ymap xstar - c = 0; rw [hxstar_y, hys_c, sub_self]
    have hpsd_x : (A₀ + lam • A₁).PosSemidef := by
      have hfac : A₀ + lam • A₁ = (T : Matrix ι ι ℝ) * diagonal (fun i => a i + lam) * (T : Matrix ι ι ℝ)ᵀ := by
        rw [hA0_eq, hA1_eq]
        have hdiag : diagonal (fun i => a i + lam) = diagonal a + lam • (1 : Matrix ι ι ℝ) := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      rw [hfac, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, ?_⟩
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        simp [transpose_mul, diagonal_transpose, Matrix.mul_assoc]
      · intro v
        rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, star_trivial, hvm, ← mulVec_mulVec]
        simp only [dotProduct, mulVec_diagonal]
        refine Finset.sum_nonneg fun i _ => ?_
        have h1 : 0 ≤ a i + lam := by linarith [ham i]
        have h2 : 0 ≤ ((T : Matrix ι ι ℝ)ᵀ *ᵥ v) i * ((T : Matrix ι ι ℝ)ᵀ *ᵥ v) i := mul_self_nonneg _
        nlinarith
    have hkkt_x : (A₀ + lam • A₁) *ᵥ xstar + (b₀ + lam • b₁) = 0 := by
      have hstep : (A₀ + lam • A₁) *ᵥ xstar + (b₀ + lam • b₁) =
          (T : Matrix ι ι ℝ) *ᵥ (fun i => (a i + lam) * ys i - b i) := by
        have hfac : A₀ + lam • A₁ = (T : Matrix ι ι ℝ) * diagonal (fun i => a i + lam) * (T : Matrix ι ι ℝ)ᵀ := by
          rw [hA0_eq, hA1_eq]
          have hdiag : diagonal (fun i => a i + lam) = diagonal a + lam • (1 : Matrix ι ι ℝ) := by
            ext i j; by_cases hij : i = j <;> simp [hij]
          rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        rw [hfac, ← hTe, ← hTd, ← mulVec_smul, ← mulVec_add, ← mulVec_mulVec, ← mulVec_mulVec,
            ← mulVec_add]
        congr 1
        ext i
        have hys_i : ((T : Matrix ι ι ℝ)ᵀ *ᵥ xstar) i + d i = ys i := congrFun hxstar_y i
        simp only [mulVec_diagonal, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, b]
        rw [← hys_i]; ring
      rw [hstep]
      have hz : (fun i => (a i + lam) * ys i - b i) = 0 := funext fun i => sub_eq_zero.mpr (hkkt_y i)
      rw [hz, mulVec_zero]
    have hopt_x := hL_psd_suff xstar lam hfeas_x hpsd_x hkkt_x
    have hdual_eq : sSup {val : ℝ | ∃ μ : ℝ, (A₀ + μ • A₁).PosSemidef ∧
        ∀ x, val ≤ x ⬝ᵥ (A₀ *ᵥ x) + 2 * (b₀ ⬝ᵥ x) + c₀ +
          μ * (x ⬝ᵥ (A₁ *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁)} =
        xstar ⬝ᵥ (A₀ *ᵥ xstar) + 2 * (b₀ ⬝ᵥ xstar) + c₀ := by
      let D := {val : ℝ | ∃ μ : ℝ, (A₀ + μ • A₁).PosSemidef ∧
        ∀ x, val ≤ x ⬝ᵥ (A₀ *ᵥ x) + 2 * (b₀ ⬝ᵥ x) + c₀ +
          μ * (x ⬝ᵥ (A₁ *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁)}
      let pstar := xstar ⬝ᵥ (A₀ *ᵥ xstar) + 2 * (b₀ ⬝ᵥ xstar) + c₀
      have hmem : pstar ∈ D := by
        refine ⟨lam, hpsd_x, fun x => ?_⟩
        have hMsym : (A₀ + lam • A₁).IsSymm := by
          have h1 : A₁.IsSymm := by
            have := hA₁.isHermitian
            rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
          exact hA₀.add (h1.smul lam)
        have hnn : 0 ≤ (x - xstar) ⬝ᵥ ((A₀ + lam • A₁) *ᵥ (x - xstar)) := by
          simpa using hpsd_x.dotProduct_mulVec_nonneg (x - xstar)
        have hsym_cross : x ⬝ᵥ ((A₀ + lam • A₁) *ᵥ xstar) = xstar ⬝ᵥ ((A₀ + lam • A₁) *ᵥ x) := by
          rw [dotProduct_mulVec, ← transpose_transpose (A₀ + lam • A₁), vecMul_transpose,
              transpose_transpose, hMsym.eq, dotProduct_comm]
        have hgx : (A₀ + lam • A₁) *ᵥ xstar = -(b₀ + lam • b₁) := eq_neg_of_add_eq_zero_left hkkt_x
        have hquad : (x - xstar) ⬝ᵥ ((A₀ + lam • A₁) *ᵥ (x - xstar)) =
            (x ⬝ᵥ (A₀ *ᵥ x) + 2 * (b₀ ⬝ᵥ x) + c₀ + lam * (x ⬝ᵥ (A₁ *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁)) -
            (pstar + lam * (xstar ⬝ᵥ (A₁ *ᵥ xstar) + 2 * (b₁ ⬝ᵥ xstar) + c₁)) := by
          have h1 : (x - xstar) ⬝ᵥ ((A₀ + lam • A₁) *ᵥ (x - xstar)) =
              x ⬝ᵥ ((A₀ + lam • A₁) *ᵥ x) - 2 * (x ⬝ᵥ ((A₀ + lam • A₁) *ᵥ xstar)) +
              xstar ⬝ᵥ ((A₀ + lam • A₁) *ᵥ xstar) := by
            simp only [mulVec_sub, dotProduct_sub, sub_dotProduct, hsym_cross]; ring
          have h2 : x ⬝ᵥ ((A₀ + lam • A₁) *ᵥ xstar) = -((b₀ + lam • b₁) ⬝ᵥ x) := by
            rw [hgx, dotProduct_neg, dotProduct_comm]
          have h3 : xstar ⬝ᵥ ((A₀ + lam • A₁) *ᵥ xstar) = -((b₀ + lam • b₁) ⬝ᵥ xstar) := by
            rw [hgx, dotProduct_neg, dotProduct_comm]
          rw [h1, h2, h3]
          simp only [pstar, add_mulVec, smul_mulVec, dotProduct_add, add_dotProduct,
            dotProduct_smul, smul_dotProduct, smul_eq_mul] at h3 ⊢
          linear_combination h3
        rw [hfeas_x, mul_zero, add_zero] at hquad
        linarith
      have hbdd : ∀ val ∈ D, val ≤ pstar := by
        rintro val ⟨μ, _, hμ⟩
        have := hμ xstar
        rw [hfeas_x, mul_zero, add_zero] at this
        exact this
      exact le_antisymm (csSup_le ⟨pstar, hmem⟩ hbdd) (le_csSup ⟨pstar, hbdd⟩ hmem)
    exact ⟨xstar, hfeas_x, hopt_x, hpsd_x, hkkt_x, hdual_eq⟩
  -- Strict feasibility guarantees c > 0
  have hc_pos : 0 < c := by
    rcases hfeas with ⟨x0, hx0⟩
    have h := (hid x0).1
    have hsq : 0 ≤ ymap x0 ⬝ᵥ ymap x0 := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    linarith
  by_cases heasy : ∃ i : ι, a i = am ∧ b i ≠ 0
  · obtain ⟨lam, ⟨hlam_gt, hflam⟩, _⟩ := secular_solve_easy a b am c hc_pos ham heasy
    let ys : ι → ℝ := fun i => b i / (a i + lam)
    have hpos : ∀ i, 0 < a i + lam := fun i => by linarith [ham i]
    have hys_c : ys ⬝ᵥ ys = c := by
      rw [← hflam]
      simp only [dotProduct, ys]
      refine Finset.sum_congr rfl fun i _ => by rw [← sq, div_pow]
    have hkkt : ∀ i, (a i + lam) * ys i = b i := fun i => mul_div_cancel₀ _ (hpos i).ne'
    obtain ⟨xstar, hx⟩ := hpull ys lam hlam_gt.le hys_c hkkt
    exact ⟨xstar, lam, hx⟩
  · push Not at heasy
    let g : ℝ := ∑ i : ι, (b i) ^ 2 / (a i - am) ^ 2
    by_cases hgt : c < g
    · obtain ⟨lam, hlam_gt, hflam⟩ := secular_solve_hard_gt a b am c hc_pos ham heasy hgt
      let ys : ι → ℝ := fun i => b i / (a i + lam)
      have hpos : ∀ i, 0 < a i + lam := fun i => by linarith [ham i]
      have hys_c : ys ⬝ᵥ ys = c := by
        rw [← hflam]
        simp only [dotProduct, ys]
        refine Finset.sum_congr rfl fun i _ => by rw [← sq, div_pow]
      have hkkt : ∀ i, (a i + lam) * ys i = b i := fun i => mul_div_cancel₀ _ (hpos i).ne'
      obtain ⟨xstar, hx⟩ := hpull ys lam hlam_gt.le hys_c hkkt
      exact ⟨xstar, lam, hx⟩
    · push Not at hgt
      let ys : ι → ℝ := fun i =>
        if a i = am then (if i = i0 then Real.sqrt (c - g) else 0)
        else b i / (a i - am)
      have hys_c : ys ⬝ᵥ ys = c := by
        have hsum_eq : ys ⬝ᵥ ys = (c - g) + g := by
          have h1 : (∑ i : ι, ys i * ys i) =
              (∑ i : ι, if i = i0 then c - g else 0) +
              (∑ i : ι, (b i) ^ 2 / (a i - am) ^ 2) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hai : a i = am
            · have hbi : b i = 0 := heasy i hai
              by_cases hi : i = i0
              · subst hi
                simp only [ys, hai, ↓reduceIte, hbi, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero]
                exact Real.mul_self_sqrt (by linarith)
              · simp [ys, hai, hi, hbi]
            · have hi_ne : i ≠ i0 := fun h => hai (h ▸ hi0_a)
              simp [ys, hai, hi_ne, ← sq, div_pow]
          simpa [dotProduct, g] using h1
        linarith
      have hkkt : ∀ i, (a i + (-am)) * ys i = b i := by
        intro i
        by_cases hai : a i = am
        · simp [hai, heasy i hai]
        · have hne : a i - am ≠ 0 := sub_ne_zero.mpr hai
          simp only [ys, hai, ↓reduceIte]
          rw [← sub_eq_add_neg]
          exact mul_div_cancel₀ _ hne
      obtain ⟨xstar, hx⟩ := hpull ys (-am) le_rfl hys_c hkkt
      exact ⟨xstar, -am, hx⟩

/-! ### Part 4: Full scalar secular theorem -/

private theorem part4_secular :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a b : ι → ℝ) (c am : ℝ),
      0 < c → (∀ i, am ≤ a i) → (∃ i, a i = am) →
      let f : ℝ → ℝ := fun lam => ∑ i : ι, (b i) ^ 2 / (a i + lam) ^ 2
      (b ≠ 0 → StrictAntiOn f (Set.Ioi (-am))) ∧
      Tendsto f atTop (nhds 0) ∧
      ((∃ i, a i = am ∧ b i ≠ 0) →
        (∃! lam : ℝ, -am < lam ∧ f lam = c) ∧
        ∀ lam : ℝ, -am < lam → f lam = c →
          let ystar : ι → ℝ := fun i => b i / (a i + lam)
          ystar ⬝ᵥ ystar = c ∧
          ∀ y : ι → ℝ, y ⬝ᵥ y = c →
            ystar ⬝ᵥ (diagonal a *ᵥ ystar) - 2 * (b ⬝ᵥ ystar) ≤
              y ⬝ᵥ (diagonal a *ᵥ y) - 2 * (b ⬝ᵥ y) ∧
            (y ⬝ᵥ (diagonal a *ᵥ y) - 2 * (b ⬝ᵥ y) =
              ystar ⬝ᵥ (diagonal a *ᵥ ystar) - 2 * (b ⬝ᵥ ystar) → y = ystar)) := by
  intro ι _ _ a b c am hc ham _
  refine ⟨fun hb => secular_strictAnti a b am ham hb, secular_tendsto_zero a b, ?_⟩
  intro heasy
  refine ⟨secular_solve_easy a b am c hc ham heasy, ?_⟩
  intro lam hlam hflam
  dsimp only
  let ys : ι → ℝ := fun i => b i / (a i + lam)
  have hpos : ∀ i, 0 < a i + lam := fun i => by linarith [ham i]
  have hys_c : ys ⬝ᵥ ys = c := by
    rw [← hflam]
    simp only [dotProduct, ys]
    refine Finset.sum_congr rfl fun i _ => by rw [← sq, div_pow]
  have hkkt : ∀ i, (a i + lam) * ys i = b i := fun i => mul_div_cancel₀ _ (hpos i).ne'
  refine ⟨hys_c, fun y hy => ?_⟩
  have hdiff := diag_quad_diff a b y ys c lam hys_c hy hkkt
  have hnn : 0 ≤ ∑ i : ι, (a i + lam) * (y i - ys i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hpos i).le (sq_nonneg _)
  refine ⟨by linarith, fun heq => ?_⟩
  have hsum0 : ∑ i : ι, (a i + lam) * (y i - ys i) ^ 2 = 0 := by linarith
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (hpos i).le (sq_nonneg _))).mp hsum0
  funext i
  have hi0 := hall0 i (Finset.mem_univ i)
  have hsq0 : (y i - ys i) ^ 2 = 0 := (mul_eq_zero.mp hi0).resolve_left (hpos i).ne'
  linarith [eq_zero_of_pow_eq_zero hsq0]

/-! ### Part 5: Explicit Fin 2 hard-case counterexample -/

private theorem part5_hard_ce :
    let a : Fin 2 → ℝ := ![0, 1]
    let b : Fin 2 → ℝ := ![0, 1 / 2]
    let c : ℝ := 2
    let f : ℝ → ℝ := fun lam => ∑ i : Fin 2, (b i) ^ 2 / (a i + lam) ^ 2
    let ystar : Fin 2 → ℝ := ![Real.sqrt 7 / 2, 1 / 2]
    (∀ lam : ℝ, 0 < lam → f lam < c) ∧
    ystar ⬝ᵥ ystar = c ∧
    (∀ i : Fin 2, (a i + 0) * ystar i = b i) ∧
    ystar ⬝ᵥ (diagonal a *ᵥ ystar) - 2 * (b ⬝ᵥ ystar) = -(1 / 4 : ℝ) ∧
    (∀ y : Fin 2 → ℝ, y ⬝ᵥ y = c →
      -(1 / 4 : ℝ) ≤ y ⬝ᵥ (diagonal a *ᵥ y) - 2 * (b ⬝ᵥ y)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro lam hlam
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_add]
    have h1 : (1 : ℝ) < (1 + lam) ^ 2 := by nlinarith
    have h2 : (1 / 2 : ℝ) ^ 2 / (1 + lam) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      have : (1 / 2 : ℝ) ^ 2 / (1 + lam) ^ 2 < (1 / 2 : ℝ) ^ 2 / 1 :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) h1
      linarith
    linarith
  · simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h7 : Real.sqrt 7 * Real.sqrt 7 = 7 := Real.mul_self_sqrt (by norm_num)
    linarith
  · intro i
    fin_cases i <;> simp
  · simp only [dotProduct, mulVec_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  · intro y hy
    simp only [dotProduct, mulVec_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hy ⊢
    nlinarith [sq_nonneg (y 1 - 1 / 2)]

end LP5_2506

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_03692_c2.main :=
  ⟨LP5_2506.part1_recast,
   LP5_2506.part2_sd_full,
   LP5_2506.part3_global_kkt_duality,
   LP5_2506.part4_secular,
   LP5_2506.part5_hard_ce⟩
