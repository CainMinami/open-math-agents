import OMAStatements.S_arxiv_2609_38874_c2

namespace OMA.P_arxiv_2609_38874_c2

open OMA.S_arxiv_2609_38874_c2 Filter Topology

private lemma routh_hurwitz (T D : ℝ) :
    (T < 0 ∧ 0 < D) ↔ (∀ μ : ℂ, μ ^ 2 - (T : ℂ) * μ + (D : ℂ) = 0 → μ.re < 0) := by
  constructor
  · rintro ⟨hT, hD⟩ μ hμ
    have hre : μ.re ^ 2 - μ.im ^ 2 - T * μ.re + D = 0 := by
      have h := congrArg Complex.re hμ
      simp [sq] at h
      linarith
    have him : μ.im * (2 * μ.re - T) = 0 := by
      have h := congrArg Complex.im hμ
      simp [sq] at h
      linarith
    rcases mul_eq_zero.mp him with hb | ha
    · rw [hb] at hre
      by_contra hge
      push Not at hge
      nlinarith
    · linarith
  · intro hall
    by_cases hΔ : 0 ≤ T ^ 2 - 4 * D
    · set s := Real.sqrt (T ^ 2 - 4 * D)
      have hs : s ^ 2 = T ^ 2 - 4 * D := Real.sq_sqrt hΔ
      have hs0 : 0 ≤ s := Real.sqrt_nonneg _
      have hr1 : (((T + s) / 2 : ℝ) : ℂ) ^ 2 - (T : ℂ) * (((T + s) / 2 : ℝ) : ℂ) + (D : ℂ) = 0 := by
        norm_cast; nlinarith
      have hr2 : (((T - s) / 2 : ℝ) : ℂ) ^ 2 - (T : ℂ) * (((T - s) / 2 : ℝ) : ℂ) + (D : ℂ) = 0 := by
        norm_cast; nlinarith
      have h1 : (T + s) / 2 < 0 := by simpa using hall _ hr1
      have h2 : (T - s) / 2 < 0 := by simpa using hall _ hr2
      constructor
      · linarith
      · nlinarith
    · push Not at hΔ
      set s := Real.sqrt (4 * D - T ^ 2)
      have hs : s ^ 2 = 4 * D - T ^ 2 := Real.sq_sqrt (by linarith)
      let μ : ℂ := ⟨T / 2, s / 2⟩
      have hμ : μ ^ 2 - (T : ℂ) * μ + (D : ℂ) = 0 := by
        apply Complex.ext
        · simp [μ, sq]; nlinarith
        · simp [μ, sq]; ring
      have hre : T / 2 < 0 := hall μ hμ
      exact ⟨by linarith, by nlinarith⟩

private lemma pure_imag_roots {D : ℝ} (hD : 0 < D) (μ : ℂ)
    (hμ : μ ^ 2 - (0 : ℂ) * μ + (D : ℂ) = 0) : μ.re = 0 ∧ μ.im ≠ 0 := by
  have hre : μ.re ^ 2 - μ.im ^ 2 + D = 0 := by
    have h := congrArg Complex.re hμ
    simp [sq] at h; linarith
  have him : 2 * μ.re * μ.im = 0 := by
    have h := congrArg Complex.im hμ
    simp [sq] at h; linarith
  have hb_ne : μ.im ≠ 0 := by
    intro hb; rw [hb] at hre; nlinarith
  have ha : μ.re = 0 := by
    have := (mul_eq_zero.mp him).resolve_right hb_ne
    linarith
  exact ⟨ha, hb_ne⟩

private lemma X1_pos {X s : ℝ} (hX : X < 1 / (s + 1)) (hs : 0 < s) : 0 < X1 X s := by
  unfold X1
  have hs1 : 0 < s + 1 := by linarith
  have : (s + 1) * X < 1 := by
    have := (lt_div_iff₀ hs1).mp hX; linarith
  linarith

private lemma X1_lt_one {X s : ℝ} (hX0 : 0 < X) (hs : 0 < s) : X1 X s < 1 := by
  unfold X1; nlinarith

private lemma field_eq_zero_at_one (p q X B s r : ℝ)
    (hX0 : 0 < X) (hX1 : 0 < X1 X s) (hB : 0 ≤ B) :
    field p q X B s r ![1, 1] = 0 := by
  ext i; fin_cases i
  · change r * (1 + B) * X / (1 - (s + 1) * X) * (1 : ℝ) ^ p / (1 + B * (1 : ℝ) ^ q) *
        (1 / X - 1 - s * 1) - r * 1 = 0
    simp only [Real.one_rpow, mul_one]
    have h1B : 1 + B ≠ 0 := by linarith
    have hX1ne : 1 - X - X * s ≠ 0 := by unfold X1 at hX1; linarith
    have hXne : X ≠ 0 := ne_of_gt hX0
    rw [show 1 - (s + 1) * X = 1 - X - X * s by ring]
    field_simp [h1B, hX1ne, hXne]; ring
  · change (1 : ℝ) - 1 = 0; ring

private lemma field_jacobian (p q X B s r : ℝ)
    (hX0 : 0 < X) (hX1 : 0 < X1 X s) (hB : 0 ≤ B) (hs : 0 < s) (hr : 0 < r) :
    ∃ J : Matrix (Fin 2) (Fin 2) ℝ,
      HasFDerivAt (field p q X B s r) (LinearMap.toContinuousLinearMap (Matrix.toLin' J))
        ![1, 1] ∧
      J.trace = Tr1 p q X B s r ∧
      J.det = det1 p q X B s r := by
  have h1B : 0 < 1 + B := by linarith
  have h1Bne : 1 + B ≠ 0 := ne_of_gt h1B
  have hX1ne : X1 X s ≠ 0 := ne_of_gt hX1
  have hX1raw : 1 - (s + 1) * X ≠ 0 := hX1ne
  have hXne : X ≠ 0 := ne_of_gt hX0
  set K := r * (1 + B) * X / X1 X s
  set J00 := r * p - r * B * q / (1 + B) - r * X / X1 X s - r
  set J01 := -r * s * X / X1 X s
  let J : Matrix (Fin 2) (Fin 2) ℝ := ![![J00, J01], ![1, -1]]
  have hproj0 : HasFDerivAt (fun v : Fin 2 → ℝ => v 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) ![1, 1] :=
    hasFDerivAt_apply 0 ![1, 1]
  have hproj1 : HasFDerivAt (fun v : Fin 2 → ℝ => v 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) ![1, 1] :=
    hasFDerivAt_apply 1 ![1, 1]
  have hxp : HasFDerivAt (fun v : Fin 2 → ℝ => v 0 ^ p)
      (p • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) ![1, 1] := by
    have hd : HasDerivAt (fun x : ℝ => x ^ p) p 1 := by
      simpa using Real.hasDerivAt_rpow_const (Or.inl one_ne_zero : (1 : ℝ) ≠ 0 ∨ 1 ≤ p)
    refine (hd.comp_hasFDerivAt ![1, 1] hproj0).congr_fderiv ?_
    ext w; simp [smul_eq_mul, mul_comm]
  have hxq : HasFDerivAt (fun v : Fin 2 → ℝ => v 0 ^ q)
      (q • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) ![1, 1] := by
    have hd : HasDerivAt (fun x : ℝ => x ^ q) q 1 := by
      simpa using Real.hasDerivAt_rpow_const (Or.inl one_ne_zero : (1 : ℝ) ≠ 0 ∨ 1 ≤ q)
    refine (hd.comp_hasFDerivAt ![1, 1] hproj0).congr_fderiv ?_
    ext w; simp [smul_eq_mul, mul_comm]
  have hden : HasFDerivAt (fun v : Fin 2 → ℝ => 1 + B * v 0 ^ q)
      ((B * q) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) ![1, 1] := by
    simpa [smul_smul] using (hxq.const_mul B).const_add 1
  have hnum : HasFDerivAt (fun v : Fin 2 → ℝ => K * v 0 ^ p)
      ((K * p) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) ![1, 1] := by
    simpa [smul_smul] using hxp.const_mul K
  have hfrac : HasFDerivAt (fun v : Fin 2 → ℝ => K * v 0 ^ p / (1 + B * v 0 ^ q))
      (((K * p * (1 + B) - K * (B * q)) / (1 + B) ^ 2) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) ![1, 1] := by
    have hinv : HasFDerivAt (fun v : Fin 2 → ℝ => (1 + B * v 0 ^ q)⁻¹)
        ((-(1 + B) ^ 2)⁻¹ • ((B * q) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0)) ![1, 1] := by
      refine ((hasDerivAt_inv (by simpa using h1Bne : (1 + B * (![1, 1] : Fin 2 → ℝ) 0 ^ q) ≠ 0)).comp_hasFDerivAt
        ![1, 1] hden).congr_fderiv ?_
      ext w; simp [smul_eq_mul]
    have hdiv := hnum.mul hinv
    refine hdiv.congr_fderiv ?_
    ext w
    simp [smul_eq_mul]; field_simp [h1Bne]; ring
  have hfac : HasFDerivAt (fun v : Fin 2 → ℝ => 1 / X - v 0 - s * v 1)
      (-ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 -
        s • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) ![1, 1] := by
    refine (((hasFDerivAt_const (1 / X) ![1, 1]).sub hproj0).sub (hproj1.const_mul s)).congr_fderiv ?_
    ext w; simp
  have hf0 : HasFDerivAt (fun v : Fin 2 → ℝ => field p q X B s r v 0)
      ((J00 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) +
        (J01 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)) ![1, 1] := by
    have hmul := (hfrac.mul hfac).sub (hproj0.const_mul r)
    have hfun : (fun v : Fin 2 → ℝ => field p q X B s r v 0) =
        fun v => (K * v 0 ^ p * (1 + B * v 0 ^ q)⁻¹) * (1 / X - v 0 - s * v 1) - r * v 0 := by
      ext v; simp [field, K, X1, div_eq_mul_inv]
    rw [hfun]
    refine hmul.congr_fderiv ?_
    ext w
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.proj_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Real.one_rpow, mul_one, smul_eq_mul]
    simp only [Real.one_rpow, mul_one, K, J00, J01]
    field_simp [h1Bne, hX1ne, hXne]; unfold X1; ring
  have hf1 : HasFDerivAt (fun v : Fin 2 → ℝ => field p q X B s r v 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) ![1, 1] := by
    have hfun : (fun v : Fin 2 → ℝ => field p q X B s r v 1) = fun v => v 0 - v 1 := by
      ext v; simp [field]
    rw [hfun]; exact hproj0.sub hproj1
  have hpi : HasFDerivAt (field p q X B s r)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) ![1, 1] := by
    let df : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ :=
      ![(J00 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) +
          (J01 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1),
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1]
    have hpi0 : HasFDerivAt (field p q X B s r) (ContinuousLinearMap.pi df) ![1, 1] :=
      hasFDerivAt_pi.mpr fun i => by
        fin_cases i
        · exact hf0
        · exact hf1
    refine hpi0.congr_fderiv ?_
    · ext w i
      change df i w = (J.mulVec w) i
      fin_cases i <;>
        simp [df, J, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
  refine ⟨J, hpi, ?_, ?_⟩
  · rw [show J.trace = J 0 0 + J 1 1 by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]]
    simp only [J, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, J00, Tr1]
    field_simp [h1Bne, hX1ne, ne_of_gt hr]; ring
  · rw [Matrix.det_fin_two]
    simp only [J, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, J00, J01, det1]
    field_simp [h1Bne, hX1ne]; unfold X1; ring

private lemma Tr1_eq_line2 (p q X B s r : ℝ) (hX1 : 0 < X1 X s) (hB : 0 ≤ B) (hr : 0 < r) :
    Tr1 p q X B s r = -(1 / ((1 + B) * X1 X s)) *
      (B * q * r * X1 X s + (1 + B) * r * (pc X s r - p) * X1 X s) := by
  unfold Tr1 pc
  have h1B : 1 + B ≠ 0 := by linarith
  have hX1ne : X1 X s ≠ 0 := ne_of_gt hX1
  have hrne : r ≠ 0 := ne_of_gt hr
  field_simp [h1B, hX1ne, hrne]; ring

private lemma Tr1_eq_line3 (p q X B s r : ℝ) (hX1 : 0 < X1 X s) (hB : 0 ≤ B) (hr : 0 < r)
    (hq : q ≠ qc p X s r) :
    Tr1 p q X B s r = -(r / (1 + B)) * (q - qc p X s r) * (B - BH p q X s r) := by
  rw [Tr1_eq_line2 p q X B s r hX1 hB hr]
  unfold BH qc
  have h1B : 1 + B ≠ 0 := by linarith
  have hX1ne : X1 X s ≠ 0 := ne_of_gt hX1
  have hqq : q - (p - pc X s r) ≠ 0 := sub_ne_zero.mpr hq
  field_simp [h1B, hX1ne, hqq]; ring

private lemma threshold_1 (X s r : ℝ) (hX1 : 0 < X1 X s) (hs : 0 < s) (hr : 0 < r) :
    1 + 1 / r < 1 / X1 X s ↔ 1 / ((s + 1) * (r + 1)) < X := by
  have hsr : 0 < (s + 1) * (r + 1) := by positivity
  have h1r : 1 + 1 / r = (r + 1) / r := by field_simp [ne_of_gt hr]
  rw [h1r, div_lt_div_iff₀ hr hX1, div_lt_iff₀ hsr]
  have heq : (r + 1) * (1 - (s + 1) * X) - r = 1 - X * ((s + 1) * (r + 1)) := by ring
  unfold X1; constructor <;> intro h <;> linarith

private lemma threshold_2 (X s r : ℝ) (hX1 : 0 < X1 X s) (hs : 0 < s) (hr : 0 < r) :
    pc X s r < 1 / X1 X s ↔ 1 / (s + 1 + s * r) < X := by
  have hden : 0 < s + 1 + s * r := by positivity
  unfold pc
  rw [show 1 + 1 / r + X / X1 X s = ((r + 1) * X1 X s + r * X) / (r * X1 X s) by
    field_simp [ne_of_gt hr, ne_of_gt hX1],
    div_lt_div_iff₀ (mul_pos hr hX1) hX1, div_lt_iff₀ hden]
  have hcancel : ((r + 1) * X1 X s + r * X) * X1 X s < 1 * (r * X1 X s) ↔
      (r + 1) * X1 X s + r * X < r := by
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  rw [hcancel]
  unfold X1; constructor <;> intro h <;> linarith

private lemma Tr1_deriv_at_BH (p q X s r : ℝ) (hX1 : 0 < X1 X s) (hs : 0 < s) (hr : 0 < r)
    (hp_gt : pc X s r < p) (hq_gt : qc p X s r < q) :
    0 < BH p q X s r ∧
    Tr1 p q X (BH p q X s r) s r = 0 ∧
    HasDerivAt (fun b => Tr1 p q X b s r)
      (-(r * q / (1 + BH p q X s r) ^ 2)) (BH p q X s r) ∧
    -(r * q / (1 + BH p q X s r) ^ 2) < 0 := by
  have hqc_pos : 0 < qc p X s r := by unfold qc; linarith
  have hqq_pos : 0 < q - qc p X s r := by linarith
  have hq_pos : 0 < q := by linarith
  have hBH_pos : 0 < BH p q X s r := div_pos hqc_pos hqq_pos
  have h1BH_pos : 0 < 1 + BH p q X s r := by linarith
  have h1BH_ne : 1 + BH p q X s r ≠ 0 := ne_of_gt h1BH_pos
  have hTr0 : Tr1 p q X (BH p q X s r) s r = 0 := by
    rw [Tr1_eq_line3 p q X (BH p q X s r) s r hX1 (le_of_lt hBH_pos) hr (ne_of_gt hq_gt)]
    simp
  have hev : (fun b => Tr1 p q X b s r) =ᶠ[𝓝 (BH p q X s r)]
      fun b => -(r * (q - qc p X s r)) * (1 - (1 + BH p q X s r) / (1 + b)) := by
    filter_upwards [Ioi_mem_nhds hBH_pos] with b hb
    have hbpos : 0 < b := Set.mem_Ioi.mp hb
    have hb0 : 0 < 1 + b := by linarith
    rw [Tr1_eq_line2 p q X b s r hX1 (le_of_lt hbpos) hr]
    have hqq_ne : q - (p - pc X s r) ≠ 0 := by unfold qc at hqq_pos; linarith
    unfold BH qc
    field_simp [ne_of_gt hb0, ne_of_gt hX1, hqq_ne, ne_of_gt hr]; ring
  have hd_lin : HasDerivAt (fun b : ℝ => 1 + b) 1 (BH p q X s r) :=
    (hasDerivAt_id _).const_add 1
  have hd_div : HasDerivAt (fun b : ℝ => (1 + BH p q X s r) / (1 + b))
      (-(1 + BH p q X s r) / (1 + BH p q X s r) ^ 2) (BH p q X s r) := by
    have h := (hasDerivAt_const (BH p q X s r) (1 + BH p q X s r)).div hd_lin h1BH_ne
    refine h.congr_deriv ?_
    ring
  have hd_all : HasDerivAt
      (fun b => -(r * (q - qc p X s r)) * (1 - (1 + BH p q X s r) / (1 + b)))
      (-(r * q / (1 + BH p q X s r) ^ 2)) (BH p q X s r) := by
    have h := ((hasDerivAt_const (BH p q X s r) (1 : ℝ)).sub hd_div).const_mul (-(r * (q - qc p X s r)))
    refine h.congr_deriv ?_
    have h1BH_eq : 1 + BH p q X s r = q / (q - qc p X s r) := by
      unfold BH; field_simp [ne_of_gt hqq_pos]; ring
    rw [h1BH_eq]; field_simp [ne_of_gt hqq_pos, ne_of_gt hq_pos]; ring
  exact ⟨hBH_pos, hTr0, hd_all.congr_of_eventuallyEq hev, neg_lt_zero.mpr (by positivity)⟩

private lemma fTrans_eq (X s r u v : ℝ) (hX0 : 0 < X) (hX1 : 0 < X1 X s)
    (hs : 0 < s) (hr : 0 < r) :
    let w := Real.sqrt (r * (1 - pH X s r * X1 X s) / X1 X s)
    fTrans X s r u v =
      (r + (-r * X / X1 X s - 1) * u + w * v) * (1 + u) ^ (pH X s r) - r - r * u - w * v := by
  intro w
  unfold fTrans
  have hXne : X ≠ 0 := ne_of_gt hX0
  have hX1ne : X1 X s ≠ 0 := ne_of_gt hX1
  have hsne : s ≠ 0 := ne_of_gt hs
  have hrne : r ≠ 0 := ne_of_gt hr
  have hlin : (r * X / X1 X s) * (1 / X - (1 + u) -
      s * (1 + X1 X s / (s * r * X) * u + -w * X1 X s / (s * r * X) * v)) =
      r + (-r * X / X1 X s - 1) * u + w * v := by
    have : 1 / X - 1 - s = X1 X s / X := by unfold X1; field_simp [hXne]; ring
    field_simp [hXne, hX1ne, hsne, hrne]; unfold X1; ring
  calc r * X / X1 X s * (1 + u) ^ pH X s r *
          (1 / X - (1 + u) - s * (1 + X1 X s / (s * r * X) * u + -w * X1 X s / (s * r * X) * v)) -
          r * (1 + u) - w * v
      = (r * X / X1 X s * (1 / X - (1 + u) -
          s * (1 + X1 X s / (s * r * X) * u + -w * X1 X s / (s * r * X) * v))) *
          (1 + u) ^ pH X s r - r * (1 + u) - w * v := by ring
    _ = (r + (-r * X / X1 X s - 1) * u + w * v) * (1 + u) ^ pH X s r - r * (1 + u) - w * v := by rw [hlin]
    _ = (r + (-r * X / X1 X s - 1) * u + w * v) * (1 + u) ^ pH X s r - r - r * u - w * v := by ring

private lemma deriv_f_u_all (X s r : ℝ) (hX0 : 0 < X) (hX1 : 0 < X1 X s)
    (hs : 0 < s) (hr : 0 < r) :
    let p := pH X s r
    let c2 := -r * X / X1 X s - 1
    let f := fTrans X s r
    f 0 0 = 0 ∧
    deriv (fun u => f u 0) 0 = 0 ∧
    deriv (deriv (fun u => f u 0)) 0 = 2 * c2 * p + r * p * (p - 1) ∧
    deriv (deriv (deriv (fun u => f u 0))) 0 =
      3 * c2 * p * (p - 1) + r * p * (p - 1) * (p - 2) := by
  intro p c2 f
  have hfeq : ∀ u, f u 0 = (r + c2 * u) * (1 + u) ^ p - r - r * u := fun u => by
    have := fTrans_eq X s r u 0 hX0 hX1 hs hr
    simpa [f, p, c2] using this
  have hpos_nhds : ∀ᶠ u : ℝ in 𝓝 0, 0 < 1 + u :=
    Filter.eventually_of_mem (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
      fun u hu => by linarith [hu.1]
  have hd1_at : ∀ u : ℝ, 0 < 1 + u →
      HasDerivAt (fun t => f t 0)
        (c2 * (1 + u) ^ p + p * (r + c2 * u) * (1 + u) ^ (p - 1) - r) u := fun u hu => by
    have hfun : (fun t => f t 0) = fun t => (r + c2 * t) * (1 + t) ^ p - r - r * t := funext hfeq
    rw [hfun]
    have h1 : HasDerivAt (fun t : ℝ => r + c2 * t) c2 u := by
      simpa using ((hasDerivAt_id u).const_mul c2).const_add r
    have h2 : HasDerivAt (fun t : ℝ => (1 + t) ^ p) (p * (1 + u) ^ (p - 1)) u := by
      exact ((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hu) : 1 + u ≠ 0 ∨ 1 ≤ p)).comp u
        ((hasDerivAt_id u).const_add 1)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun t : ℝ => r * t) r u := by
      simpa using (hasDerivAt_id u).const_mul r
    exact (((h1.mul h2).sub (hasDerivAt_const u r)).sub h3).congr_deriv (by ring)
  have hd2_at : ∀ u : ℝ, 0 < 1 + u →
      HasDerivAt (fun t => c2 * (1 + t) ^ p + p * (r + c2 * t) * (1 + t) ^ (p - 1) - r)
        (2 * c2 * p * (1 + u) ^ (p - 1) + p * (p - 1) * (r + c2 * u) * (1 + u) ^ (p - 2)) u :=
    fun u hu => by
      have hne := ne_of_gt hu
      have h1 : HasDerivAt (fun t : ℝ => c2 * (1 + t) ^ p) (c2 * p * (1 + u) ^ (p - 1)) u := by
        simpa [mul_assoc] using ((Real.hasDerivAt_rpow_const (Or.inl hne)).comp u
          ((hasDerivAt_id u).const_add 1)).const_mul c2
      have h2a : HasDerivAt (fun t : ℝ => p * (r + c2 * t)) (p * c2) u := by
        simpa using (((hasDerivAt_id u).const_mul c2).const_add r).const_mul p
      have h2b : HasDerivAt (fun t : ℝ => (1 + t) ^ (p - 1)) ((p - 1) * (1 + u) ^ (p - 2)) u := by
        refine ((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hne)).comp u
          ((hasDerivAt_id u).const_add 1)).congr_deriv ?_
        rw [show p - 1 - 1 = p - 2 by ring]; ring
      exact (((h1.add (h2a.mul h2b)).sub (hasDerivAt_const u r))).congr_deriv (by ring)
  have hd3_at0 :
      HasDerivAt
        (fun t => 2 * c2 * p * (1 + t) ^ (p - 1) + p * (p - 1) * (r + c2 * t) * (1 + t) ^ (p - 2))
        (3 * c2 * p * (p - 1) + r * p * (p - 1) * (p - 2)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => 2 * c2 * p * (1 + t) ^ (p - 1))
        (2 * c2 * p * (p - 1)) 0 := by
      refine (((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl (by norm_num : (1 + (0 : ℝ)) ≠ 0))).comp 0
        ((hasDerivAt_id (0 : ℝ)).const_add 1)).const_mul (2 * c2 * p)).congr_deriv ?_
      simp [Real.one_rpow]
    have h2a : HasDerivAt (fun t : ℝ => p * (p - 1) * (r + c2 * t)) (p * (p - 1) * c2) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul c2).const_add r).const_mul (p * (p - 1))
    have h2b : HasDerivAt (fun t : ℝ => (1 + t) ^ (p - 2)) (p - 2) 0 := by
      refine ((Real.hasDerivAt_rpow_const (p := p - 2) (Or.inl (by norm_num : (1 + (0 : ℝ)) ≠ 0))).comp 0
        ((hasDerivAt_id (0 : ℝ)).const_add 1)).congr_deriv ?_
      simp [Real.one_rpow]
    exact (h1.add (h2a.mul h2b)).congr_deriv (by simp; ring)
  have heq1 : deriv (fun u => f u 0) =ᶠ[𝓝 0]
      fun u => c2 * (1 + u) ^ p + p * (r + c2 * u) * (1 + u) ^ (p - 1) - r :=
    hpos_nhds.mono fun u hu => (hd1_at u hu).deriv
  have heq2 : deriv (deriv (fun u => f u 0)) =ᶠ[𝓝 0]
      fun u => 2 * c2 * p * (1 + u) ^ (p - 1) + p * (p - 1) * (r + c2 * u) * (1 + u) ^ (p - 2) := by
    filter_upwards [hpos_nhds] with u hu
    have hevu : deriv (fun t => f t 0) =ᶠ[𝓝 u]
        fun t => c2 * (1 + t) ^ p + p * (r + c2 * t) * (1 + t) ^ (p - 1) - r := by
      filter_upwards [Ioi_mem_nhds (by linarith : (-1 : ℝ) < u)] with t ht
      exact (hd1_at t (by linarith [Set.mem_Ioi.mp ht])).deriv
    rw [hevu.deriv_eq, (hd2_at u hu).deriv]
  have hf0 : f 0 0 = 0 := by simp [hfeq]
  have hf1 : deriv (fun u => f u 0) 0 = 0 := by
    rw [(hd1_at 0 (by norm_num)).deriv]
    simp only [add_zero, Real.one_rpow, mul_one, mul_zero]
    simp only [p, c2, pH]
    field_simp [ne_of_gt hr, ne_of_gt hX1]; unfold X1; ring
  have hf2 : deriv (deriv (fun u => f u 0)) 0 = 2 * c2 * p + r * p * (p - 1) := by
    rw [heq1.deriv_eq, (hd2_at 0 (by norm_num)).deriv]; simp; ring
  have hf3 : deriv (deriv (deriv (fun u => f u 0))) 0 =
      3 * c2 * p * (p - 1) + r * p * (p - 1) * (p - 2) := by
    rw [heq2.deriv_eq, hd3_at0.deriv]
  exact ⟨hf0, hf1, hf2, hf3⟩

private lemma deriv_f_v_all (X s r : ℝ) (hX0 : 0 < X) (hX1 : 0 < X1 X s)
    (hs : 0 < s) (hr : 0 < r) :
    let w := Real.sqrt (r * (1 - pH X s r * X1 X s) / X1 X s)
    let p := pH X s r
    let f := fTrans X s r
    deriv (fun v => f 0 v) 0 = 0 ∧
    deriv (fun u => deriv (fun v => f u v) 0) 0 = w * p ∧
    deriv (deriv (fun u => deriv (fun v => f u v) 0)) 0 = w * p * (p - 1) := by
  intro w p f
  have hfv : ∀ u : ℝ, deriv (fun v => f u v) 0 = w * (1 + u) ^ p - w := fun u => by
    have hfun : (fun v => f u v) = fun v =>
        ((r + (-r * X / X1 X s - 1) * u) * (1 + u) ^ p - r - r * u) +
        (w * (1 + u) ^ p - w) * v := by
      ext v; dsimp only [f, p]; rw [fTrans_eq X s r u v hX0 hX1 hs hr]; ring
    rw [hfun]
    have hd : HasDerivAt (fun v : ℝ =>
        ((r + (-r * X / X1 X s - 1) * u) * (1 + u) ^ p - r - r * u) +
        (w * (1 + u) ^ p - w) * v) (w * (1 + u) ^ p - w) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (w * (1 + u) ^ p - w)).const_add
        ((r + (-r * X / X1 X s - 1) * u) * (1 + u) ^ p - r - r * u)
    exact hd.deriv
  have hfun : (fun u => deriv (fun v => f u v) 0) = fun u => w * (1 + u) ^ p - w := funext hfv
  have hd1 : ∀ u : ℝ, 0 < 1 + u →
      HasDerivAt (fun t => w * (1 + t) ^ p - w) (w * p * (1 + u) ^ (p - 1)) u := fun u hu => by
    refine ((((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hu))).comp u
      ((hasDerivAt_id u).const_add 1)).const_mul w).sub (hasDerivAt_const u w)).congr_deriv ?_
    ring
  have hd2_at0 : HasDerivAt (fun t : ℝ => w * p * (1 + t) ^ (p - 1)) (w * p * (p - 1)) 0 := by
    refine (((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl (by norm_num : (1 + (0 : ℝ)) ≠ 0))).comp 0
      ((hasDerivAt_id (0 : ℝ)).const_add 1)).const_mul (w * p)).congr_deriv ?_
    simp [Real.one_rpow]
  have heq : deriv (fun u => deriv (fun v => f u v) 0) =ᶠ[𝓝 0]
      fun u => w * p * (1 + u) ^ (p - 1) := by
    rw [hfun]
    filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with u hu
    exact (hd1 u (by linarith [Set.mem_Ioi.mp hu])).deriv
  refine ⟨by rw [hfv 0]; simp, ?_, ?_⟩
  · rw [hfun, (hd1 0 (by norm_num)).deriv]; simp
  · rw [heq.deriv_eq, hd2_at0.deriv]

private lemma section4_ha16 (X s r : ℝ) (hX0 : 0 < X) (hX1 : 0 < X1 X s)
    (hs : 0 < s) (hr : 0 < r) (hsrX : 1 < (s + 1 + s * r) * X) :
    let y := X1 X s
    let p := pH X s r
    let c2 := -r * X / y - 1
    let f_uu := 2 * c2 * p + r * p * (p - 1)
    let f_uuu := 3 * c2 * p * (p - 1) + r * p * (p - 1) * (p - 2)
    let w2 := ((s + 1 + s * r) * X - 1) / y
    ((f_uuu + p * (p - 1)) - p * f_uu + (p * f_uu + f_uu ^ 2) / w2) / 16 =
      X ^ 2 * v1Formula X s r := by
  intro y p c2 f_uu f_uuu w2
  have hy_ne : y ≠ 0 := ne_of_gt hX1
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hX_ne : X ≠ 0 := ne_of_gt hX0
  have hD_pos : 0 < (s + 1 + s * r) * X - 1 := by linarith
  have hD_ne : (s + 1 + s * r) * X - 1 ≠ 0 := ne_of_gt hD_pos
  have hw2_ne : w2 ≠ 0 := div_ne_zero hD_ne hy_ne
  set u := r * X + y
  have hy_eq : y = 1 - (s + 1) * X := rfl
  have hp_u : p = (r * y + u) / (r * y) := by
    change pH X s r = _; unfold pH
    have : X1 X s = y := rfl
    rw [this]; dsimp only [u]; field_simp [hr_ne, hy_ne]; rw [hy_eq]; ring
  have hp1_u : p - 1 = u / (r * y) := by
    rw [hp_u]; field_simp [hr_ne, hy_ne]; ring
  have hp2_u : p - 2 = (u - r * y) / (r * y) := by
    rw [hp_u]; field_simp [hr_ne, hy_ne]; ring
  have hc2_u : c2 = -u / y := by
    change -r * X / y - 1 = _; dsimp only [u]; field_simp [hy_ne]; ring
  have hfuu_s : f_uu = -u * (r * y + u) / (r * y ^ 2) := by
    have hdef : f_uu = 2 * c2 * p + r * p * (p - 1) := rfl
    rw [hdef, hp1_u, hc2_u, hp_u]; field_simp [hr_ne, hy_ne]; ring
  have hfuuu_s : f_uuu = -u * (r * y + u) * (2 * u + r * y) / (r ^ 2 * y ^ 3) := by
    have hdef : f_uuu = 3 * c2 * p * (p - 1) + r * p * (p - 1) * (p - 2) := rfl
    rw [hdef, hp1_u, hp2_u, hc2_u, hp_u]; field_simp [hr_ne, hy_ne]; ring
  have hA : (f_uuu + p * (p - 1)) - p * f_uu =
      u * (r * y + u) * (y - u) / (r ^ 2 * y ^ 3) := by
    rw [hp1_u, hfuuu_s, hfuu_s, hp_u]; field_simp [hr_ne, hy_ne]; ring
  have hB : p * f_uu + f_uu ^ 2 =
      u * (r * y + u) ^ 2 * (u - y) / (r ^ 2 * y ^ 4) := by
    rw [hfuu_s, hp_u]; field_simp [hr_ne, hy_ne]; ring
  have hLHS : (f_uuu + p * (p - 1)) - p * f_uu + (p * f_uu + f_uu ^ 2) / w2 =
      u * (r * y + u) * (y - u) * ((s + 1 + s * r) * X - 1) /
        (r ^ 2 * y ^ 3 * ((s + 1 + s * r) * X - 1)) +
      u * (r * y + u) ^ 2 * (u - y) /
        (r ^ 2 * y ^ 3 * ((s + 1 + s * r) * X - 1)) := by
    rw [hA, hB]
    change _ + _ / (((s + 1 + s * r) * X - 1) / y) = _
    have hD_ne' : (s + 1 + r * s) * X - 1 ≠ 0 := by linarith
    field_simp [hr_ne, hy_ne, hD_ne, hD_ne']
  rw [hLHS]
  unfold v1Formula
  rw [show X1 X s = y from rfl]
  field_simp [hr_ne, hX_ne, hy_ne, hD_ne]
  dsimp only [u]
  rw [hy_eq]
  ring

private lemma section4_v1_signs (X s r : ℝ) (hX0 : 0 < X) (hX : X < 1 / (s + 1))
    (hs : 0 < s) (hr : 0 < r) (hsrX : 1 < (s + 1 + s * r) * X) :
    (s ≤ 1 → 0 < v1Formula X s r) ∧
    (1 < s →
      let Xstar := (r + 2) / (2 * (s + 1 + s * r))
      1 / (s + 1 + s * r) < Xstar ∧ Xstar < 1 / (s + 1) ∧
      (X < Xstar → 0 < v1Formula X s r) ∧
      (X = Xstar → v1Formula X s r = 0) ∧
      (Xstar < X → v1Formula X s r < 0)) := by
  have hX1 : 0 < X1 X s := X1_pos hX hs
  have hD_den : 0 < s + 1 + s * r := by positivity
  have hv1_den_pos : 0 < 16 * r * X * X1 X s ^ 3 * ((s + 1 + s * r) * X - 1) := by
    have : 0 < (s + 1 + s * r) * X - 1 := by linarith
    positivity
  have hv1_f1 : 0 < r * X + X1 X s := by positivity
  have hv1_f2 : 0 < 1 + r - (s + 1 + s * r) * X := by
    have hs1 : 0 < s + 1 := by linarith
    have h1 : (s + 1) * X < 1 := by have := (lt_div_iff₀ hs1).mp hX; linarith
    have h2 : s * r * X < r := by
      have hXlt : X < 1 / s := lt_trans hX (one_div_lt_one_div_of_lt hs (by linarith))
      have : s * X < 1 := by have := (lt_div_iff₀ hs).mp hXlt; linarith
      nlinarith
    linarith
  have hPpos : 0 < (r * X + X1 X s) * (1 + r - (s + 1 + s * r) * X) := mul_pos hv1_f1 hv1_f2
  have hv1_pos_iff : 0 < v1Formula X s r ↔ 2 * (s + 1 + s * r) * X - r - 2 < 0 := by
    unfold v1Formula; rw [div_pos_iff_of_pos_right hv1_den_pos, neg_pos]
    exact ⟨fun h => (mul_neg_iff.mp h).elim And.right (fun ⟨hn, _⟩ => absurd hn (not_lt_of_gt hPpos)),
           fun h => mul_neg_of_pos_of_neg hPpos h⟩
  have hv1_zero_iff : v1Formula X s r = 0 ↔ 2 * (s + 1 + s * r) * X - r - 2 = 0 := by
    unfold v1Formula; rw [div_eq_zero_iff]
    simp only [ne_of_gt hv1_den_pos, or_false, neg_eq_zero, mul_eq_zero,
      ne_of_gt hv1_f1, ne_of_gt hv1_f2, false_or]
  have hv1_neg_iff : v1Formula X s r < 0 ↔ 0 < 2 * (s + 1 + s * r) * X - r - 2 := by
    unfold v1Formula; rw [div_neg_iff]
    constructor
    · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · linarith
      · have hmul : 0 < (r * X + X1 X s) * (1 + r - (s + 1 + s * r) * X) *
            (2 * (s + 1 + s * r) * X - r - 2) := by linarith
        exact (mul_pos_iff.mp hmul).elim And.right (fun ⟨hn, _⟩ => absurd hn (not_lt_of_gt hPpos))
    · intro h
      exact Or.inr ⟨by linarith [mul_pos hPpos h], hv1_den_pos⟩
  constructor
  · intro hs1
    rw [hv1_pos_iff]
    have hs1p : 0 < s + 1 := by linarith
    have hXub : (s + 1) * X < 1 := by have := (lt_div_iff₀ hs1p).mp hX; linarith
    have hlt1 : 2 * (s + 1 + s * r) * X - r - 2 < r * (s - 1) / (s + 1) := by
      rw [lt_div_iff₀ hs1p]; nlinarith
    have hle0 : r * (s - 1) / (s + 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith)
    linarith
  · intro hs1
    intro Xstar
    have h2D : 0 < 2 * (s + 1 + s * r) := by positivity
    have hlo : 1 / (s + 1 + s * r) < Xstar := by
      dsimp only [Xstar]; rw [div_lt_div_iff₀ hD_den h2D]; nlinarith
    have hhi : Xstar < 1 / (s + 1) := by
      dsimp only [Xstar]; rw [div_lt_div_iff₀ h2D (by linarith)]; nlinarith
    have hlin : 2 * (s + 1 + s * r) * X - r - 2 = 2 * (s + 1 + s * r) * (X - Xstar) := by
      dsimp only [Xstar]; field_simp [ne_of_gt h2D]; ring
    refine ⟨hlo, hhi, ?_, ?_, ?_⟩
    · intro hlt; rw [hv1_pos_iff, hlin]; nlinarith
    · intro heq; rw [hv1_zero_iff, hlin, heq]; ring
    · intro hgt; rw [hv1_neg_iff, hlin]; nlinarith

private lemma section4_all (X B s r : ℝ) (hX0 : 0 < X) (hX : X < 1 / (s + 1))
    (hB : 0 ≤ B) (hs : 0 < s) (hsr : s < r) (hrs : r < s + 1) :
    0 < pH X s r ∧
    (pH X s r < 1 / X1 X s ↔ 1 / (s + 1 + s * r) < X) ∧
    (1 / (s + 1 + s * r) < X →
      1 < pH X s r ∧
      Tr1 (pH X s r) 0 X B s r = 0 ∧
      0 < det1 (pH X s r) 0 X B s r ∧
      HasDerivAt (fun p' => Tr1 p' 0 X B s r / 2) (r / 2) (pH X s r) ∧
      0 < r / 2 ∧
      let w := Real.sqrt (det1 (pH X s r) 0 X B s r)
      let f := fTrans X s r
      let g := gTrans X s r
      let f_uu := deriv (deriv (fun u => f u 0)) 0
      let f_uv := deriv (fun u => deriv (fun v => f u v) 0) 0
      let f_uuu := deriv (deriv (deriv (fun u => f u 0))) 0
      let g_uu := deriv (deriv (fun u => g u 0)) 0
      let g_uv := deriv (fun u => deriv (fun v => g u v) 0) 0
      let g_uuv := deriv (deriv (fun u => deriv (fun v => g u v) 0)) 0
      f 0 0 = 0 ∧ g 0 0 = 0 ∧
      deriv (fun u => f u 0) 0 = 0 ∧ deriv (fun v => f 0 v) 0 = 0 ∧
      deriv (fun u => g u 0) 0 = 0 ∧ deriv (fun v => g 0 v) 0 = 0 ∧
      ((f_uuu + g_uuv) - (1 / w) * (f_uv * f_uu - g_uv * g_uu - f_uu * g_uu)) / 16 =
        X ^ 2 * v1Formula X s r ∧
      (s ≤ 1 → 0 < v1Formula X s r) ∧
      (1 < s →
        let Xstar := (r + 2) / (2 * (s + 1 + s * r))
        1 / (s + 1 + s * r) < Xstar ∧ Xstar < 1 / (s + 1) ∧
        (X < Xstar → 0 < v1Formula X s r) ∧
        (X = Xstar → v1Formula X s r = 0) ∧
        (Xstar < X → v1Formula X s r < 0))) := by
  have hr : 0 < r := by linarith
  have hX1 : 0 < X1 X s := X1_pos hX hs
  have hX1ne : X1 X s ≠ 0 := ne_of_gt hX1
  have hrne : r ≠ 0 := ne_of_gt hr
  have hXne : X ≠ 0 := ne_of_gt hX0
  have h1B : 0 < 1 + B := by linarith
  have h1Bne : 1 + B ≠ 0 := ne_of_gt h1B
  have hpH_eq_pc : pH X s r = pc X s r := by
    unfold pH pc; field_simp [hrne, hX1ne]; unfold X1; ring
  have hpH_gt1 : 1 < pH X s r := by
    rw [hpH_eq_pc]; unfold pc; have : 0 < 1 / r := by positivity
    have : 0 < X / X1 X s := by positivity
    linarith
  refine ⟨by linarith, ?_, ?_⟩
  · rw [hpH_eq_pc]; exact threshold_2 X s r hX1 hs hr
  · intro hXlo
    have hD_den : 0 < s + 1 + s * r := by positivity
    have hsrX : 1 < (s + 1 + s * r) * X := by
      have := (div_lt_iff₀ hD_den).mp hXlo; linarith
    have hpH_lt : pH X s r < 1 / X1 X s := (hpH_eq_pc ▸ threshold_2 X s r hX1 hs hr).mpr hXlo
    have h1pX1 : 0 < 1 - pH X s r * X1 X s := by
      have := (lt_div_iff₀ hX1).mp hpH_lt; linarith
    have hTr0 : Tr1 (pH X s r) 0 X B s r = 0 := by
      rw [Tr1_eq_line2 (pH X s r) 0 X B s r hX1 hB hr, hpH_eq_pc]; simp
    have hdet_eq : det1 (pH X s r) 0 X B s r = r * (1 - pH X s r * X1 X s) / X1 X s := by
      unfold det1; field_simp [h1Bne, hX1ne]; ring
    have hdet_pos : 0 < det1 (pH X s r) 0 X B s r := by rw [hdet_eq]; positivity
    have hTr_lin : (fun p' => Tr1 p' 0 X B s r / 2) = fun p' => (r / 2) * (p' - pH X s r) := by
      ext p'
      rw [Tr1_eq_line2 p' 0 X B s r hX1 hB hr, ← hpH_eq_pc]
      field_simp [h1Bne, hX1ne]; ring
    have hd_Tr : HasDerivAt (fun p' => Tr1 p' 0 X B s r / 2) (r / 2) (pH X s r) := by
      rw [hTr_lin]
      simpa using ((hasDerivAt_id (pH X s r)).sub (hasDerivAt_const _ (pH X s r))).const_mul (r / 2)
    refine ⟨hpH_gt1, hTr0, hdet_pos, hd_Tr, by linarith, ?_⟩
    set w := Real.sqrt (det1 (pH X s r) 0 X B s r)
    set f := fTrans X s r
    set g := gTrans X s r
    set f_uu := deriv (deriv (fun u => f u 0)) 0
    set f_uv := deriv (fun u => deriv (fun v => f u v) 0) 0
    set f_uuu := deriv (deriv (deriv (fun u => f u 0))) 0
    set g_uu := deriv (deriv (fun u => g u 0)) 0
    set g_uv := deriv (fun u => deriv (fun v => g u v) 0) 0
    set g_uuv := deriv (deriv (fun u => deriv (fun v => g u v) 0)) 0
    have hw_eq : w = Real.sqrt (r * (1 - pH X s r * X1 X s) / X1 X s) := by
      dsimp only [w]; rw [hdet_eq]
    have hw_pos : 0 < w := Real.sqrt_pos.mpr hdet_pos
    have hw_ne : w ≠ 0 := ne_of_gt hw_pos
    have hw_sq : w ^ 2 = ((s + 1 + s * r) * X - 1) / X1 X s := by
      have hsq : w ^ 2 = det1 (pH X s r) 0 X B s r := Real.sq_sqrt (le_of_lt hdet_pos)
      rw [hsq, hdet_eq]
      have hX1raw : 1 - (s + 1) * X ≠ 0 := hX1ne
      unfold pH X1; field_simp [hrne, hX1raw]; ring
    obtain ⟨hf0, hfu, hfuu, hfuuu⟩ := deriv_f_u_all X s r hX0 hX1 hs hr
    obtain ⟨hfv, hfuv, hguuv_f⟩ := deriv_f_v_all X s r hX0 hX1 hs hr
    have hg_eq : ∀ u v, g u v = (1 / w) * f u v := fun u v => by
      dsimp only [g, f, gTrans]; rw [← hw_eq]
    have hg0 : g 0 0 = 0 := by rw [hg_eq]; dsimp only [f]; rw [hf0, mul_zero]
    have hgu : deriv (fun u => g u 0) 0 = 0 := by
      have : (fun u => g u 0) = fun u => (1 / w) * f u 0 := funext fun u => hg_eq u 0
      rw [this, deriv_const_mul_field, hfu, mul_zero]
    have hgv : deriv (fun v => g 0 v) 0 = 0 := by
      have : (fun v => g 0 v) = fun v => (1 / w) * f 0 v := funext fun v => hg_eq 0 v
      rw [this, deriv_const_mul_field, hfv, mul_zero]
    have hguu : g_uu = (1 / w) * f_uu := by
      dsimp only [g_uu, f_uu]
      have h1 : deriv (fun u => g u 0) = fun u => (1 / w) * deriv (fun u => f u 0) u := by
        ext u
        have : (fun t => g t 0) = fun t => (1 / w) * f t 0 := funext fun t => hg_eq t 0
        rw [this, deriv_const_mul_field]
      rw [h1, deriv_const_mul_field]
    have hguv_fn : (fun u => deriv (fun v => g u v) 0) =
        fun u => (1 / w) * deriv (fun v => f u v) 0 := by
      ext u
      have : (fun v => g u v) = fun v => (1 / w) * f u v := funext fun v => hg_eq u v
      rw [this, deriv_const_mul_field]
    have hguv : g_uv = (1 / w) * f_uv := by
      dsimp only [g_uv, f_uv]; rw [hguv_fn, deriv_const_mul_field]
    have hguuv : g_uuv = pH X s r * (pH X s r - 1) := by
      dsimp only [g_uuv]
      have h1 : deriv (fun u => deriv (fun v => g u v) 0) =
          fun u => (1 / w) * deriv (fun u => deriv (fun v => f u v) 0) u := by
        ext u; rw [hguv_fn, deriv_const_mul_field]
      rw [h1, deriv_const_mul_field, hguuv_f, ← hw_eq]
      field_simp [hw_ne]
    have hfuv' : f_uv = w * pH X s r := by dsimp only [f_uv]; rw [hfuv, ← hw_eq]
    have ha16 : ((f_uuu + g_uuv) - (1 / w) * (f_uv * f_uu - g_uv * g_uu - f_uu * g_uu)) / 16 =
        X ^ 2 * v1Formula X s r := by
      have hlhs : ((f_uuu + g_uuv) - (1 / w) * (f_uv * f_uu - g_uv * g_uu - f_uu * g_uu)) =
          (f_uuu + pH X s r * (pH X s r - 1)) - pH X s r * f_uu +
          (pH X s r * f_uu + f_uu ^ 2) / w ^ 2 := by
        rw [hguu, hguv, hguuv, hfuv']
        field_simp [hw_ne]; ring
      rw [hlhs, hw_sq]
      dsimp only [f_uuu, f_uu]
      rw [hfuuu, hfuu]
      exact section4_ha16 X s r hX0 hX1 hs hr hsrX
    obtain ⟨h_le1, h_gt1⟩ := section4_v1_signs X s r hX0 hX hs hr hsrX
    exact ⟨hf0, hg0, hfu, hfv, hgu, hgv, ha16, h_le1, h_gt1⟩

end OMA.P_arxiv_2609_38874_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_38874_c2.main := by
  refine ⟨OMA.P_arxiv_2609_38874_c2.routh_hurwitz, ?_, ?_⟩
  · intro p q X B s r hp hq hX0 hX hB hs hsr hrs
    have hr : 0 < r := by linarith
    have hX1 : 0 < OMA.S_arxiv_2609_38874_c2.X1 X s :=
      OMA.P_arxiv_2609_38874_c2.X1_pos hX hs
    have hX1lt : OMA.S_arxiv_2609_38874_c2.X1 X s < 1 :=
      OMA.P_arxiv_2609_38874_c2.X1_lt_one hX0 hs
    have h1B : 0 < 1 + B := by linarith
    have hTr2 := OMA.P_arxiv_2609_38874_c2.Tr1_eq_line2 p q X B s r hX1 hB hr
    have hTr3 : q ≠ OMA.S_arxiv_2609_38874_c2.qc p X s r →
        OMA.S_arxiv_2609_38874_c2.Tr1 p q X B s r =
          -(r / (1 + B)) * (q - OMA.S_arxiv_2609_38874_c2.qc p X s r) *
            (B - OMA.S_arxiv_2609_38874_c2.BH p q X s r) :=
      OMA.P_arxiv_2609_38874_c2.Tr1_eq_line3 p q X B s r hX1 hB hr
    have hth1 := OMA.P_arxiv_2609_38874_c2.threshold_1 X s r hX1 hs hr
    have hth2 := OMA.P_arxiv_2609_38874_c2.threshold_2 X s r hX1 hs hr
    have hdet_pos_of_le : p ≤ 1 / OMA.S_arxiv_2609_38874_c2.X1 X s →
        (p < 1 / OMA.S_arxiv_2609_38874_c2.X1 X s ∨ 0 < B * q) →
        0 < OMA.S_arxiv_2609_38874_c2.det1 p q X B s r := fun hle hor => by
      unfold OMA.S_arxiv_2609_38874_c2.det1
      refine mul_pos (by positivity) ?_
      rcases hor with hlt | hbq
      · have h1p : 0 < 1 - p * OMA.S_arxiv_2609_38874_c2.X1 X s := by
          have := (lt_div_iff₀ hX1).mp hlt; linarith
        nlinarith [mul_nonneg hB hq]
      · have h1p : 0 ≤ 1 - p * OMA.S_arxiv_2609_38874_c2.X1 X s := by
          have := (le_div_iff₀ hX1).mp hle; linarith
        nlinarith
    have hdet_pos_of_q1 : 0 < B → OMA.S_arxiv_2609_38874_c2.q1 p X B s < q →
        0 < OMA.S_arxiv_2609_38874_c2.det1 p q X B s r := fun hBpos hq1 => by
      unfold OMA.S_arxiv_2609_38874_c2.det1
      unfold OMA.S_arxiv_2609_38874_c2.q1 at hq1
      have := (div_lt_iff₀ (mul_pos hBpos hX1)).mp hq1
      refine mul_pos (by positivity) (by linarith)
    have hTr_neg_of_pc : p ≤ OMA.S_arxiv_2609_38874_c2.pc X s r →
        (p < OMA.S_arxiv_2609_38874_c2.pc X s r ∨ 0 < B * q) →
        OMA.S_arxiv_2609_38874_c2.Tr1 p q X B s r < 0 := fun hle hor => by
      rw [hTr2]
      have hfac : -(1 / ((1 + B) * OMA.S_arxiv_2609_38874_c2.X1 X s)) < 0 :=
        neg_lt_zero.mpr (by positivity)
      refine mul_neg_of_neg_of_pos hfac ?_
      rcases hor with hlt | hbq
      · have ht1 : 0 < (1 + B) * r * (OMA.S_arxiv_2609_38874_c2.pc X s r - p) * OMA.S_arxiv_2609_38874_c2.X1 X s := by
          have := sub_pos.mpr hlt; positivity
        have ht2 : 0 ≤ B * q * r * OMA.S_arxiv_2609_38874_c2.X1 X s := by positivity
        linarith
      · have ht1 : 0 ≤ (1 + B) * r * (OMA.S_arxiv_2609_38874_c2.pc X s r - p) * OMA.S_arxiv_2609_38874_c2.X1 X s := by
          have := sub_nonneg.mpr hle; positivity
        have ht2 : 0 < B * q * r * OMA.S_arxiv_2609_38874_c2.X1 X s := by
          have : B * q * r * OMA.S_arxiv_2609_38874_c2.X1 X s = (B * q) * (r * OMA.S_arxiv_2609_38874_c2.X1 X s) := by ring
          rw [this]; exact mul_pos hbq (mul_pos hr hX1)
        linarith
    have hcase1 : p ≤ 1 →
        OMA.S_arxiv_2609_38874_c2.Tr1 p q X B s r < 0 ∧
        0 < OMA.S_arxiv_2609_38874_c2.det1 p q X B s r := fun hp1 => by
      have hp_lt_inv : p < 1 / OMA.S_arxiv_2609_38874_c2.X1 X s := by
        rw [lt_div_iff₀ hX1]; nlinarith
      have hp_lt_pc : p < OMA.S_arxiv_2609_38874_c2.pc X s r := by
        unfold OMA.S_arxiv_2609_38874_c2.pc
        have : 0 < 1 / r := by positivity
        have : 0 < X / OMA.S_arxiv_2609_38874_c2.X1 X s := by positivity
        linarith
      exact ⟨hTr_neg_of_pc (le_of_lt hp_lt_pc) (Or.inl hp_lt_pc),
        hdet_pos_of_le (le_of_lt hp_lt_inv) (Or.inl hp_lt_inv)⟩
    obtain ⟨J, hJd, hJtr, hJdet⟩ :=
      OMA.P_arxiv_2609_38874_c2.field_jacobian p q X B s r hX0 hX1 hB hs hr
    refine ⟨OMA.P_arxiv_2609_38874_c2.field_eq_zero_at_one p q X B s r hX0 hX1 hB,
      ⟨J, hJd, hJtr, hJdet, fun hp1 => ?_⟩, hTr2, hTr3, hth1, hth2, ?_, ?_⟩
    · obtain ⟨hT, hD⟩ := hcase1 hp1
      rw [hJtr, hJdet]
      exact ⟨hT, hD, (OMA.P_arxiv_2609_38874_c2.routh_hurwitz _ _).mp ⟨hT, hD⟩⟩
    · refine ⟨hcase1, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _ hlt
        have hp_pc : p < OMA.S_arxiv_2609_38874_c2.pc X s r := lt_of_lt_of_le hlt (min_le_left _ _)
        have hp_inv : p < 1 / OMA.S_arxiv_2609_38874_c2.X1 X s := lt_of_lt_of_le hlt (min_le_right _ _)
        exact ⟨hTr_neg_of_pc (le_of_lt hp_pc) (Or.inl hp_pc),
          hdet_pos_of_le (le_of_lt hp_inv) (Or.inl hp_inv)⟩
      · intro hgt hle hq1 _ hBpos
        have hpc_gt : 1 + 1 / r < OMA.S_arxiv_2609_38874_c2.pc X s r := by
          unfold OMA.S_arxiv_2609_38874_c2.pc
          have : 0 < X / OMA.S_arxiv_2609_38874_c2.X1 X s := by positivity
          linarith
        exact ⟨hTr_neg_of_pc (by linarith) (Or.inl (by linarith)), hdet_pos_of_q1 hBpos hq1⟩
      · intro _ hlt _ _
        have hp_pc : p < OMA.S_arxiv_2609_38874_c2.pc X s r := lt_of_lt_of_le hlt (min_le_left _ _)
        have hp_inv : p < 1 / OMA.S_arxiv_2609_38874_c2.X1 X s := lt_of_lt_of_le hlt (min_le_right _ _)
        exact ⟨hTr_neg_of_pc (le_of_lt hp_pc) (Or.inl hp_pc),
          hdet_pos_of_le (le_of_lt hp_inv) (Or.inl hp_inv)⟩
      · intro hpc_lt hp_le hq_gt _ hB_gt
        have hqc_pos : 0 < OMA.S_arxiv_2609_38874_c2.qc p X s r := by
          unfold OMA.S_arxiv_2609_38874_c2.qc; linarith
        have hBH_pos : 0 < OMA.S_arxiv_2609_38874_c2.BH p q X s r :=
          div_pos hqc_pos (by linarith)
        have hq_pos : 0 < q := by linarith
        have hT : OMA.S_arxiv_2609_38874_c2.Tr1 p q X B s r < 0 := by
          rw [hTr3 (ne_of_gt hq_gt)]
          have : 0 < (r / (1 + B)) * (q - OMA.S_arxiv_2609_38874_c2.qc p X s r) *
              (B - OMA.S_arxiv_2609_38874_c2.BH p q X s r) :=
            mul_pos (mul_pos (by positivity) (by linarith)) (by linarith)
          linarith
        exact ⟨hT, hdet_pos_of_le hp_le (Or.inr (mul_pos (by linarith) hq_pos))⟩
      · intro hmax hp_le hq1 _ hBpos
        have hp_inv : 1 / OMA.S_arxiv_2609_38874_c2.X1 X s < p := lt_of_le_of_lt (le_max_left _ _) hmax
        have hq1_pos : 0 < OMA.S_arxiv_2609_38874_c2.q1 p X B s := by
          unfold OMA.S_arxiv_2609_38874_c2.q1
          have : 1 < p * OMA.S_arxiv_2609_38874_c2.X1 X s := by
            have := (div_lt_iff₀ hX1).mp hp_inv; linarith
          exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos hBpos hX1)
        exact ⟨hTr_neg_of_pc hp_le (Or.inr (mul_pos hBpos (by linarith))),
          hdet_pos_of_q1 hBpos hq1⟩
      · intro hmax hqmax hB_gt
        have hpc_lt : OMA.S_arxiv_2609_38874_c2.pc X s r < p := lt_of_le_of_lt (le_max_left _ _) hmax
        have hq_gt : OMA.S_arxiv_2609_38874_c2.qc p X s r < q := lt_of_le_of_lt (le_max_left _ _) hqmax
        have hq1_lt : OMA.S_arxiv_2609_38874_c2.q1 p X B s < q := lt_of_le_of_lt (le_max_right _ _) hqmax
        have hqc_pos : 0 < OMA.S_arxiv_2609_38874_c2.qc p X s r := by
          unfold OMA.S_arxiv_2609_38874_c2.qc; linarith
        have hBH_pos : 0 < OMA.S_arxiv_2609_38874_c2.BH p q X s r :=
          div_pos hqc_pos (by linarith)
        have hT : OMA.S_arxiv_2609_38874_c2.Tr1 p q X B s r < 0 := by
          rw [hTr3 (ne_of_gt hq_gt)]
          have : 0 < (r / (1 + B)) * (q - OMA.S_arxiv_2609_38874_c2.qc p X s r) *
              (B - OMA.S_arxiv_2609_38874_c2.BH p q X s r) :=
            mul_pos (mul_pos (by positivity) (by linarith)) (by linarith)
          linarith
        exact ⟨hT, hdet_pos_of_q1 (by linarith) hq1_lt⟩
    · constructor
      · intro hpc_lt hp_le hq_gt _
        obtain ⟨hBH_pos, hTr0, hd, hneg⟩ :=
          OMA.P_arxiv_2609_38874_c2.Tr1_deriv_at_BH p q X s r hX1 hs hr hpc_lt hq_gt
        have hq_pos : 0 < q := by unfold OMA.S_arxiv_2609_38874_c2.qc at hq_gt; linarith
        have hD_pos : 0 < OMA.S_arxiv_2609_38874_c2.det1 p q X (OMA.S_arxiv_2609_38874_c2.BH p q X s r) s r := by
          unfold OMA.S_arxiv_2609_38874_c2.det1
          have h1p : 0 ≤ 1 - p * OMA.S_arxiv_2609_38874_c2.X1 X s := by
            have := (le_div_iff₀ hX1).mp hp_le; linarith
          have : 0 < OMA.S_arxiv_2609_38874_c2.BH p q X s r * q * OMA.S_arxiv_2609_38874_c2.X1 X s +
              (OMA.S_arxiv_2609_38874_c2.BH p q X s r + 1) * (1 - p * OMA.S_arxiv_2609_38874_c2.X1 X s) := by
            nlinarith [mul_pos (mul_pos hBH_pos hq_pos) hX1]
          exact mul_pos (by positivity) this
        exact ⟨hBH_pos, hTr0, hD_pos, fun μ hμ => by
          rw [hTr0, Complex.ofReal_zero] at hμ
          exact OMA.P_arxiv_2609_38874_c2.pure_imag_roots hD_pos μ hμ, hd, hneg⟩
      · intro hmax hq_gt hq1_lt
        have hpc_lt : OMA.S_arxiv_2609_38874_c2.pc X s r < p := lt_of_le_of_lt (le_max_left _ _) hmax
        obtain ⟨hBH_pos, hTr0, hd, hneg⟩ :=
          OMA.P_arxiv_2609_38874_c2.Tr1_deriv_at_BH p q X s r hX1 hs hr hpc_lt hq_gt
        have hD_pos : 0 < OMA.S_arxiv_2609_38874_c2.det1 p q X (OMA.S_arxiv_2609_38874_c2.BH p q X s r) s r := by
          unfold OMA.S_arxiv_2609_38874_c2.det1
          unfold OMA.S_arxiv_2609_38874_c2.q1 at hq1_lt
          have := (div_lt_iff₀ (mul_pos hBH_pos hX1)).mp hq1_lt
          exact mul_pos (by positivity) (by linarith)
        exact ⟨hBH_pos, hTr0, hD_pos, fun μ hμ => by
          rw [hTr0, Complex.ofReal_zero] at hμ
          exact OMA.P_arxiv_2609_38874_c2.pure_imag_roots hD_pos μ hμ, hd, hneg⟩
  · intro X B s r hX0 hX hB hs hsr hrs
    exact OMA.P_arxiv_2609_38874_c2.section4_all X B s r hX0 hX hB hs hsr hrs
