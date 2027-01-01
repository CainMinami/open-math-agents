import OMAStatements.S_arxiv_2109_14504_c2
import Mathlib

namespace RandSec
open MeasureTheory ProbabilityTheory Filter Topology OMA.S_arxiv_2109_14504_c2
open scoped ENNReal

/-! ### linear algebra -/

lemma solve_bound {n : ℕ} {T : Fin n → Fin n → ℝ} {K : ℝ} (hK : 0 < K)
    (hT : ∀ a b, |T a b - (if a = b then K else 0)| ≤ K / (2 * n)) {u v : Fin n → ℝ} {R : ℝ}
    (hv : ∀ a, |v a| ≤ R) (huv : ∀ a, ∑ b, T a b * u b = v a) (b : Fin n) : |u b| ≤ 2 * R / K := by
  have hn : (0:ℝ) < n := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) b.2)
  obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ (fun b => |u b|) ⟨b, Finset.mem_univ b⟩
  have h1 : v c = K * u c + ∑ b, (T c b - if c = b then K else 0) * u b := by
    rw [← huv c]; simp [sub_mul, Finset.sum_sub_distrib]
  have h2 : |∑ b, (T c b - if c = b then K else 0) * u b| ≤ K / 2 * |u c| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ b ∈ Finset.univ, |(T c b - if c = b then K else 0) * u b| ≤ K / (2 * n) * |u c| := by
      intro b _
      rw [abs_mul]
      exact mul_le_mul (hT c b) (hc b (Finset.mem_univ b)) (abs_nonneg _) (by positivity)
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply le_of_eq; field_simp
  have h3 : K * |u c| ≤ R + K / 2 * |u c| := by
    have e : K * u c = v c - ∑ b, (T c b - if c = b then K else 0) * u b := by rw [h1]; ring
    calc K * |u c| = |K * u c| := by rw [abs_mul, abs_of_pos hK]
      _ ≤ |v c| + |∑ b, (T c b - if c = b then K else 0) * u b| := by rw [e]; exact abs_sub _ _
      _ ≤ _ := add_le_add (hv c) h2
  refine (hc b (Finset.mem_univ b)).trans ?_
  rw [le_div_iff₀ hK]; linarith

lemma solve {n : ℕ} {T : Fin n → Fin n → ℝ} {K : ℝ} (hK : 0 < K)
    (hT : ∀ a b, |T a b - (if a = b then K else 0)| ≤ K / (2 * n)) (v : Fin n → ℝ) {R : ℝ}
    (hv : ∀ a, |v a| ≤ R) : ∃ u : Fin n → ℝ, (∀ a, ∑ b, T a b * u b = v a) ∧ ∀ b, |u b| ≤ 2 * R / K := by
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := (Matrix.of T).mulVecLin
  have hL : ∀ u a, L u a = ∑ b, T a b * u b := fun u a => rfl
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    ext b
    have := solve_bound hK hT (v := 0) (R := 0) (by simp) (fun a => by rw [← hL, hu]) b
    simpa using this
  obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.1 hinj v
  have h : ∀ a, ∑ b, T a b * u b = v a := fun a => by rw [← hL, hu]
  exact ⟨u, h, solve_bound hK hT hv h⟩

/-! ### the sign and the Gaussian column -/

noncomputable def sg (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0

lemma sg_meas : Measurable sg :=
  Measurable.ite measurableSet_Ioi measurable_const (Measurable.ite measurableSet_Iio measurable_const measurable_const)

lemma sg_abs (x : ℝ) : |sg x| ≤ 1 := by unfold sg; split_ifs <;> simp

lemma sg_neg (x : ℝ) : sg (-x) = -sg x := by
  unfold sg
  rcases lt_trichotomy x 0 with h | h | h
  · simp [h, not_lt.2 h.le]
  · simp [h]
  · simp [h, not_lt.2 h.le]

lemma mul_sg (x : ℝ) : x * sg x = |x| := by
  unfold sg
  rcases lt_trichotomy x 0 with h | h | h
  · simp [h, not_lt.2 h.le, abs_of_neg h]
  · simp [h]
  · simp [h, abs_of_pos h]

noncomputable abbrev ga (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => gaussianReal 0 1

noncomputable def kap : ℝ := ∫ x, |x| ∂gaussianReal 0 1

lemma gint : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 1).integrable (by simp)

lemma kap_pos : 0 < kap := by
  unfold kap
  rw [integral_pos_iff_support_of_nonneg (fun x => abs_nonneg x) gint.abs]
  have h : (Function.support fun x : ℝ => |x|) = {0}ᶜ := by ext x; simp
  rw [h]
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [prob_compl_eq_one_sub (measurableSet_singleton 0)]
  simp

noncomputable def hh {n : ℕ} (a b : Fin n) (g : Fin n → ℝ) : ℝ := g a * sg (g b)

lemma hh_meas {n : ℕ} (a b : Fin n) : Measurable (hh a b) :=
  (measurable_pi_apply a).mul (sg_meas.comp (measurable_pi_apply b))

lemma hh_abs {n : ℕ} (a b : Fin n) (g : Fin n → ℝ) : |hh a b g| ≤ |g a| := by
  unfold hh; rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (sg_abs _)

lemma coord_mem {n : ℕ} (a : Fin n) : MemLp (fun g : Fin n → ℝ => g a) 2 (ga n) :=
  (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) a)

lemma coord_sq {n : ℕ} (a : Fin n) : ∫ g, g a ^ 2 ∂ga n = 1 := by
  have h := (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) a)
  have h1 : ∫ g, g a ^ 2 ∂ga n = ∫ x, x ^ 2 ∂gaussianReal 0 1 := by
    rw [← h.map_eq, integral_map h.measurable.aemeasurable (by fun_prop)]
  have h2 := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_of_integral_eq_zero aemeasurable_id (by simp [integral_id_gaussianReal])] at h2
  rw [h1]; simpa using h2

lemma hh_mem {n : ℕ} (a b : Fin n) : MemLp (hh a b) 2 (ga n) :=
  (coord_mem a).mono (hh_meas a b).aestronglyMeasurable (ae_of_all _ fun g => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact hh_abs a b g)

lemma hh_sq {n : ℕ} (a b : Fin n) : ∫ g, hh a b g ^ 2 ∂ga n ≤ 1 := by
  rw [← coord_sq a]
  refine integral_mono (hh_mem a b).integrable_sq (coord_mem a).integrable_sq fun g => ?_
  exact sq_le_sq.2 (hh_abs a b g)

lemma hh_mean {n : ℕ} (a b : Fin n) : ∫ g, hh a b g ∂ga n = if a = b then kap else 0 := by
  split_ifs with hab
  · subst hab
    have h := (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) a)
    unfold kap
    rw [← h.map_eq, integral_map h.measurable.aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun g => mul_sg _)
  · let R : (Fin n → ℝ) → (Fin n → ℝ) := fun x j => (if j = b then (fun y : ℝ => -y) else (fun y : ℝ => y)) (x j)
    have hneg : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨measurable_neg, by rw [gaussianReal_map_neg]; simp⟩
    have hR : MeasurePreserving R (ga n) (ga n) := by
      refine measurePreserving_pi _ _ fun j => ?_
      by_cases h : j = b
      · simp only [h, if_true]; exact hneg
      · simp only [h, if_false]; exact MeasurePreserving.id _
    have h1 : ∫ g, hh a b (R g) ∂ga n = ∫ g, hh a b g ∂ga n := by
      have := integral_map (μ := ga n) hR.measurable.aemeasurable (f := hh a b)
        (hh_meas a b).aestronglyMeasurable
      rw [← this, hR.map_eq]
    have h2 : ∀ g, hh a b (R g) = -hh a b g := by
      intro g; simp [hh, R, hab, sg_neg]
    simp only [h2, integral_neg] at h1
    linarith

/-! ### concentration -/

noncomputable def TT {n m : ℕ} (w : Fin m → ℝ) (a b : Fin n) (G : Fin m → Fin n → ℝ) : ℝ :=
  ∑ j, w j * hh a b (G j)

lemma bad1 {n m : ℕ} (w : Fin m → ℝ) (a b : Fin n) {c : ℝ} (hc : 0 < c) :
    gaussianMatrix n m {G | c ≤ |TT w a b G - (if a = b then kap * ∑ j, w j else 0)|}
      ≤ ENNReal.ofReal ((∑ j, w j ^ 2) / c ^ 2) := by
  have hm : ∀ j, MemLp (fun g => w j * hh a b g) 2 (ga n) := fun j => (hh_mem a b).const_mul (w j)
  have hm' : ∀ j, MemLp (fun G : Fin m → Fin n → ℝ => w j * hh a b (G j)) 2 (gaussianMatrix n m) := fun j =>
    (hm j).comp_measurePreserving (measurePreserving_eval (fun _ : Fin m => ga n) j)
  have hTT : TT w a b = ∑ j, fun G : Fin m → Fin n → ℝ => w j * hh a b (G j) := by
    ext G; simp [TT]
  have hT : MemLp (TT w a b) 2 (gaussianMatrix n m) := by
    rw [hTT]; exact memLp_finsetSum' _ fun j _ => hm' j
  have hprob : IsProbabilityMeasure (gaussianMatrix n m) := by unfold gaussianMatrix; infer_instance
  have hmean : ∫ G, TT w a b G ∂gaussianMatrix n m = if a = b then kap * ∑ j, w j else 0 := by
    unfold TT
    rw [integral_finsetSum _ fun j _ => (hm' j).integrable (by norm_num)]
    have : ∀ j, ∫ G, w j * hh a b (G j) ∂gaussianMatrix n m = w j * if a = b then kap else 0 := by
      intro j
      have h := measurePreserving_eval (fun _ : Fin m => ga n) j
      rw [← hh_mean a b, ← integral_const_mul]
      have h2 := integral_map (μ := gaussianMatrix n m) h.measurable.aemeasurable
        (f := fun g => w j * hh a b g) ((hh_meas a b).const_mul _).aestronglyMeasurable
      have h3 : (gaussianMatrix n m).map (Function.eval j) = ga n := h.map_eq
      rw [h3] at h2; exact h2.symm
    simp only [this, ← Finset.sum_mul]
    split_ifs <;> ring
  have hvar : variance (TT w a b) (gaussianMatrix n m) ≤ ∑ j, w j ^ 2 := by
    rw [hTT]; unfold gaussianMatrix
    rw [variance_sum_pi hm]
    refine Finset.sum_le_sum fun j _ => ?_
    refine (variance_le_expectation_sq (hm j).aestronglyMeasurable).trans ?_
    have : ∫ g, (w j * hh a b g) ^ 2 ∂ga n = w j ^ 2 * ∫ g, hh a b g ^ 2 ∂ga n := by
      rw [← integral_const_mul]; congr 1; ext g; ring
    calc _ = w j ^ 2 * ∫ g, hh a b g ^ 2 ∂ga n := this
      _ ≤ w j ^ 2 * 1 := mul_le_mul_of_nonneg_left (hh_sq a b) (sq_nonneg _)
      _ = _ := mul_one _
  have h := meas_ge_le_variance_div_sq hT hc
  rw [hmean] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hvar (sq_nonneg _)))

lemma bad2 {n m : ℕ} (j : Fin m) (a : Fin n) {L : ℝ} (hL : 0 < L) :
    gaussianMatrix n m {G | L ≤ |G j a|} ≤ ENNReal.ofReal (1 / L ^ 2) := by
  have h := measurePreserving_eval (fun _ : Fin m => ga n) j
  have h1 : gaussianMatrix n m {G | L ≤ |G j a|} = ga n {g | L ≤ |g a|} :=
    h.measure_preimage (measurableSet_le measurable_const (measurable_pi_apply a).abs).nullMeasurableSet
  have hmean : ∫ g, g a ∂ga n = 0 := by
    have h := measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) a
    have h2 := integral_map (μ := ga n) h.measurable.aemeasurable (f := fun x : ℝ => x) (by fun_prop)
    rw [h.map_eq, integral_id_gaussianReal] at h2
    exact h2.symm
  have h2 := meas_ge_le_variance_div_sq (coord_mem a) hL
  rw [hmean] at h2
  simp only [sub_zero] at h2
  rw [h1]
  refine h2.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (sq_nonneg _)))
  exact (variance_le_expectation_sq (coord_mem a).aestronglyMeasurable).trans (coord_sq a).le

/-! ### the norm of the correction -/

lemma norm_bound {p : ℝ≥0∞} (hp : 1 < p) {σ : ℕ → ℝ} (hσ : ∀ j, 0 < σ j) {m : ℕ} {f : Fin m → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ j, |f j| ≤ c * σ j ^ ((1 - p⁻¹.toReal)⁻¹ - 1)) :
    ‖(WithLp.toLp p f : PiLp p fun _ : Fin m => ℝ)‖ ≤
      c * (∑ j : Fin m, σ j ^ (1 - p⁻¹.toReal)⁻¹) ^ p⁻¹.toReal := by
  rcases eq_or_ne p ⊤ with rfl | hpt
  · rw [PiLp.norm_eq_ciSup]
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, sub_zero, inv_one, sub_self, Real.rpow_zero, mul_one] at hf ⊢
    exact Real.iSup_le (fun j => hf j) hc
  · have hP : 1 < p.toReal := by
      have := (ENNReal.toReal_lt_toReal (by simp) hpt).2 hp
      simpa using this
    set P := p.toReal with hPdef
    have ht : p⁻¹.toReal = P⁻¹ := by rw [ENNReal.toReal_inv]
    rw [ht] at hf ⊢
    have h0 : 0 < P := by linarith
    have h1 : 1 - P⁻¹ ≠ 0 := by
      have : P⁻¹ < 1 := inv_lt_one_of_one_lt₀ hP
      linarith
    have h1' : P - 1 ≠ 0 := by linarith
    have he : ((1 - P⁻¹)⁻¹ - 1) * P = (1 - P⁻¹)⁻¹ := by field_simp; ring
    rw [PiLp.norm_eq_sum h0, one_div]
    have h2 : ∑ j, ‖f j‖ ^ P ≤ c ^ P * ∑ j : Fin m, σ j ^ (1 - P⁻¹)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      calc ‖f j‖ ^ P ≤ (c * σ j ^ ((1 - P⁻¹)⁻¹ - 1)) ^ P := Real.rpow_le_rpow (norm_nonneg _) (hf j) h0.le
        _ = _ := by rw [Real.mul_rpow hc (Real.rpow_nonneg (hσ j).le _), ← Real.rpow_mul (hσ j).le, he]
    have h3 : 0 ≤ ∑ j : Fin m, σ j ^ (1 - P⁻¹)⁻¹ := Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hσ j).le _
    calc (∑ j, ‖f j‖ ^ P) ^ P⁻¹ ≤ (c ^ P * ∑ j : Fin m, σ j ^ (1 - P⁻¹)⁻¹) ^ P⁻¹ :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _) h2 (by positivity)
      _ = _ := by rw [Real.mul_rpow (Real.rpow_nonneg hc _) h3, ← Real.rpow_mul hc, mul_inv_cancel₀ h0.ne', Real.rpow_one]

/-- On the good event the section has radius close to `σ 0`. -/
lemma good {p : ℝ≥0∞} (hp : 1 < p) {σ : ℕ → ℝ} (hσ : ∀ j, 0 < σ j) {n m : ℕ} (hm : 0 < m)
    {G : Fin m → Fin n → ℝ} {L W η : ℝ} (hη : 0 < η) (hη1 : η < 1 / 3) (hL : 0 < L)
    (hW : W = ∑ j : Fin m, σ j ^ (1 - p⁻¹.toReal)⁻¹)
    (h1 : ∀ a b : Fin n, |TT (fun j : Fin m => σ j ^ (1 - p⁻¹.toReal)⁻¹) a b G - (if a = b then kap * W else 0)|
      ≤ kap * W / (2 * n))
    (h2 : ∀ a, |G ⟨0, hm⟩ a| ≤ L)
    (h3 : n * (2 * (σ 0 * L) / (kap * W)) * W ^ p⁻¹.toReal ≤ η) :
    ENNReal.ofReal ((1 - 3 * η) * σ 0) < radius p σ G := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  set z : Fin m := ⟨0, hm⟩ with hz
  set q := (1 - p⁻¹.toReal)⁻¹ with hq
  have hWpos : 0 < W := by
    rw [hW]; exact Finset.sum_pos (fun j _ => Real.rpow_pos_of_pos (hσ j) _) ⟨z, Finset.mem_univ _⟩
  have hK : 0 < kap * W := mul_pos kap_pos hWpos
  have hs0 := hσ 0
  obtain ⟨u, hu, hub⟩ := solve hK h1 (fun a => -((1 - η) * σ 0 * G z a)) (R := σ 0 * L) (by
    intro a
    rw [abs_neg, abs_mul, abs_of_pos (mul_pos (by linarith) hs0)]
    have := h2 a
    calc (1 - η) * σ 0 * |G z a| ≤ 1 * σ 0 * L := by gcongr; linarith
      _ = _ := by ring)
  set U := 2 * (σ 0 * L) / (kap * W) with hU
  have hU0 : 0 ≤ U := by positivity
  let y : Fin m → ℝ := fun j => σ j ^ q * ∑ b, u b * sg (G j b)
  have hy : ∀ j, |y j / σ j| ≤ (n * U) * σ j ^ (q - 1) := by
    intro j
    have e1 : y j / σ j = σ j ^ (q - 1) * ∑ b, u b * sg (G j b) := by
      simp only [y]; rw [Real.rpow_sub_one (hσ j).ne']; ring
    have e2 : |∑ b, u b * sg (G j b)| ≤ n * U := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ b ∈ Finset.univ, |u b * sg (G j b)| ≤ U := by
        intro b _
        rw [abs_mul]
        calc |u b| * |sg (G j b)| ≤ U * 1 := mul_le_mul (hub b) (sg_abs _) (abs_nonneg _) hU0
          _ = U := mul_one _
      refine (Finset.sum_le_sum this).trans ?_
      simp
    rw [e1, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hσ j) _), mul_comm]
    exact mul_le_mul_of_nonneg_right e2 (Real.rpow_nonneg (hσ j).le _)
  have hyn : ‖(WithLp.toLp p fun j => y j / σ j : PiLp p fun _ : Fin m => ℝ)‖ ≤ η := by
    refine (norm_bound hp hσ (by positivity) hy).trans ?_
    rw [← hW]; exact h3
  have hy0 : |y z| ≤ η * σ 0 := by
    have := (PiLp.norm_apply_le (WithLp.toLp p fun j => y j / σ j : PiLp p fun _ : Fin m => ℝ) z).trans hyn
    have h' : |y z / σ 0| ≤ η := this
    rwa [abs_div, abs_of_pos hs0, div_le_iff₀ hs0] at h'
  let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun j => (if j = z then (1 - η) * σ 0 else 0) + y j
  have hxz : x z = (1 - η) * σ 0 + y z := by simp [x]
  have hxE : x ∈ ellipsoid p σ m := by
    have e : (WithLp.toLp p fun j => x j / σ j : PiLp p fun _ : Fin m => ℝ)
        = PiLp.single p z (1 - η) + WithLp.toLp p fun j => y j / σ j := by
      ext j
      by_cases h : j = z
      · subst h
        have : ((z : Fin m) : ℕ) = 0 := rfl
        simp [x, this, add_div, hs0.ne']
      · simp [x, h]
    show ‖(WithLp.toLp p fun j => x j / σ j : PiLp p fun _ : Fin m => ℝ)‖ ≤ 1
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hker : ∀ a, ∑ j, G j a * x j = 0 := by
    intro a
    have e1 : ∑ j, G j a * x j = (1 - η) * σ 0 * G z a + ∑ j, G j a * y j := by
      simp only [x, mul_add, Finset.sum_add_distrib]
      congr 1
      simp; ring
    have e2 : ∑ j, G j a * y j = ∑ b, TT (fun j : Fin m => σ j ^ q) a b G * u b := by
      simp only [TT, hh, y, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e1, e2, hu]; ring
  have hle : ENNReal.ofReal ‖x‖ ≤ radius p σ G := by
    unfold radius
    exact le_iSup₂ (f := fun (x : EuclideanSpace ℝ (Fin m)) (_ : x ∈ {x ∈ ellipsoid p σ m |
      ∀ i, ∑ j, G j i * x j = 0}) => ENNReal.ofReal ‖x‖) x ⟨hxE, hker⟩
  refine lt_of_lt_of_le ?_ hle
  have h5 : |x z| ≤ ‖x‖ := PiLp.norm_apply_le x z
  have h6 : (1 - 2 * η) * σ 0 ≤ x z := by
    have := (abs_le.1 hy0).1
    rw [hxz]; linarith
  have h7 : 0 < η * σ 0 := mul_pos hη hs0
  have h8 : (1 - 3 * η) * σ 0 < ‖x‖ := by
    calc (1 - 3 * η) * σ 0 < (1 - 2 * η) * σ 0 := by linarith
      _ ≤ x z := h6
      _ ≤ |x z| := le_abs_self _
      _ ≤ ‖x‖ := h5
  refine (ENNReal.ofReal_lt_ofReal_iff ?_).2 h8
  have : 0 < (1 - 3 * η) * σ 0 := mul_pos (by linarith) hs0
  linarith

theorem part1 (p : ℝ≥0∞) (σ : ℕ → ℝ) (hp : 1 < p) (hσ : ∀ j, 0 < σ j) (hanti : Antitone σ)
    (hdiv : ¬ Summable (fun j => σ j ^ (1 - p⁻¹.toReal)⁻¹)) (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m => gaussianMatrix n m {G | radius p σ G ≤ ENNReal.ofReal ((1 - ε) * σ 0)})
      atTop (𝓝 0) := by
  have hs0 := hσ 0
  set t := p⁻¹.toReal with ht
  have ht1 : t < 1 := by
    have h1 : p⁻¹ < 1 := ENNReal.inv_lt_one.2 hp
    have := (ENNReal.toReal_lt_toReal (ne_top_of_lt h1) ENNReal.one_ne_top).2 h1
    rwa [ENNReal.toReal_one] at this
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  set q := (1 - t)⁻¹ with hq
  have hq0 : 0 < q := inv_pos.2 (by linarith)
  set η := min ε (1 / 2) / 3 with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 / 3 := by
    have : min ε (1 / 2) ≤ 1 / 2 := min_le_right _ _
    linarith
  have hηε : 3 * η ≤ ε := by
    have : min ε (1 / 2) ≤ ε := min_le_left _ _
    linarith
  let W : ℕ → ℝ := fun m => ∑ j : Fin m, σ j ^ q
  have hWt : Tendsto W atTop atTop := by
    have := (not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun j => Real.rpow_nonneg (hσ j).le q)).1 hdiv
    refine this.congr fun m => ?_
    exact (Fin.sum_univ_eq_sum_range (fun j => σ j ^ q) m).symm
  let Bd : ℕ → ℝ≥0∞ := fun m => ∑ _a : Fin n, ∑ _b : Fin n,
      ENNReal.ofReal (σ 0 ^ q * (2 * n / kap) ^ 2 * (W m)⁻¹) + ∑ _a : Fin n, ENNReal.ofReal ((W m) ^ (-(1 - t)))
  have hinv : Tendsto (fun m => (W m)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hWt
  have hpow : Tendsto (fun m => (W m) ^ (-(1 - t))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp hWt
  have hpow2 : Tendsto (fun m => (2 * n * σ 0 / kap) * (W m) ^ (-((1 - t) / 2))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (y := (1 - t) / 2) (by linarith)).comp hWt).const_mul
      (2 * n * σ 0 / kap)
  have hBd : Tendsto Bd atTop (𝓝 0) := by
    have e1 : Tendsto (fun m => ENNReal.ofReal (σ 0 ^ q * (2 * n / kap) ^ 2 * (W m)⁻¹)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (hinv.const_mul (σ 0 ^ q * (2 * n / kap) ^ 2))
      simpa using this
    have e2 : Tendsto (fun m => ENNReal.ofReal ((W m) ^ (-(1 - t)))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal hpow
      simpa using this
    have e3 := (tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun _ _ =>
      tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun _ _ => e1).add
      (tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun _ _ => e2)
    have e4 : (0 : ℝ≥0∞) = ∑ _a : Fin n, ∑ _b : Fin n, (0 : ℝ≥0∞) + ∑ _a : Fin n, (0 : ℝ≥0∞) := by simp
    rw [e4]; exact e3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBd
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hWt.eventually_gt_atTop 0, eventually_gt_atTop 0,
    hpow2.eventually_le_const hη0] with m hW0 hm hsmall
  set L := (W m) ^ ((1 - t) / 2) with hL
  have hL0 : 0 < L := Real.rpow_pos_of_pos hW0 _
  have hK : 0 < kap * W m := mul_pos kap_pos hW0
  let w : Fin m → ℝ := fun j => σ j ^ q
  let B1 : Fin n → Fin n → Set (Fin m → Fin n → ℝ) := fun a b =>
    {G | kap * W m / (2 * n) ≤ |TT w a b G - (if a = b then kap * W m else 0)|}
  let B2 : Fin n → Set (Fin m → Fin n → ℝ) := fun a => {G | L ≤ |G ⟨0, hm⟩ a|}
  have hsub : {G : Fin m → Fin n → ℝ | radius p σ G ≤ ENNReal.ofReal ((1 - ε) * σ 0)} ⊆
      (⋃ a, ⋃ b, B1 a b) ∪ ⋃ a, B2 a := by
    intro G hG
    by_contra hno
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hno
    have h1 : ∀ a b, |TT w a b G - (if a = b then kap * W m else 0)| ≤ kap * W m / (2 * n) := fun a b =>
      (not_le.1 (hno.1 a b)).le
    have h2 : ∀ a, |G ⟨0, hm⟩ a| ≤ L := fun a => (not_le.1 (hno.2 a)).le
    have h3 : n * (2 * (σ 0 * L) / (kap * W m)) * W m ^ t ≤ η := by
      refine le_trans (le_of_eq ?_) hsmall
      have e : W m ^ (-((1 - t) / 2)) = L * W m ^ t / W m := by
        rw [hL, ← Real.rpow_add hW0, ← Real.rpow_sub_one hW0.ne']; congr 1; ring
      rw [e]; have := kap_pos.ne'; field_simp
    have h4 := good hp hσ hm hη0 hη1 hL0 rfl h1 h2 h3
    have h5 : ENNReal.ofReal ((1 - ε) * σ 0) ≤ ENNReal.ofReal ((1 - 3 * η) * σ 0) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hs0.le)
    exact absurd (hG.trans h5) (not_le.2 h4)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun a _ =>
      (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun b _ => ?_))
    have hn : (0:ℝ) < n := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) b.2)
    have h := bad1 w a b (c := kap * W m / (2 * n)) (by positivity)
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : ∑ j, w j ^ 2 ≤ σ 0 ^ q * W m := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hσ j).le (hanti (Nat.zero_le _)) hq0.le)
        (Real.rpow_nonneg (hσ j).le _)
    calc (∑ j, w j ^ 2) / (kap * W m / (2 * n)) ^ 2 ≤ σ 0 ^ q * W m / (kap * W m / (2 * n)) ^ 2 :=
          div_le_div_of_nonneg_right h1 (sq_nonneg _)
      _ = _ := by have := kap_pos.ne'; field_simp
  · refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (bad2 ⟨0, hm⟩ a hL0).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [hL, ← Real.rpow_natCast, ← Real.rpow_mul hW0.le, Real.rpow_neg hW0.le, one_div]
    congr 2; push_cast; ring

/-! ### polynomial semiaxes -/

lemma poly_summable {s : ℝ} : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-s)) ↔ 1 < s := by
  rw [← Real.summable_one_div_nat_add_rpow 1 s]
  refine summable_congr fun j => ?_
  have : (0:ℝ) < (j:ℝ) + 1 := by positivity
  rw [abs_of_pos this, Real.rpow_neg this.le, one_div]

lemma poly_bound {s : ℝ} (hs : 1 < s) : ∃ S : ℝ, 0 ≤ S ∧ ∀ m : ℕ, ∑ j : Fin m, ((j : ℝ) + 1) ^ (-s) ≤ S := by
  have h := poly_summable.2 hs
  have h0 : ∀ j : ℕ, 0 ≤ ((j : ℝ) + 1) ^ (-s) := fun j => by positivity
  refine ⟨∑' j : ℕ, ((j : ℝ) + 1) ^ (-s), tsum_nonneg h0, fun m => ?_⟩
  rw [Fin.sum_univ_eq_sum_range (fun j => ((j : ℝ) + 1) ^ (-s)) m]
  exact h.sum_le_tsum _ fun j _ => h0 j

lemma bounded (p : ℝ≥0∞) (lam : ℝ) (hp : 1 ≤ p) (hl : max 0 (1 / 2 - p⁻¹.toReal) < lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (x : EuclideanSpace ℝ (Fin m)),
      x ∈ ellipsoid p (fun j => ((j : ℝ) + 1) ^ (-lam)) m → ‖x‖ ≤ C := by
  have hl0 : 0 < lam := (le_max_left _ _).trans_lt hl
  have hl1 : 1 / 2 - p⁻¹.toReal < lam := (le_max_right _ _).trans_lt hl
  have : Fact (1 ≤ p) := ⟨hp⟩
  set σ : ℕ → ℝ := fun j => ((j : ℝ) + 1) ^ (-lam) with hσ
  have hσ0 : ∀ j, 0 < σ j := fun j => by simp only [hσ]; positivity
  have hσ1 : ∀ j, σ j ≤ 1 := fun j =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by linarith)
  have hσ2 : ∀ j, σ j ^ 2 = ((j : ℝ) + 1) ^ (-(2 * lam)) := by
    intro j
    simp only [hσ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
  suffices h : ∃ S : ℝ, 0 ≤ S ∧ ∀ (m : ℕ) (x : EuclideanSpace ℝ (Fin m)), x ∈ ellipsoid p σ m →
      ∑ j, x j ^ 2 ≤ S by
    obtain ⟨S, hS, h⟩ := h
    refine ⟨Real.sqrt S + 1, by positivity, fun m x hx => ?_⟩
    rw [EuclideanSpace.norm_eq]
    have := Real.sqrt_le_sqrt (h m x hx)
    simp only [Real.norm_eq_abs, sq_abs]
    linarith
  have hz1 : ∀ (m : ℕ) (x : EuclideanSpace ℝ (Fin m)), x ∈ ellipsoid p σ m → ∀ j, |x j / σ j| ≤ 1 :=
    fun m x hx j => (PiLp.norm_apply_le (WithLp.toLp p fun j => x j / σ j : PiLp p fun _ : Fin m => ℝ) j).trans hx
  have hxz : ∀ (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) (j : Fin m), x j ^ 2 = (x j / σ j) ^ 2 * σ j ^ 2 := by
    intro m x j; have := (hσ0 j).ne'; field_simp
  rcases eq_or_ne p ⊤ with hpt | hpt
  · have h2 : 1 < 2 * lam := by
      rw [hpt] at hl1; simp at hl1; linarith
    obtain ⟨S, hS, h⟩ := poly_bound h2
    refine ⟨S, hS, fun m x hx => (Finset.sum_le_sum fun j _ => ?_).trans (h m)⟩
    rw [hxz, ← hσ2]
    have := (sq_le_one_iff_abs_le_one _).2 (hz1 m x hx j)
    exact mul_le_of_le_one_left (sq_nonneg _) this
  · set P := p.toReal with hP
    have hP1 : 1 ≤ P := by
      have := (ENNReal.toReal_le_toReal (by simp) hpt).2 hp
      simpa using this
    have hP0 : 0 < P := by linarith
    have hsumP : ∀ (m : ℕ) (x : EuclideanSpace ℝ (Fin m)), x ∈ ellipsoid p σ m → ∑ j, |x j / σ j| ^ P ≤ 1 := by
      intro m x hx
      have h : ‖(WithLp.toLp p fun j => x j / σ j : PiLp p fun _ : Fin m => ℝ)‖ ≤ 1 := hx
      rw [PiLp.norm_eq_sum hP0] at h
      have h0 : 0 ≤ ∑ j, |x j / σ j| ^ P := Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _
      by_contra hlt
      exact absurd h (not_le.2 (Real.one_lt_rpow (not_le.1 hlt) (by positivity)))
    rcases le_or_gt P 2 with h2 | h2
    · refine ⟨1, zero_le_one, fun m x hx => (Finset.sum_le_sum fun j _ => ?_).trans (hsumP m x hx)⟩
      rw [hxz]
      have h3 := hz1 m x hx j
      calc (x j / σ j) ^ 2 * σ j ^ 2 ≤ (x j / σ j) ^ 2 * 1 := by
            gcongr; exact pow_le_one₀ (hσ0 j).le (hσ1 j)
        _ = |x j / σ j| ^ (2:ℝ) := by rw [mul_one, ← sq_abs]; exact (Real.rpow_two _).symm
        _ ≤ _ := by
            rcases eq_or_lt_of_le (abs_nonneg (x j / σ j)) with h0 | h0
            · rw [← h0, Real.zero_rpow two_ne_zero, Real.zero_rpow hP0.ne']
            · exact Real.rpow_le_rpow_of_exponent_ge h0 h3 h2
    · have hQ1 : 1 < P / 2 := by linarith
      have hconj := Real.HolderConjugate.conjExponent hQ1
      set Q := Real.conjExponent (P / 2) with hQ
      have hQe : Q = P / (P - 2) := by
        rw [hQ]; unfold Real.conjExponent
        have : P - 2 ≠ 0 := by linarith
        have : P / 2 - 1 ≠ 0 := by linarith
        field_simp
      have hl2 : 1 < 2 * lam * Q := by
        have e : p⁻¹.toReal = P⁻¹ := by rw [ENNReal.toReal_inv]
        rw [e] at hl1
        have hp2 : 0 < P - 2 := by linarith
        have h3 : (1 / 2 - P⁻¹) * (2 * P) < lam * (2 * P) := by gcongr
        have h4 : (1 / 2 - P⁻¹) * (2 * P) = P - 2 := by field_simp
        rw [hQe, ← mul_div_assoc, one_lt_div hp2]; linarith
      obtain ⟨S, hS, h⟩ := poly_bound hl2
      refine ⟨S ^ (1 / Q), by positivity, fun m x hx => ?_⟩
      have h3 := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin m)) (fun j => (x j / σ j) ^ 2)
        (fun j => σ j ^ 2) hconj
      have e1 : ∑ j, x j ^ 2 = ∑ j : Fin m, (x j / σ j) ^ 2 * σ j ^ 2 := Finset.sum_congr rfl fun j _ => hxz m x j
      have e2 : ∑ j : Fin m, |(x j / σ j) ^ 2| ^ (P / 2) ≤ 1 := by
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (hsumP m x hx)
        have : |(x j / σ j) ^ 2| = |x j / σ j| ^ (2:ℝ) := by
          rw [abs_pow]; exact (Real.rpow_two _).symm
        rw [this, ← Real.rpow_mul (abs_nonneg _)]; congr 1; ring
      have e3 : ∑ j : Fin m, |σ j ^ 2| ^ Q ≤ S := by
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (h m)
        rw [abs_of_nonneg (sq_nonneg _), hσ2, ← Real.rpow_mul (by positivity)]; congr 1; ring
      have hQ0 : 0 < Q := hconj.symm.pos
      rw [e1]
      refine h3.trans ?_
      have f1 : (∑ j : Fin m, |(x j / σ j) ^ 2| ^ (P / 2)) ^ (1 / (P / 2)) ≤ 1 :=
        Real.rpow_le_one (Finset.sum_nonneg fun j _ => by positivity) e2 (by positivity)
      have f2 : (∑ j : Fin m, |σ j ^ 2| ^ Q) ^ (1 / Q) ≤ S ^ (1 / Q) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => by positivity) e3 (by positivity)
      calc _ ≤ 1 * S ^ (1 / Q) := mul_le_mul f1 f2 (Real.rpow_nonneg (Finset.sum_nonneg fun j _ => by positivity) _) zero_le_one
        _ = _ := one_mul _

instance (n m : ℕ) : IsProbabilityMeasure (gaussianMatrix n m) := by unfold gaussianMatrix; infer_instance

theorem part2 (p : ℝ≥0∞) (lam : ℝ) (hp : 1 ≤ p) (hl : max 0 (1 / 2 - p⁻¹.toReal) < lam)
    (hl' : lam ≤ 1 - p⁻¹.toReal) : IsGreatest (decaySet p fun j => ((j : ℝ) + 1) ^ (-lam)) 0 := by
  have hl0 : 0 < lam := (le_max_left _ _).trans_lt hl
  constructor
  · obtain ⟨C, hC, h⟩ := bounded p lam hp hl
    refine ⟨le_rfl, C, 1, 1, hC, one_pos, one_pos, fun n m hn _ => ?_⟩
    have : {G : Fin m → Fin n → ℝ | radius p (fun j => ((j : ℝ) + 1) ^ (-lam)) G
        ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-(0:ℝ)))} = Set.univ := by
      refine Set.eq_univ_of_forall fun G => ?_
      show radius p _ G ≤ _
      rw [neg_zero, Real.rpow_zero, mul_one]
      exact iSup₂_le fun x hx => ENNReal.ofReal_le_ofReal (h m x hx.1)
    rw [this, measure_univ]
    exact ENNReal.ofReal_le_one.2 (by have := Real.exp_pos (-1 * (n:ℝ)); linarith)
  · rintro r ⟨hr0, C, C₁, C₂, hC, hC1, hC2, h⟩
    by_contra hr
    push Not at hr
    have hp1 : 1 < p := by
      refine lt_of_le_of_ne hp fun he => ?_
      rw [← he] at hl'; simp at hl'; linarith
    have ht1 : 0 < 1 - p⁻¹.toReal := hl0.trans_le hl'
    have hdiv : ¬ Summable (fun j : ℕ => (((j : ℝ) + 1) ^ (-lam)) ^ (1 - p⁻¹.toReal)⁻¹) := by
      have e : (fun j : ℕ => (((j : ℝ) + 1) ^ (-lam)) ^ (1 - p⁻¹.toReal)⁻¹)
          = fun j : ℕ => ((j : ℝ) + 1) ^ (-(lam * (1 - p⁻¹.toReal)⁻¹)) := by
        ext j; rw [← Real.rpow_mul (by positivity)]; congr 1; ring
      rw [e, poly_summable, not_lt, ← div_eq_mul_inv, div_le_one ht1]
      exact hl'
    have hanti : Antitone fun j : ℕ => ((j : ℝ) + 1) ^ (-lam) := by
      intro i j hij
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by have : (i:ℝ) ≤ j := by exact_mod_cast hij
                                                            linarith) (by linarith)
    have l1 : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-r)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hr).comp tendsto_natCast_atTop_atTop).const_mul C
    have l2 : Tendsto (fun n : ℕ => C₁ * Real.exp (-C₂ * n)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => -C₂ * (n : ℝ)) atTop atBot :=
        tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith)
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C₁
    obtain ⟨n, hn1, hn2, hn⟩ := ((l1.eventually_le_const (show (0:ℝ) < 1 / 2 by norm_num)).and
      ((l2.eventually_le_const (show (0:ℝ) < 1 / 2 by norm_num)).and (eventually_ge_atTop 1))).exists
    have hlim := part1 p (fun j => ((j : ℝ) + 1) ^ (-lam)) hp1 (fun j => by positivity) hanti hdiv n (1 / 2)
      (by norm_num)
    have hlt : ∀ᶠ m in atTop, gaussianMatrix n m {G | radius p (fun j => ((j : ℝ) + 1) ^ (-lam)) G ≤
        ENNReal.ofReal ((1 - 1 / 2) * (((0:ℕ) : ℝ) + 1) ^ (-lam))} < ENNReal.ofReal (1 / 2) :=
      hlim.eventually_lt_const (by simp)
    obtain ⟨m, hm1, hm2⟩ := (hlt.and (eventually_gt_atTop n)).exists
    refine absurd hm1 (not_lt.2 ?_)
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ((h n m hn hm2).trans (measure_mono ?_))
    · linarith
    · intro G hG
      refine le_trans hG (ENNReal.ofReal_le_ofReal ?_)
      simp; norm_num at hn1 ⊢; linarith

end RandSec

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_14504_c2.main :=
  ⟨RandSec.part1, RandSec.part2⟩
