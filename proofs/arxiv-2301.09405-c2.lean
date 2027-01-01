import OMAStatements.S_arxiv_2301_09405_c2
import Mathlib

namespace HullSig
open Set MeasureTheory Filter Topology OMA.S_arxiv_2301_09405_c2

/-! ### Volume of the corner simplex -/

def Sn (n : ℕ) (r : ℝ) : Set (Fin n → ℝ) := {v | (∀ i, 0 ≤ v i) ∧ ∑ i, v i ≤ r}

lemma Sn_meas (n : ℕ) (r : ℝ) : MeasurableSet (Sn n r) := by
  have : IsClosed (Sn n r) := by
    have : Sn n r = (⋂ i, {v : Fin n → ℝ | 0 ≤ v i}) ∩ {v | ∑ i, v i ≤ r} := by
      ext v; simp [Sn]
    rw [this]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le (by fun_prop) continuous_const)
  exact this.measurableSet

lemma Sn_vol (n : ℕ) : ∀ r : ℝ, 0 ≤ r → volume (Sn n r) = ENNReal.ofReal (r ^ n / n.factorial) := by
  induction n with
  | zero =>
    intro r hr
    have : Sn 0 r = univ := by ext v; simp [Sn, hr]
    rw [this, Measure.volume_pi_eq_dirac 0]; simp
  | succ n ih =>
    intro r hr
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0)
    set T : Set (ℝ × (Fin n → ℝ)) := {p | 0 ≤ p.1 ∧ p.2 ∈ Sn n (r - p.1)} with hT
    have hTm : MeasurableSet T := by
      have : IsClosed T := by
        have : T = {p : ℝ × (Fin n → ℝ) | 0 ≤ p.1} ∩ ((⋂ i, {p | 0 ≤ p.2 i}) ∩
            {p | ∑ i, p.2 i ≤ r - p.1}) := by
          ext p; simp [hT, Sn]
        rw [this]
        exact (isClosed_le continuous_const (by fun_prop)).inter
          ((isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)).inter
            (isClosed_le (by fun_prop) (by fun_prop)))
      exact this.measurableSet
    have hpre : Sn (n + 1) r = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0) ⁻¹' T := by
      ext v
      simp only [Sn, hT, mem_ofPred_eq, mem_preimage, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.insertNthEquiv_zero, Fin.consEquiv_symm_apply, Fin.tail]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, by linarith⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, by linarith⟩
    rw [hpre, hmp.measure_preimage hTm.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_apply hTm]
    have hs : ∀ x : ℝ, volume (Prod.mk x ⁻¹' T)
        = (Icc 0 r).indicator (fun x => ENNReal.ofReal ((r - x) ^ n / n.factorial)) x := by
      intro x
      by_cases hx : x ∈ Icc 0 r
      · rw [indicator_of_mem hx, ← ih (r - x) (by linarith [hx.2])]
        congr 1; ext v; simp [hT, hx.1]
      · rw [indicator_of_notMem hx]
        have : Prod.mk x ⁻¹' T = ∅ := by
          ext v
          simp only [hT, Sn, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2, h3⟩
          exact hx ⟨h1, by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h2 i]⟩
        rw [this]; simp
    simp only [hs]
    rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr,
        intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun x => x ^ n) r,
        integral_pow, Nat.factorial_succ]
      push_cast
      field_simp
      ring_nf
    · exact (Continuous.integrableOn_Icc (by fun_prop))
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      have : 0 ≤ r - x := by linarith [hx.2]
      positivity

/-! ### The path -/

noncomputable def cl (u : ℝ) : ℝ := max 0 (min 1 u)
noncomputable def X (t : ℝ) : ℝ := 1 - cl (5 * t - 1) + cl (5 * t - 2) - cl (5 * t - 3)
noncomputable def Y (t : ℝ) : ℝ := min 0 (5 * t - 1)
noncomputable def Z (t : ℝ) : ℝ := max 0 (5 * t - 4)
noncomputable def P (t : ℝ) : Fin 3 → ℝ := ![X t, Y t, Z t]

noncomputable def dX (t : ℝ) : ℝ :=
  if t < 1/5 then 0 else if t < 2/5 then -5 else if t < 3/5 then 5 else if t < 4/5 then -5 else 0
noncomputable def dY (t : ℝ) : ℝ := if t < 1/5 then 5 else 0
noncomputable def dZ (t : ℝ) : ℝ := if t < 4/5 then 0 else 5

lemma cl0 {u : ℝ} (h : u ≤ 0) : cl u = 0 := by
  unfold cl; exact max_eq_left ((min_le_right _ _).trans h)
lemma cl1 {u : ℝ} (h : 1 ≤ u) : cl u = 1 := by
  unfold cl; rw [min_eq_left h]; norm_num
lemma clu {u : ℝ} (h : 0 ≤ u) (h' : u ≤ 1) : cl u = u := by
  unfold cl; rw [min_eq_right h', max_eq_right h]

lemma X1 {t : ℝ} (h : t ≤ 1/5) : X t = 1 := by
  unfold X; rw [cl0 (by linarith), cl0 (by linarith), cl0 (by linarith)]; ring
lemma X2 {t : ℝ} (h : 1/5 ≤ t) (h' : t ≤ 2/5) : X t = 2 - 5 * t := by
  unfold X; rw [clu (by linarith) (by linarith), cl0 (by linarith), cl0 (by linarith)]; ring
lemma X3 {t : ℝ} (h : 2/5 ≤ t) (h' : t ≤ 3/5) : X t = 5 * t - 2 := by
  unfold X; rw [cl1 (by linarith), clu (by linarith) (by linarith), cl0 (by linarith)]; ring
lemma X4 {t : ℝ} (h : 3/5 ≤ t) (h' : t ≤ 4/5) : X t = 4 - 5 * t := by
  unfold X; rw [cl1 (by linarith), cl1 (by linarith), clu (by linarith) (by linarith)]; ring
lemma X5 {t : ℝ} (h : 4/5 ≤ t) : X t = 0 := by
  unfold X; rw [cl1 (by linarith), cl1 (by linarith), cl1 (by linarith)]; ring
lemma Y1 {t : ℝ} (h : t ≤ 1/5) : Y t = 5 * t - 1 := min_eq_right (by linarith)
lemma Y2 {t : ℝ} (h : 1/5 ≤ t) : Y t = 0 := min_eq_left (by linarith)
lemma Z1 {t : ℝ} (h : t ≤ 4/5) : Z t = 0 := max_eq_left (by linarith)
lemma Z2 {t : ℝ} (h : 4/5 ≤ t) : Z t = 5 * t - 4 := max_eq_right (by linarith)

lemma X_mem (t : ℝ) : 0 ≤ X t ∧ X t ≤ 1 := by
  rcases le_total t (1/5) with h1 | h1
  · rw [X1 h1]; norm_num
  rcases le_total t (2/5) with h2 | h2
  · rw [X2 h1 h2]; constructor <;> linarith
  rcases le_total t (3/5) with h3 | h3
  · rw [X3 h2 h3]; constructor <;> linarith
  rcases le_total t (4/5) with h4 | h4
  · rw [X4 h3 h4]; constructor <;> linarith
  · rw [X5 h4]; norm_num

lemma derivAff {f : ℝ → ℝ} {t l u p q : ℝ} (h1 : l < t) (h2 : t < u)
    (h : ∀ s, l < s → s < u → f s = p * s + q) : deriv f t = p := by
  have he : f =ᶠ[𝓝 t] fun s => p * s + q := by
    filter_upwards [Ioo_mem_nhds h1 h2] with s hs using h s hs.1 hs.2
  rw [he.deriv_eq]
  have := ((hasDerivAt_id t).const_mul p).add_const q
  simpa using this.deriv

def Good (t : ℝ) : Prop := t ≠ 1/5 ∧ t ≠ 2/5 ∧ t ≠ 3/5 ∧ t ≠ 4/5

lemma deriv_X {t : ℝ} (ht : Good t) : deriv X t = dX t := by
  obtain ⟨h1, h2, h3, h4⟩ := ht
  unfold dX
  split_ifs with g1 g2 g3 g4
  · exact derivAff (sub_one_lt t) g1 (q := 1) fun s _ hs => by rw [X1 hs.le]; ring
  · exact derivAff (lt_of_le_of_ne (not_lt.1 g1) h1.symm) g2 (q := 2) fun s hs hs' => by
      rw [X2 hs.le hs'.le]; ring
  · exact derivAff (lt_of_le_of_ne (not_lt.1 g2) h2.symm) g3 (q := -2) fun s hs hs' => by
      rw [X3 hs.le hs'.le]; ring
  · exact derivAff (lt_of_le_of_ne (not_lt.1 g3) h3.symm) g4 (q := 4) fun s hs hs' => by
      rw [X4 hs.le hs'.le]; ring
  · exact derivAff (lt_of_le_of_ne (not_lt.1 g4) h4.symm) (lt_add_one t) (q := 0) fun s hs hs' => by
      rw [X5 hs.le]; ring

lemma deriv_Y {t : ℝ} (ht : Good t) : deriv Y t = dY t := by
  obtain ⟨h1, h2, h3, h4⟩ := ht
  unfold dY
  split_ifs with g1
  · exact derivAff (sub_one_lt t) g1 (q := -1) fun s _ hs => by rw [Y1 hs.le]; ring
  · exact derivAff (lt_of_le_of_ne (not_lt.1 g1) h1.symm) (lt_add_one t) (q := 0) fun s hs hs' => by
      rw [Y2 hs.le]; ring

lemma deriv_Z {t : ℝ} (ht : Good t) : deriv Z t = dZ t := by
  obtain ⟨h1, h2, h3, h4⟩ := ht
  unfold dZ
  split_ifs with g1
  · exact derivAff (sub_one_lt t) g1 (q := 0) fun s _ hs => by rw [Z1 hs.le]; ring
  · exact derivAff (lt_of_le_of_ne (not_lt.1 g1) h4.symm) (lt_add_one t) (q := -4) fun s hs hs' => by
      rw [Z2 hs.le]; ring

/-! ### The signature as a product -/

noncomputable def gg (a b : ℝ) : Fin 3 → ℝ → ℝ :=
  ![fun t => if t ∈ Icc a b then dY t else 0, fun t => if t ∈ Icc a b then -dX t else 0,
    fun t => if t ∈ Icc a b then dZ t else 0]

lemma sig_eq (a b : ℝ) : alternatingSignature P a b = 1 / 6 * ∏ i, ∫ t, gg a b i t := by
  unfold alternatingSignature
  have hm : MeasurableSet {t : Fin 3 → ℝ | StrictMono t ∧ ∀ j, t j ∈ Icc a b} := by
    have : {t : Fin 3 → ℝ | StrictMono t ∧ ∀ j, t j ∈ Icc a b} =
        ({t | t 0 < t 1} ∩ {t | t 1 < t 2}) ∩ ⋂ j, {t | t j ∈ Icc a b} := by
      ext t
      simp [Fin.strictMono_iff_lt_succ, Fin.forall_fin_two]
    rw [this]
    exact ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (by fun_prop) (by fun_prop))).inter
      (MeasurableSet.iInter fun j => measurableSet_Icc.preimage (measurable_pi_apply j))
  rw [← integral_indicator hm, ← integral_fintype_prod_volume_eq_prod]
  have hgood : ∀ᵐ t : Fin 3 → ℝ, ∀ j, Good (t j) := by
    rw [ae_all_iff]; intro j
    have h (c : ℝ) : ∀ᵐ t : Fin 3 → ℝ, t j ≠ c := 
      Measure.ae_eval_ne (μ := fun _ : Fin 3 => (volume : Measure ℝ)) j c
    filter_upwards [h (1/5), h (2/5), h (3/5), h (4/5)] with t h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  congr 1
  · norm_num [Nat.factorial]
  refine integral_congr_ae ?_
  filter_upwards [hgood] with t ht
  have hdet : (Matrix.of fun i j : Fin 3 => deriv (fun s => P s i) (t j)).det
      = (Matrix.of fun i j : Fin 3 => (![dX (t j), dY (t j), dZ (t j)] : Fin 3 → ℝ) i).det := by
    congr 1
    ext i j
    fin_cases i
    · exact deriv_X (ht j)
    · exact deriv_Y (ht j)
    · exact deriv_Z (ht j)
  have hYX : ∀ u v : ℝ, u < v → dY v * dX u = 0 := by
    intro u v h; unfold dY dX; split_ifs <;> first | (exfalso; linarith) | norm_num
  have hXZ : ∀ u v : ℝ, u < v → dX v * dZ u = 0 := by
    intro u v h; unfold dZ dX; split_ifs <;> first | (exfalso; linarith) | norm_num
  rw [Fin.prod_univ_three]
  simp only [gg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  by_cases hD : t ∈ {t : Fin 3 → ℝ | StrictMono t ∧ ∀ j, t j ∈ Icc a b}
  · rw [indicator_of_mem hD, hdet, Matrix.det_fin_three]
    have h01 : t 0 < t 1 := hD.1 (by decide)
    have h12 : t 1 < t 2 := hD.1 (by decide)
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, if_pos (hD.2 _)]
    linear_combination (dZ (t 2)) * hYX _ _ h01 - dZ (t 1) * hYX _ _ (h01.trans h12)
      + dY (t 2) * hXZ _ _ h01 + dY (t 0) * hXZ _ _ h12 - dY (t 1) * hXZ _ _ (h01.trans h12)
  · rw [indicator_of_notMem hD]
    by_contra hne
    have hne' := Ne.symm hne
    rw [mul_ne_zero_iff, mul_ne_zero_iff] at hne'
    obtain ⟨⟨e0, e1⟩, e2⟩ := hne'
    have m0 : t 0 ∈ Icc a b := by by_contra h; exact e0 (if_neg h)
    have m1 : t 1 ∈ Icc a b := by by_contra h; exact e1 (if_neg h)
    have m2 : t 2 ∈ Icc a b := by by_contra h; exact e2 (if_neg h)
    rw [if_pos m0] at e0; rw [if_pos m1] at e1; rw [if_pos m2] at e2
    have k0 : t 0 < 1/5 := by by_contra h; exact e0 (if_neg h)
    have k2 : ¬ t 2 < 4/5 := by intro h; exact e2 (if_pos h)
    have k1 : ¬ t 1 < 1/5 := by intro h; apply e1; simp only [dX, if_pos h]; norm_num
    have k1' : t 1 < 4/5 := by
      by_contra h; apply e1; unfold dX
      rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), if_neg h]; norm_num
    refine hD ⟨?_, ?_⟩
    · rw [Fin.strictMono_iff_lt_succ, Fin.forall_fin_two]
      exact ⟨by simp; linarith, by simp; linarith⟩
    · intro j; fin_cases j; exacts [m0, m1, m2]

lemma int_ite (p q c : ℝ) (h : p ≤ q) :
    ∫ t, (Ico p q).indicator (fun _ => c) t = (q - p) * c := by
  rw [integral_indicator_const _ measurableSet_Ico]
  simp [h]

lemma int_ind (p q c : ℝ) : Integrable ((Ico p q).indicator (fun _ => c)) volume :=
  (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp))

lemma sig_main {a b : ℝ} (h0 : 0 ≤ a) (ha : a < 1/5) (hb : 4/5 < b) (h1 : b ≤ 1) :
    alternatingSignature P a b = 1 / 6 * ((1 - 5 * a) * (5 * b - 4)) := by
  rw [sig_eq, Fin.prod_univ_three]
  have e0 : ∫ t, gg a b 0 t = 1 - 5 * a := by
    have : gg a b 0 = (Ico a (1/5)).indicator (fun _ => (5:ℝ)) := by
      ext t
      simp only [gg, Matrix.cons_val_zero, dY, indicator_apply, mem_Icc, mem_Ico]
      split_ifs <;> first | rfl | (exfalso; grind)
    rw [this, int_ite _ _ _ ha.le]; ring
  have e2 : ∫ t, gg a b 2 t = 5 * b - 4 := by
    have : gg a b 2 =ᵐ[volume] (Ico (4/5) b).indicator (fun _ => (5:ℝ)) := by
      have hb' : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff]
      filter_upwards [hb'] with t ht
      simp only [gg, Matrix.cons_val, dZ, indicator_apply, mem_Icc, mem_Ico]
      split_ifs <;> first | rfl | (exfalso; grind)
    rw [integral_congr_ae this, int_ite _ _ _ hb.le]; ring
  have e1 : ∫ t, gg a b 1 t = 1 := by
    have : gg a b 1 = (Ico (1/5) (2/5)).indicator (fun _ => (5:ℝ)) +
        ((Ico (2/5) (3/5)).indicator (fun _ => (-5:ℝ)) + (Ico (3/5) (4/5)).indicator (fun _ => (5:ℝ))) := by
      ext t
      simp only [gg, Matrix.cons_val_one, Matrix.cons_val_zero, dX, Pi.add_apply, indicator_apply, mem_Icc, mem_Ico]
      split_ifs <;> first | (exfalso; grind) | norm_num
    rw [this, integral_add' (int_ind _ _ _) ((int_ind _ _ _).add (int_ind _ _ _)),
      integral_add' (int_ind _ _ _) (int_ind _ _ _), int_ite _ _ _ (by norm_num),
      int_ite _ _ _ (by norm_num), int_ite _ _ _ (by norm_num)]
    norm_num
  rw [e0, e1, e2]; ring

lemma sig_zero {a b : ℝ} (h : 1/5 ≤ a ∨ b ≤ 4/5) : alternatingSignature P a b = 0 := by
  rw [sig_eq, Fin.prod_univ_three]
  rcases h with h | h
  · have : ∫ t, gg a b 0 t = 0 := by
      have : gg a b 0 = 0 := by
        ext t
        simp only [gg, Matrix.cons_val_zero, dY, mem_Icc, Pi.zero_apply]
        split_ifs <;> first | rfl | (exfalso; grind)
      rw [this]; simp
    rw [this]; ring
  · have : ∫ t, gg a b 2 t = 0 := by
      have : gg a b 2 =ᵐ[volume] 0 := by
        have hb' : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff]
        filter_upwards [hb'] with t ht
        simp only [gg, Matrix.cons_val, dZ, mem_Icc, Pi.zero_apply]
        split_ifs <;> first | rfl | (exfalso; grind)
      rw [integral_congr_ae this]; simp
    rw [this]; ring

/-! ### Volume of the hull -/

lemma vol_plane (k : Fin 3) {S : Set (Fin 3 → ℝ)} (h : ∀ v ∈ S, v k = 0) :
    volume (convexHull ℝ S) = 0 := by
  have h1 : convexHull ℝ S ⊆ {v | v k = 0} := by
    refine convexHull_min h ?_
    intro u hu v hv p q _ _ _
    simp only [mem_ofPred_eq] at hu hv ⊢
    simp [hu, hv]
  refine measure_mono_null h1 ?_
  exact Measure.pi_hyperplane (fun _ : Fin 3 => (volume : Measure ℝ)) k 0

noncomputable def LL (l h : ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  Matrix.toLin' !![1, 1, 0; 0, -l, 0; 0, 0, h]

lemma LL_apply (l h : ℝ) (v : Fin 3 → ℝ) : LL l h v = ![v 0 + v 1, -l * v 1, h * v 2] := by
  ext i; fin_cases i <;> simp [LL, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma vol_main {a b : ℝ} (h0 : 0 ≤ a) (ha : a < 1/5) (hb : 4/5 < b) (h1 : b ≤ 1) :
    (volume (convexHull ℝ (P '' Icc a b))).toReal = 1 / 6 * ((1 - 5 * a) * (5 * b - 4)) := by
  have hl : 0 < 1 - 5 * a := by linarith
  have hh : 0 < 5 * b - 4 := by linarith
  have hset : convexHull ℝ (P '' Icc a b) = LL (1 - 5 * a) (5 * b - 4) '' Sn 3 1 := by
    have hconv : Convex ℝ (Sn 3 1) := by
      intro u hu v hv p q hp hq hpq
      refine ⟨fun i => ?_, ?_⟩
      · have := hu.1 i; have := hv.1 i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        have := hu.2; have := hv.2
        nlinarith
    apply Subset.antisymm
    · refine convexHull_min ?_ (hconv.linear_image _)
      rintro _ ⟨t, ht, rfl⟩
      rcases le_total t (1/5) with c1 | c1
      · refine ⟨![1 - (1 - 5 * t) / (1 - 5 * a), (1 - 5 * t) / (1 - 5 * a), 0], ⟨?_, ?_⟩, ?_⟩
        · have q1 : (1 - 5 * t) / (1 - 5 * a) ≤ 1 := by rw [div_le_one hl]; linarith [ht.1]
          have q2 : 0 ≤ (1 - 5 * t) / (1 - 5 * a) := div_nonneg (by linarith) hl.le
          intro i; fin_cases i
          · simpa using q1
          · simpa using q2
          · simp
        · simp [Fin.sum_univ_three]
        · rw [LL_apply]; unfold P
          rw [X1 c1, Y1 c1, Z1 (by linarith)]
          ext i; fin_cases i
          · simp
          · simp; field_simp; ring
          · simp
      rcases le_total t (4/5) with c2 | c2
      · refine ⟨![X t, 0, 0], ⟨?_, ?_⟩, ?_⟩
        · intro i; fin_cases i
          · simpa using (X_mem t).1
          · simp
          · simp
        · simpa [Fin.sum_univ_three] using (X_mem t).2
        · rw [LL_apply]; unfold P
          rw [Y2 c1, Z1 c2]
          ext i; fin_cases i <;> simp
      · refine ⟨![0, 0, (5 * t - 4) / (5 * b - 4)], ⟨?_, ?_⟩, ?_⟩
        · intro i; fin_cases i
          · simp
          · simp
          · simpa using div_nonneg (by linarith) hh.le
        · have : (5 * t - 4) / (5 * b - 4) ≤ 1 := by rw [div_le_one hh]; linarith [ht.2]
          simpa [Fin.sum_univ_three] using this
        · rw [LL_apply]; unfold P
          rw [Y2 c1, Z2 c2, X5 c2]
          ext i; fin_cases i
          · simp
          · simp
          · simp; field_simp
    · rintro _ ⟨v, hv, rfl⟩
      have hmem : ∀ t ∈ Icc a b, P t ∈ convexHull ℝ (P '' Icc a b) := fun t ht =>
        subset_convexHull ℝ _ ⟨t, ht, rfl⟩
      have hc := (convex_convexHull ℝ (P '' Icc a b)).sum_mem (t := Finset.univ)
        (w := ![1 - (v 0 + v 1 + v 2), v 0, v 1, v 2]) (z := ![P (4/5), P (1/5), P a, P b])
        (by
          intro i _
          have h2 := hv.2; rw [Fin.sum_univ_three] at h2
          fin_cases i
          · simp; linarith
          · simpa using hv.1 0
          · simpa using hv.1 1
          · simpa using hv.1 2)
        (by simp [Fin.sum_univ_four]; ring)
        (by
          intro i _
          fin_cases i
          · exact hmem _ ⟨by linarith, by linarith⟩
          · exact hmem _ ⟨by linarith, by linarith⟩
          · exact hmem _ ⟨by linarith, by linarith⟩
          · exact hmem _ ⟨by linarith, by linarith⟩)
      convert hc using 1
      rw [LL_apply, Fin.sum_univ_four]
      unfold P
      rw [X5 (t := 4/5) (by norm_num), Y2 (t := 4/5) (by norm_num), Z1 (t := 4/5) (by norm_num),
        X1 (t := 1/5) (by norm_num), Y2 (t := 1/5) (by norm_num), Z1 (t := 1/5) (by norm_num),
        X1 ha.le, Y1 ha.le, Z1 (t := a) (by linarith), X5 hb.le, Y2 (t := b) (by linarith), Z2 hb.le]
      ext i; fin_cases i
      · simp
      · simp; ring
      · simp; ring
  rw [hset, Measure.addHaar_image_linearMap, Sn_vol 3 1 zero_le_one]
  have hd : LinearMap.det (LL (1 - 5 * a) (5 * b - 4)) = -((1 - 5 * a) * (5 * b - 4)) := by
    rw [LL, LinearMap.det_toLin', Matrix.det_fin_three]; simp; ring
  rw [hd, abs_neg, abs_of_pos (mul_pos hl hh), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  norm_num [Nat.factorial]; ring

lemma cl_lip (u v : ℝ) : |cl u - cl v| ≤ |u - v| := by
  unfold cl
  refine (abs_max_sub_max_le_max 0 _ 0 _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  refine (abs_min_sub_min_le_max 1 _ 1 _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]

lemma P_lip : IsLipschitz P := by
  refine ⟨15, LipschitzOnWith.of_dist_le_mul fun s _ t _ => ?_⟩
  rw [dist_pi_le_iff (by positivity)]
  have hk : ∀ c : ℝ, |(5 * s - c) - (5 * t - c)| = 5 * |s - t| := by
    intro c; rw [show (5 * s - c) - (5 * t - c) = 5 * (s - t) by ring, abs_mul]; norm_num
  have hp := abs_nonneg (s - t)
  intro i
  rw [Real.dist_eq, Real.dist_eq]
  fin_cases i
  · have h1 := cl_lip (5 * s - 1) (5 * t - 1)
    have h2 := cl_lip (5 * s - 2) (5 * t - 2)
    have h3 := cl_lip (5 * s - 3) (5 * t - 3)
    rw [hk] at h1 h2 h3
    show |X s - X t| ≤ 15 * |s - t|
    unfold X
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  · show |Y s - Y t| ≤ 15 * |s - t|
    unfold Y
    refine (abs_min_sub_min_le_max 0 _ 0 _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), hk]; linarith
  · show |Z s - Z t| ≤ 15 * |s - t|
    unfold Z
    refine (abs_max_sub_max_le_max 0 _ 0 _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), hk]; linarith

end HullSig

open HullSig OMA.S_arxiv_2301_09405_c2 Set MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2301_09405_c2.main := by
  refine ⟨P, P_lip, ?_, ?_, ?_⟩
  · intro c r hc
    by_contra hcon
    push Not at hcon
    have h0 := hcon 0 ⟨by norm_num, by norm_num⟩
    have h1 := hcon (1/5) ⟨by norm_num, by norm_num⟩
    have h2 := hcon (4/5) ⟨by norm_num, by norm_num⟩
    have h3 := hcon 1 ⟨by norm_num, by norm_num⟩
    simp only [Fin.sum_univ_three, P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
    rw [X1 (by norm_num), Y1 (by norm_num), Z1 (by norm_num)] at h0
    rw [X1 (by norm_num), Y2 (by norm_num), Z1 (by norm_num)] at h1
    rw [X5 (by norm_num), Y2 (by norm_num), Z1 (by norm_num)] at h2
    rw [X5 (by norm_num), Y2 (by norm_num), Z2 (by norm_num)] at h3
    apply hc
    ext i; fin_cases i
    · show c 0 = 0; linarith
    · show c 1 = 0; linarith
    · show c 2 = 0; linarith
  · intro a b h0 hab h1
    by_cases h : 1/5 ≤ a ∨ b ≤ 4/5
    · rw [sig_zero h]
      rcases h with h | h
      · rw [vol_plane 1]; · simp
        rintro _ ⟨t, ht, rfl⟩
        exact Y2 (h.trans ht.1)
      · rw [vol_plane 2]; · simp
        rintro _ ⟨t, ht, rfl⟩
        exact Z1 (ht.2.trans h)
    · push Not at h
      rw [sig_main h0 h.1 h.2 h1, vol_main h0 h.1 h.2 h1]
  · intro hcyc
    let G : (Fin 4 → Fin 3 → ℝ) → ℝ := fun p =>
      (Matrix.of fun i j : Fin 4 => (Fin.cons 1 (p j) : Fin 4 → ℝ) i).det
    let τ : Fin 4 → ℝ := ![0, 2/5, 3/5, 1]
    have hGc : Continuous G := by
      refine Continuous.matrix_det ?_
      refine continuous_pi fun i => continuous_pi fun j => ?_
      refine Fin.cases ?_ (fun k => ?_) i
      · simp only [Matrix.of_apply, Fin.cons_zero]; exact continuous_const
      · simp only [Matrix.of_apply, Fin.cons_succ]; fun_prop
    have hneg : G (fun j => P (τ j)) < 0 := by
      have e0 : P 0 = ![1, -1, 0] := by
        unfold P; rw [X1 (by norm_num), Y1 (by norm_num), Z1 (by norm_num)]; norm_num
      have e1 : P (2/5) = ![0, 0, 0] := by
        unfold P; rw [X2 (by norm_num) (by norm_num), Y2 (by norm_num), Z1 (by norm_num)]; norm_num
      have e2 : P (3/5) = ![1, 0, 0] := by
        unfold P; rw [X3 (by norm_num) (by norm_num), Y2 (by norm_num), Z1 (by norm_num)]; norm_num
      have e3 : P 1 = ![0, 0, 1] := by
        unfold P; rw [X5 (by norm_num), Y2 (by norm_num), Z2 (by norm_num)]; norm_num
      have hM : (Matrix.of fun i j : Fin 4 => (Fin.cons 1 (P (τ j)) : Fin 4 → ℝ) i)
          = !![1, 1, 1, 1; 1, 0, 1, 0; -1, 0, 0, 0; 0, 0, 0, 1] := by
        have hj : ∀ j, P (τ j) = ![![1, -1, 0], ![0, 0, 0], ![1, 0, 0], ![0, 0, 1]] j := by
          intro j; fin_cases j; exacts [e0, e1, e2, e3]
        simp only [hj]
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      show (Matrix.of fun i j : Fin 4 => (Fin.cons 1 (P (τ j)) : Fin 4 → ℝ) i).det < 0
      rw [hM]
      simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_Iio.preimage hGc) _ hneg
    obtain ⟨y, hy, hd⟩ := hcyc ε hε
    have hτ : ∀ j, τ j ∈ Icc (0:ℝ) 1 := by
      intro j; fin_cases j <;> simp [τ] <;> norm_num
    have hτm : StrictMono τ := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i; fin_cases i <;> simp [τ] <;> norm_num
    have h1 := hy.2 τ hτm hτ
    have h2 : (fun j => y (τ j)) ∈ Metric.ball (fun j => P (τ j)) ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro j; rw [dist_comm]; exact hd _ (hτ j)
    exact absurd h1 (not_lt.2 (le_of_lt (hball h2)))
