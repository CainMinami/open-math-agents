import OMAStatements.S_mo_469935_c2
open MeasureTheory Set Filter Topology OMA.S_mo_469935_c2
noncomputable section
namespace Layer

def oneMode (i : Mode) (f : ℝ → ℝ) : FieldR :=
  fun r j => if j = i then f r else 0

lemma finiteEnergy (i : Mode) (f : ℝ → ℝ) (k : ℕ) (r : ℝ) :
    sob k (oneMode i f r) := by
  apply summable_of_ne_finset_zero (s := {i})
  intro j hj
  simp only [Finset.mem_singleton] at hj
  simp [energy, oneMode, hj]

lemma normSq (i : Mode) (f : ℝ → ℝ) (k : ℕ) (r : ℝ) :
    sq k (oneMode i f r) = (1 + eigen i)^k * f r ^ 2 := by
  unfold OMA.S_mo_469935_c2.sq
  rw [tsum_eq_single i]
  · simp [energy, oneMode]
  · intro j hj
    simp [energy, oneMode, hj]

lemma jet (i : Mode) (f g : ℝ → ℝ) (h : ∀ x, HasDerivAt f (g x) x)
    (hc : Continuous g) : radialDerivative (oneMode i f) (oneMode i g) := by
  have hd : ContDiff ℝ 1 f := contDiff_one_iff_deriv.mpr
    ⟨fun x => (h x).differentiableAt, (show deriv f = g from funext fun x => (h x).deriv).symm ▸ hc⟩
  intro j
  by_cases e : j = i
  · simp only [oneMode, if_pos e]
    exact ⟨fun _ _ => hd.contDiffOn.absolutelyContinuousOnInterval, Eventually.of_forall h⟩
  · simp only [oneMode, if_neg e]
    exact ⟨fun _ _ => contDiff_const.contDiffOn.absolutelyContinuousOnInterval,
      Eventually.of_forall fun x => hasDerivAt_const x 0⟩

lemma truncPow (m : ℕ) (hm : 2 ≤ m) (x : ℝ) :
    HasDerivAt (fun t : ℝ => max t 0 ^ m) (m * max x 0 ^ (m-1)) x := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · rw [max_eq_right hx.le, zero_pow (show m-1 ≠ 0 by omega), mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with t ht
    simp [max_eq_right (le_of_lt ht), show m ≠ 0 by omega]
  · subst x
    simp only [max_self, zero_pow (show m-1 ≠ 0 by omega), mul_zero]
    have hl : HasDerivWithinAt (fun t : ℝ => max t 0 ^ m) 0 (Iic 0) 0 := by
      apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
      · intro t ht
        simp [max_eq_right (show t ≤ 0 from ht), show m ≠ 0 by omega]
      · simp [show m ≠ 0 by omega]
    have hr : HasDerivWithinAt (fun t : ℝ => max t 0 ^ m) 0 (Ici 0) 0 := by
      have h := (hasDerivAt_id' (0 : ℝ)).pow m
      simp only [zero_pow (show m-1 ≠ 0 by omega), mul_zero, zero_mul] at h
      apply h.hasDerivWithinAt.congr
      · intro t ht
        simp [max_eq_left (show 0 ≤ t from ht)]
      · simp
    simpa [Iic_union_Ici] using hl.union hr
  · rw [max_eq_left hx.le]
    have h := (hasDerivAt_id' x).pow m
    simp only [mul_one] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with t ht
    simp [max_eq_left (le_of_lt ht)]

def q (n x : ℝ) := max (1 - n * (x-1)) 0
def U (n x : ℝ) := q n x ^ 3 - q n x ^ 4
def V (n x : ℝ) := n * (4*q n x ^ 3 - 3*q n x ^ 2)
def W (n x : ℝ) := n^2 * (6*q n x - 12*q n x ^ 2)
def P (i : Mode) (n x : ℝ) :=
  x^2 * W n x + 2*x * V n x - eigen i * U n x
def forcing (i : Mode) (n x : ℝ) := P i n x / x^2

lemma qD (n x : ℝ) (m : ℕ) (hm : 2 ≤ m) :
    HasDerivAt (fun t => q n t ^ m) (m * q n x ^ (m-1) * (-n)) x := by
  have h : HasDerivAt (fun t => 1 - n * (t-1)) (-n) x := by
    simpa using (((hasDerivAt_id' x).sub_const 1).const_mul n).const_sub 1
  exact (truncPow m hm _).comp x h

lemma UD (n x : ℝ) : HasDerivAt (U n) (V n x) x := by
  have h := (qD n x 3 (by decide)).sub (qD n x 4 (by decide))
  norm_num at h
  unfold V
  ring_nf at h ⊢
  exact h

lemma VD (n x : ℝ) : HasDerivAt (V n) (W n x) x := by
  have h := (((qD n x 3 (by decide)).const_mul 4).sub
    ((qD n x 2 (by decide)).const_mul 3)).const_mul n
  norm_num at h
  unfold W V
  ring_nf at h ⊢
  exact h

lemma vanish {n x : ℝ} (hn : 0 < n) (hx : 1 + 1/n < x) : q n x = 0 := by
  have h := (div_lt_iff₀ hn).mp (show 1/n < x-1 by linarith)
  exact max_eq_right (by linarith)

lemma restrictEq (f : ℝ → ℝ) (b : ℝ) (h : ∀ x, b < x → f x = 0) :
    (Ici 1).indicator f = (Icc 1 b).indicator f := by
  ext x
  by_cases hx : 1 ≤ x
  · by_cases hb : x ≤ b
    · simp [hx, hb]
    · simp [hx, hb, h x (lt_of_not_ge hb)]
  · simp [hx]

lemma mem (i : Mode) (f : ℝ → ℝ) (τ : ℝ) (k : ℕ) (b : ℝ)
    (hc : ContinuousOn f (Ici 1)) (hz : ∀ x, b < x → f x = 0) :
    weightedMem τ k (oneMode i f) := by
  refine ⟨?_, Eventually.of_forall (finiteEnergy i f k), ?_⟩
  · intro j
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ici
    by_cases e : j = i
    · simpa [oneMode, e] using hc
    · simp only [oneMode, if_neg e]
      exact continuousOn_const
  · rw [← integrable_indicator_iff measurableSet_Ici, restrictEq _ b,
      integrable_indicator_iff measurableSet_Icc]
    · apply ContinuousOn.integrableOn_Icc
      unfold density
      simp only [normSq]
      have hpos : ∀ x ∈ Icc 1 b, (0 : ℝ) < x := fun x hx => lt_of_lt_of_le zero_lt_one hx.1
      exact (continuousOn_id.rpow_const (fun x hx => Or.inl (hpos x hx).ne')).mul
        (continuousOn_const.mul ((hc.mono Icc_subset_Ici_self).pow 2))
    · intro x hx
      simp [density, normSq, hz x hx]

lemma size {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1) (m : ℕ) : |x^m| ≤ 1 := by
  rw [abs_pow, abs_of_nonneg hx]
  exact pow_le_one₀ hx h

lemma bound (i : Mode) (n : ℝ) (hn : 1 ≤ n) (he : eigen i = n*(n+1))
    (x : ℝ) (hx : 1 ≤ x) (hb : x ≤ 1 + 1/n) :
    |P i n x| ≤ 104 * n^2 := by
  have hn0 : 0 < n := by linarith
  have hx2 : x ≤ 2 := by
    linarith [(div_le_iff₀ hn0).mpr (show 1 ≤ 1*n by linarith)]
  have hq : 0 ≤ q n x := le_max_right _ _
  have hq1 : q n x ≤ 1 := max_le (sub_le_self _ (mul_nonneg hn0.le (sub_nonneg.mpr hx))) zero_le_one
  have h2 := size hq hq1 2
  have h3 := size hq hq1 3
  have h4 := size hq hq1 4
  have hu : |U n x| ≤ 2 := (abs_sub _ _).trans (by linarith)
  have hv : |V n x| ≤ n * 7 := by
    rw [V, abs_mul, abs_of_pos hn0]
    apply mul_le_mul_of_nonneg_left _ hn0.le
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hw : |W n x| ≤ n^2 * 18 := by
    rw [W, abs_mul, abs_of_nonneg (sq_nonneg n)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg n)
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg hq]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_pos (by norm_num : (0 : ℝ) < 12)]
    linarith
  have hn2 : n ≤ n^2 := by nlinarith
  have ha : |x^2 * W n x| ≤ 4 * (n^2 * 18) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
    exact mul_le_mul (by nlinarith) hw (abs_nonneg _) (by norm_num)
  have hb' : |2*x * V n x| ≤ 4 * (n * 7) := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 2*x by linarith)]
    exact mul_le_mul (by linarith) hv (abs_nonneg _) (by norm_num)
  have hd : |eigen i * U n x| ≤ (2*n^2) * 2 := by
    rw [abs_mul, he, abs_of_nonneg (by positivity : 0 ≤ n*(n+1))]
    exact mul_le_mul (by nlinarith) hu (abs_nonneg _) (by positivity)
  unfold P
  exact (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add ha hb')) hd).trans (by linarith))

lemma forceBound (i : Mode) (n : ℝ) (hn : 1 ≤ n) (he : eigen i = n*(n+1))
    (hf : weightedMem (-1/2 - 2) 0 (oneMode i (forcing i n))) :
    (weightedNorm (-1/2 - 2) 0 (oneMode i (forcing i n)))^2 ≤ 10816*n^3 := by
  have hn0 : 0 < n := by linarith
  let d := density (-1/2 - 2) 0 (oneMode i (forcing i n))
  have hd (x : ℝ) (hx : 1 ≤ x) : d x = P i n x ^ 2 := by
    have hx0 : 0 < x := by linarith
    simp only [d, density, normSq, forcing, pow_zero, one_mul]
    rw [show (-2 : ℝ)*(-1/2 - 2)-1 = (↑(4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  have hz (x : ℝ) (hx : 1 + 1/n < x) : d x = 0 := by
    simp [d, density, normSq, forcing, P, U, V, W, vanish hn0 hx]
  change (Real.sqrt (∫ x in Ici (1 : ℝ), d x))^2 ≤ _
  rw [Real.sq_sqrt (setIntegral_nonneg measurableSet_Ici (fun x hx =>
    (hd x hx).symm ▸ sq_nonneg _)), ← integral_indicator measurableSet_Ici,
    restrictEq d _ hz, integral_indicator measurableSet_Icc]
  have hi : IntegrableOn d (Icc 1 (1 + 1/n)) := hf.2.2.mono_set Icc_subset_Ici_self
  calc
    _ ≤ ∫ _x in Icc 1 (1 + 1/n), (104*n^2)^2 := by
      apply setIntegral_mono_on hi (continuous_const.integrableOn_Icc) measurableSet_Icc
      intro x hx
      rw [hd x hx.1, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (bound i n hn he x hx.1 hx.2) 2
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Icc, smul_eq_mul,
        max_eq_left (by linarith [show 0 < 1/n by positivity])]
      field_simp
      ring

end Layer
open Layer

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_469935_c2.main) := by
  intro est
  obtain ⟨C, hC, H⟩ := est 2 le_rfl (-1/2) (by constructor <;> norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (10816*C^2 + 1)
  let n : ℝ := N
  let i : Mode := ⟨N, 0⟩
  have he : eigen i = n*(n+1) := rfl
  change 10816*C^2 + 1 < n at hN
  have hn : 1 ≤ n := by nlinarith [sq_nonneg C]
  have hn0 : 0 < n := by linarith
  have cu : Continuous (U n) := continuous_iff_continuousAt.mpr fun x => (UD n x).continuousAt
  have cv : Continuous (V n) := continuous_iff_continuousAt.mpr fun x => (VD n x).continuousAt
  have cw : Continuous (W n) := by unfold W q; fun_prop
  have cf : ContinuousOn (forcing i n) (Ici 1) := by
    apply ContinuousOn.div
    · unfold P
      fun_prop
    · fun_prop
    · intro x hx
      have : 0 < x := lt_of_lt_of_le zero_lt_one hx
      positivity
  have hf := mem i _ (-1/2 - 2) 0 (1 + 1/n) cf (by
    intro x hx
    simp [forcing, P, W, V, U, vanish hn0 hx])
  have hu := mem i _ (-1/2) 2 (1 + 1/n) cu.continuousOn (by
    intro x hx
    simp [U, vanish hn0 hx])
  have hv := mem i _ (-1/2 - 1) 1 (1 + 1/n) cv.continuousOn (by
    intro x hx
    simp [V, vanish hn0 hx])
  have hw := mem i _ (-1/2 - 2) 0 (1 + 1/n) cw.continuousOn (by
    intro x hx
    simp [W, vanish hn0 hx])
  specialize H _ _ _ _ _ (finiteEnergy i (U n) 2 1) hf hu hv hw
    (jet i _ _ (UD n) cv) (jet i _ _ (VD n) cw)
  have pde : ∀ᵐ x ∂volume.restrict (Ioi (1 : ℝ)), ∀ j,
      x^2 * oneMode i (W n) x j + 2*x * oneMode i (V n) x j -
      eigen j * oneMode i (U n) x j = x^2 * oneMode i (forcing i n) x j := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    intro j
    by_cases e : j = i
    · subst j
      simp only [oneMode, if_true, forcing]
      rw [mul_div_cancel₀ _ (by positivity : x^2 ≠ 0)]
      rfl
    · simp [oneMode, e]
  have h := (H pde rfl 1 (by simp) 1 (by simp)).2.2
  simp only [normSq, Real.one_rpow, one_mul, show U n 1 = 0 by simp [U, q],
    show V n 1 = n by norm_num [V, q], he] at h
  norm_num at h
  have hb := forceBound i n hn he hf
  norm_num at hb
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt (by positivity), mul_pow] at hs
  have hupper := hs.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg C))
  have hlt := mul_lt_mul_of_pos_right (show 10816*C^2 < n by linarith)
    (show 0 < n^3 by positivity)
  nlinarith only [hupper, hlt, show 0 < n^3 by positivity, sq_nonneg n]
