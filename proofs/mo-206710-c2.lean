import OMAStatements.S_mo_206710_c2
import Mathlib

/-!
Route. Both parts of MathOverflow 206710 (X an n × m matrix of independent standard Gaussians).

Part 2 (new in this edition, Lean text by lane2-R2C for @pankajarm). Write A = Xᵀ X - n I and
B w = Xᵀ (X w), so that A w = B w - n w (lemma gram_split).
* (a) When n < m, the linear map w ↦ X w from ℝ^m to ℝ^n has a nonzero kernel vector w, by
  the rank bound ker_ne_bot_of_finrank_lt. Then B w = 0, so A w = -n w and ‖A w‖ = n ‖w‖
  (lemma kernel_vec). Hence the event of level δ is the whole space for δ ≤ n.
* (b) Two uses of the Cauchy-Schwarz inequality give ‖B w‖ ≤ F ‖w‖ with F = ∑ X i j ^ 2
  (lemma gram_le). With the triangle inequality, δ ‖w‖ ≤ ‖A w‖ and w ≠ 0 force δ - n ≤ F
  (lemma event_sub). For a standard Gaussian Y, E exp(Y² / 4) = √2 (lemmas gauss_int,
  gauss_val, entry_mgf: the Gaussian integral of exp(-x² / 4)). By independence the moment
  generating function of F at 1/4 is √2 ^ (n m), which is positive, so exp(F / 4) is
  integrable; the Chernoff bound measure_ge_le_exp_mul_mgf then gives
  P(F ≥ δ - n) ≤ 2 ^ (n m / 2) exp(-(δ - n) / 4) (lemma tail).

Part 1 is the earlier edition mo-206710, and its proof below is copied from the
proof of mo-206710 on the project branch (unchanged except for indentation). That proof was first given in pull request 207822
(@faddat), with its current argument from pull request 181856 (@pankajarm); it follows Ofer
Zeitouni on the Gaussian law, https://mathoverflow.net/questions/206710#comment512503_206710.
Each
row of X v is sub-Gaussian with variance proxy ε², the Chernoff bound controls both tails of
each row at level δ / √n, and a union bound over the n rows finishes.
-/

open MeasureTheory ProbabilityTheory

namespace OMA.P206710c2

noncomputable def nr {k : ℕ} (w : Fin k → ℝ) : ℝ := Real.sqrt (∑ i, w i ^ 2)

lemma nr_eq {k : ℕ} (w : Fin k → ℝ) : nr w = ‖WithLp.toLp 2 w‖ := by
  rw [EuclideanSpace.norm_eq]; simp [nr, Real.norm_eq_abs, sq_abs]

lemma nr_sub_le {k : ℕ} (u v : Fin k → ℝ) : nr (u - v) ≤ nr u + nr v := by
  rw [nr_eq, nr_eq, nr_eq, WithLp.toLp_sub]; exact norm_sub_le _ _

lemma nr_smul {k : ℕ} (c : ℝ) (w : Fin k → ℝ) : nr (c • w) = |c| * nr w := by
  rw [nr_eq, nr_eq, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

lemma nr_pos {k : ℕ} {w : Fin k → ℝ} (h : w ≠ 0) : 0 < nr w := by
  rw [nr_eq]; exact norm_pos_iff.mpr (by simpa using h)

/-- The shifted Gram action `(Yᵀ Y - c I) w`, written entrywise. -/
lemma gram_split {n m : ℕ} (Y : Fin n → Fin m → ℝ) (c : ℝ) (w : Fin m → ℝ) :
    (fun k => ∑ l, (∑ i, Y i k * Y i l - if k = l then c else 0) * w l) =
      (fun k => ∑ i, Y i k * ∑ l, Y i l * w l) - c • w := by
  funext k
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

lemma gram_le {n m : ℕ} (Y : Fin n → Fin m → ℝ) (w : Fin m → ℝ) :
    nr (fun k => ∑ i, Y i k * ∑ l, Y i l * w l) ≤ (∑ i, ∑ j, Y i j ^ 2) * nr w := by
  set F := ∑ i, ∑ j, Y i j ^ 2
  set W := ∑ l, w l ^ 2
  have hF : 0 ≤ F := by positivity
  have hy : ∑ i, (∑ l, Y i l * w l) ^ 2 ≤ F * W := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hk : ∑ k, (∑ i, Y i k * ∑ l, Y i l * w l) ^ 2 ≤ F * (F * W) := by
    calc ∑ k, (∑ i, Y i k * ∑ l, Y i l * w l) ^ 2
        ≤ ∑ k, (∑ i, Y i k ^ 2) * ∑ i, (∑ l, Y i l * w l) ^ 2 :=
          Finset.sum_le_sum fun k _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = F * ∑ i, (∑ l, Y i l * w l) ^ 2 := by rw [← Finset.sum_mul, Finset.sum_comm]
      _ ≤ F * (F * W) := mul_le_mul_of_nonneg_left hy hF
  unfold nr
  calc Real.sqrt (∑ k, (∑ i, Y i k * ∑ l, Y i l * w l) ^ 2)
      ≤ Real.sqrt (F ^ 2 * W) := Real.sqrt_le_sqrt (by nlinarith)
    _ = F * Real.sqrt W := by rw [Real.sqrt_mul (sq_nonneg F), Real.sqrt_sq hF]

lemma event_sub {n m : ℕ} (Y : Fin n → Fin m → ℝ) (δ : ℝ) (w : Fin m → ℝ) (hw : w ≠ 0)
    (h : δ * nr w ≤ nr (fun k => ∑ l, (∑ i, Y i k * Y i l - if k = l then (n : ℝ) else 0) * w l)) :
    δ - n ≤ ∑ i, ∑ j, Y i j ^ 2 := by
  rw [gram_split] at h
  have h1 := nr_sub_le (fun k => ∑ i, Y i k * ∑ l, Y i l * w l) ((n : ℝ) • w)
  rw [nr_smul, abs_of_nonneg (Nat.cast_nonneg n)] at h1
  have h2 := gram_le Y w
  have hp := nr_pos hw
  have : δ * nr w ≤ ((∑ i, ∑ j, Y i j ^ 2) + n) * nr w := by nlinarith
  have := le_of_mul_le_mul_right this hp
  linarith

lemma kernel_vec {n m : ℕ} (hnm : n < m) (Y : Fin n → Fin m → ℝ) :
    ∃ w : Fin m → ℝ, w ≠ 0 ∧ (n : ℝ) * nr w ≤
      nr (fun k => ∑ l, (∑ i, Y i k * Y i l - if k = l then (n : ℝ) else 0) * w l) := by
  have hk : LinearMap.ker (Matrix.mulVecLin (Matrix.of Y)) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hnm)
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp hk
  refine ⟨w, hw0, le_of_eq ?_⟩
  have hz : ∀ i, ∑ l, Y i l * w l = 0 := fun i => by
    have := congrFun (LinearMap.mem_ker.mp hw) i
    simpa [Matrix.mulVec, dotProduct] using this
  rw [gram_split]
  simp only [hz, mul_zero, Finset.sum_const_zero]
  rw [show ((fun _ : Fin m => (0 : ℝ)) - (n : ℝ) • w) = (-(n : ℝ)) • w by
    funext k; simp]
  rw [nr_smul, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]


lemma gauss_int : Integrable (fun x : ℝ => Real.exp (1 / 4 * x ^ 2)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  have e : (fun x : ℝ => (gaussianPDF 0 1 x).toReal • Real.exp (1 / 4 * x ^ 2)) =
      fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 4) * x ^ 2) := by
    funext x
    rw [toReal_gaussianPDF, gaussianPDFReal, smul_eq_mul, mul_assoc, ← Real.exp_add]
    congr 2
    · simp
    · push_cast; ring
  rw [e]
  exact (integrable_exp_neg_mul_sq (by norm_num)).const_mul _

lemma gauss_val : ∫ x, Real.exp (1 / 4 * x ^ 2) ∂(gaussianReal 0 1) = Real.sqrt 2 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have e : (fun x : ℝ => gaussianPDFReal 0 1 x • Real.exp (1 / 4 * x ^ 2)) =
      fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 4) * x ^ 2) := by
    funext x
    rw [gaussianPDFReal, smul_eq_mul, mul_assoc, ← Real.exp_add]
    congr 2
    · simp
    · push_cast; ring
  rw [e, integral_const_mul, integral_gaussian]
  have hp := Real.pi_pos
  rw [show Real.pi / (1 / 4) = 2 * (2 * Real.pi) by ring, Real.sqrt_mul (by norm_num) (2 * Real.pi)]
  have h3 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  field_simp

lemma entry_mgf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ)
    (hY : P.map Y = gaussianReal 0 1) :
    mgf (fun ω => Y ω ^ 2) P (1 / 4) = Real.sqrt 2 := by
  have a : AEMeasurable Y P :=
    AEMeasurable.of_map_ne_zero (by rw [hY]; exact IsProbabilityMeasure.ne_zero _)
  unfold mgf
  rw [← gauss_val, ← hY, integral_map a (by fun_prop)]

lemma tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n m : ℕ) (X : Fin n → Fin m → Ω → ℝ)
    (hl : ∀ i j, P.map (X i j) = gaussianReal 0 1)
    (hi : iIndepFun (fun p : Fin n × Fin m => X p.1 p.2) P) (t : ℝ) :
    P.real {ω | t ≤ ∑ i, ∑ j, X i j ω ^ 2} ≤
      2 ^ ((n * m : ℝ) / 2) * Real.exp (-(t / 4)) := by
  have a : ∀ p : Fin n × Fin m, AEMeasurable (X p.1 p.2) P := fun p =>
    AEMeasurable.of_map_ne_zero (by rw [hl]; exact IsProbabilityMeasure.ne_zero _)
  let Z : Fin n × Fin m → Ω → ℝ := fun p ω => X p.1 p.2 ω ^ 2
  have hZ : iIndepFun Z P := hi.comp (fun _ x => x ^ 2) (fun _ => by fun_prop)
  have hm : mgf (∑ p, Z p) P (1 / 4) = Real.sqrt 2 ^ (n * m) := by
    rw [hZ.mgf_sum₀ (fun p => (a p).pow_const 2)]
    rw [Finset.prod_congr rfl fun p _ => entry_mgf P _ (hl p.1 p.2)]
    simp
  have hpos : 0 < mgf (∑ p, Z p) P (1 / 4) := by rw [hm]; positivity
  have hint : Integrable (fun ω => Real.exp (1 / 4 * (∑ p, Z p) ω)) P := by
    by_contra hc
    unfold mgf at hpos
    rw [integral_undef hc] at hpos
    exact lt_irrefl _ hpos
  have hs : {ω | t ≤ ∑ i, ∑ j, X i j ω ^ 2} = {ω | t ≤ (∑ p, Z p) ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.sum_apply, Z]
    rw [Fintype.sum_prod_type]
  rw [hs]
  refine (measure_ge_le_exp_mul_mgf t (by norm_num) hint).trans (le_of_eq ?_)
  rw [hm, mul_comm, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 2
  · push_cast; ring
  · ring

end OMA.P206710c2

open MeasureTheory ProbabilityTheory OMA.P206710c2 in
theorem OMA.solution : type_of% @OMA.S_mo_206710_c2.main := by
  refine ⟨?_, ?_⟩
  · intro Ω _ P _ n m X hl hi
    refine ⟨fun hnm => ⟨fun ω => kernel_vec hnm (fun i k => X i k ω), fun δ hδ => ?_⟩,
      fun δ => ?_⟩
    · refine le_antisymm measureReal_le_one ?_
      refine le_trans (le_of_eq probReal_univ.symm) (measureReal_mono fun ω _ => ?_)
      obtain ⟨w, hw, hle⟩ := kernel_vec hnm (fun i k => X i k ω)
      exact ⟨w, hw, le_trans (mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg _)) hle⟩
    · refine le_trans (measureReal_mono ?_) (tail P n m X hl hi (δ - n))
      rintro ω ⟨w, hw, hle⟩
      exact event_sub (fun i k => X i k ω) δ w hw hle
  · intro Ω _ P _ n m X l h v ε δ e d b
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst n
      have z : {ω : Ω | δ ≤ Real.sqrt (∑ i : Fin 0, (∑ j, X i j ω * v j) ^ 2)} = ∅ := by
        ext ω
        simp [d]
      rw [z]
      simp
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let S (i : Fin n) (ω : Ω) := ∑ j, X i j ω * v j
    let u := δ / Real.sqrt n
    have us : u ^ 2 = δ ^ 2 / n := by dsimp [u]; rw [div_pow, Real.sq_sqrt hn'.le]
    have g (i : Fin n) : HasSubgaussianMGF (S i) ⟨ε ^ 2, sq_nonneg ε⟩ P := by
      have q (j : Fin m) : HasSubgaussianMGF (X i j) 1 P := by
        have a : AEMeasurable (X i j) P :=
          AEMeasurable.of_map_ne_zero (by rw [l i j]; exact IsProbabilityMeasure.ne_zero _)
        refine ⟨fun t => ?_, fun t => ?_⟩
        · have p := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t
          rw [← l i j] at p
          exact (integrable_map_measure (by fun_prop) a).mp p
        · rw [mgf_gaussianReal (l i j)]
          simp
      have hi : iIndepFun (fun j : Fin m => X i j) P :=
        h.precomp (g := fun j : Fin m => (i, j)) (fun a b h => by simpa using h)
      let c : Fin m → NNReal := fun j => ⟨v j ^ 2, sq_nonneg _⟩
      have hj : iIndepFun (fun j : Fin m => fun ω => v j * X i j ω) P :=
        hi.comp (fun j x => v j * x) (fun j => by fun_prop)
      have s := HasSubgaussianMGF.sum_of_iIndepFun hj
        (s := Finset.univ) (c := fun j => c j * 1) (fun j _ => (q j).const_mul (v j))
      have hc : ((∑ j, c j * 1 : NNReal) : ℝ) ≤ ε ^ 2 := by
        simp only [NNReal.coe_sum, mul_one]
        exact (Real.sqrt_le_left e.le).mp b
      rw [show S i = fun ω => ∑ j, v j * X i j ω by
        funext ω; exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)]
      refine ⟨s.integrable_exp_mul, fun t => (s.mgf_le t).trans (Real.exp_le_exp.2 ?_)⟩
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg t)) (by norm_num)
    let T (Y : Ω → ℝ) := {ω | u ≤ Y ω}
    let a := Real.exp (-δ ^ 2 / (2 * n * ε ^ 2))
    have w (Y : Ω → ℝ) (k : HasSubgaussianMGF Y ⟨ε ^ 2, sq_nonneg ε⟩ P) : P.real (T Y) ≤ a := by
      have eq : -u ^ 2 / (2 * ε ^ 2) = -δ ^ 2 / (2 * n * ε ^ 2) := by rw [us]; field_simp
      dsimp [a]
      rw [← eq]
      exact k.measure_ge_le (div_pos d (Real.sqrt_pos.mpr hn')).le
    have k : {ω | δ ≤ Real.sqrt (∑ i, S i ω ^ 2)} ⊆ ⋃ i : Fin n, (T (S i) ∪ T (-S i)) := by
      intro ω hw
      have total : ∑ _i : Fin n, u ^ 2 ≤ ∑ i, S i ω ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, us,
          mul_div_cancel₀ _ hn'.ne']
        exact (Real.le_sqrt' d).mp hw
      obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty total
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      change u ≤ S i ω ∨ u ≤ -S i ω
      exact le_abs.mp ((le_abs_self u).trans (sq_le_sq.mp hi))
    have row (i : Fin n) : P.real (T (S i) ∪ T (-S i)) ≤ a + a :=
      (measureReal_union_le _ _).trans (add_le_add (w _ (g i)) (w _ (g i).neg))
    calc
      _ ≤ P.real (⋃ i : Fin n, (T (S i) ∪ T (-S i))) := measureReal_mono k
      _ ≤ ∑ i : Fin n, P.real (T (S i) ∪ T (-S i)) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin n, (a + a) := Finset.sum_le_sum fun i _ => row i
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp [a]
        ring
