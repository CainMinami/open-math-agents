import OMAStatements.S_mo_201438_c2

open MeasureTheory ProbabilityTheory Matrix Filter
open OMA.S_mo_201438_c2

namespace ProjectionMoments
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {n p : ℕ} {P : Ω → Mat n}

def e (i : Fin n) : Fin n → ℝ := Pi.single i 1

@[simp] lemma coord (A : Mat n) (i j : Fin n) :
    e i ⬝ᵥ (A *ᵥ e j) = A i j := by
  unfold e
  rw [mulVec_single_one, single_dotProduct, one_mul]
  rfl

@[simp] lemma gram (i j : Fin n) : e i ⬝ᵥ e j = if i = j then 1 else 0 := by
  simp [e, Pi.single_apply, eq_comm]

lemma two (h : UniformProjection μ P p) (a b c d : Fin n → ℝ)
    (haa : a ⬝ᵥ a = c ⬝ᵥ c) (hab : a ⬝ᵥ b = c ⬝ᵥ d) (hbb : b ⬝ᵥ b = d ⬝ᵥ d) :
    IdentDistrib (fun ω => a ⬝ᵥ (P ω *ᵥ b)) (fun ω => c ⬝ᵥ (P ω *ᵥ d)) μ μ := by
  have hba : b ⬝ᵥ a = d ⬝ᵥ c := by rw [dotProduct_comm b, hab, dotProduct_comm]
  have he := h.invariant 2 ![a,b] ![c,d] (by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [haa, hab, hba, hbb])
  exact he.comp (u := fun x => x 0 1) (by fun_prop)

lemma diagLaw (h : UniformProjection μ P p) (i j : Fin n) :
    IdentDistrib (fun ω => P ω i i) (fun ω => P ω j j) μ μ := by
  simpa only [coord] using two h (e i) (e i) (e j) (e j) (by simp) (by simp) (by simp)

lemma offLaw (h : UniformProjection μ P p) {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) :
    IdentDistrib (fun ω => P ω i j) (fun ω => P ω k l) μ μ := by
  simpa only [coord] using two h (e i) (e j) (e k) (e l) (by simp)
    (by simp [hij, hkl]) (by simp)

lemma offMean (h : UniformProjection μ P p) {i j : Fin n} (hij : i ≠ j) :
    (∫ ω, P ω i j ∂μ) = 0 := by
  have hd := two h (e i) (e j) (-e i) (e j) (by simp [neg_dotProduct, dotProduct_neg])
    (by simp [neg_dotProduct, hij]) rfl
  have hh := hd.integral_eq
  simp only [neg_dotProduct, coord, integral_neg] at hh
  linarith

lemma symmetry {A : Mat n} (h : Aᵀ = A) (i j : Fin n) : A j i = A i j :=
  congrArg (fun B : Mat n => B i j) h

lemma rowsq {A : Mat n} (hs : Aᵀ = A) (hi : A * A = A) (i : Fin n) :
    ∑ j, (A i j) ^ 2 = A i i := by
  calc
    _ = (A * A) i i := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [symmetry hs i j, sq]
    _ = _ := by rw [hi]

lemma traceRank {A : Mat n} (hi : A * A = A) (hr : A.rank = p) :
    ∑ i, A i i = (p : ℝ) := by
  have ht : IsIdempotentElem A.toLin' := by
    change A.toLin'.comp A.toLin' = A.toLin'
    rw [← Matrix.toLin'_mul, hi]
  have hh := ((LinearMap.isProj_range_iff_isIdempotentElem A.toLin').2 ht).trace
  rw [Matrix.trace_toLin'_eq] at hh
  rw [← hr]
  exact hh

lemma bound (h : UniformProjection μ P p) (i j : Fin n) :
    ∀ᵐ ω ∂μ, |P ω i j| ≤ 1 := by
  filter_upwards [h.support] with ω hw
  have le (k : Fin n) : P ω i k ^ 2 ≤ P ω i i :=
    (Finset.single_le_sum (f := fun l => P ω i l ^ 2)
      (fun l _ => sq_nonneg _) (Finset.mem_univ k)).trans_eq (rowsq hw.1 hw.2.1 i)
  have hd : P ω i i ≤ 1 := by nlinarith [le i]
  rw [abs_le]
  constructor <;> nlinarith [le j]

variable [IsProbabilityMeasure μ]

lemma intEntry (h : UniformProjection μ P p) (i j : Fin n) :
    Integrable (fun ω => P ω i j) μ := by
  apply (integrable_const (μ := μ) (1 : ℝ)).mono' (h.meas i j).aestronglyMeasurable
  simpa only [Real.norm_eq_abs] using bound h i j

lemma intProd (h : UniformProjection μ P p) (i j k l : Fin n) :
    Integrable (fun ω => P ω i j * P ω k l) μ := by
  apply (integrable_const (μ := μ) (1 : ℝ)).mono'
    ((h.meas i j).mul (h.meas k l)).aestronglyMeasurable
  filter_upwards [bound h i j, bound h k l] with ω hu hv
  rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
  exact mul_le_one₀ hu (abs_nonneg _) hv

lemma intSq (h : UniformProjection μ P p) (i j : Fin n) :
    Integrable (fun ω => P ω i j ^ 2) μ := by
  simpa only [sq] using intProd h i j i j

omit [IsProbabilityMeasure μ] in
lemma rotation (h : UniformProjection μ P p) {i j : Fin n} (hij : i ≠ j) :
    (∫ ω, (P ω i i - P ω j j) ^ 2 ∂μ) = 4 * ∫ ω, P ω i j ^ 2 ∂μ := by
  have hr : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hd := two h (e i + e j) (e i - e j) (Real.sqrt 2 • e i) (Real.sqrt 2 • e j)
    (by simp [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      hij, hij.symm, hr]; norm_num)
    (by simp [add_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, hij, hij.symm])
    (by simp [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      hij, hij.symm, hr]; norm_num)
  refine Eq.trans ?_ (Eq.trans hd.sq.integral_eq ?_)
  · apply integral_congr_ae
    filter_upwards [h.support] with ω hw
    simp only [Matrix.mulVec_sub, add_dotProduct, dotProduct_sub, coord,
      symmetry hw.1 i j]
    ring
  · rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with ω
    simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, coord,
      smul_eq_mul, ← mul_assoc, hr]
    ring

omit [IsProbabilityMeasure μ] in
lemma diffSq {X Y : Ω → ℝ} (hx : Integrable (fun ω => X ω ^ 2) μ)
    (hy : Integrable (fun ω => Y ω ^ 2) μ)
    (hxy : Integrable (fun ω => X ω * Y ω) μ) :
    (∫ ω, (X ω - Y ω) ^ 2 ∂μ) = (∫ ω, X ω ^ 2 ∂μ) + (∫ ω, Y ω ^ 2 ∂μ) -
      2 * ∫ ω, X ω * Y ω ∂μ := by
  simp_rw [show ∀ x y : ℝ, (x-y)^2 = x^2 + y^2 - 2 * (x*y) from fun x y => by ring]
  rw [integral_sub (hx.fun_add hy) (hxy.const_mul 2), integral_add hx hy, integral_const_mul]

lemma centered {X : Ω → ℝ} (hx : Integrable X μ)
    (hx2 : Integrable (fun ω => X ω ^ 2) μ) {t : ℝ} (hm : (∫ ω, X ω ∂μ) = t) :
    (∫ ω, (X ω - t) ^ 2 ∂μ) = (∫ ω, X ω ^ 2 ∂μ) - t ^ 2 := by
  rw [diffSq (Y := fun _ => t) hx2 (integrable_const _) (hx.mul_const t),
    integral_mul_const, hm]
  simp
  ring

omit [IsProbabilityMeasure μ] in
lemma intDiffSq {X Y : Ω → ℝ} (hx : Integrable (fun ω => X ω ^ 2) μ)
    (hy : Integrable (fun ω => Y ω ^ 2) μ)
    (mx : AEStronglyMeasurable X μ) (my : AEStronglyMeasurable Y μ) :
    Integrable (fun ω => (X ω - Y ω) ^ 2) μ := by
  exact (((memLp_two_iff_integrable_sq mx).2 hx).sub
    ((memLp_two_iff_integrable_sq my).2 hy)).integrable_sq

lemma diagMean (h : UniformProjection μ P p) (hn : 2 ≤ n) (i : Fin n) :
    (∫ ω, P ω i i ∂μ) = (p : ℝ) / n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have he : (∫ ω, ∑ j, P ω j j ∂μ) = (p : ℝ) := by
    calc
      _ = ∫ _ : Ω, (p : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [h.support] with ω hw
        exact traceRank hw.2.1 hw.2.2
      _ = _ := by simp
  rw [integral_finsetSum _ (fun j _ => intEntry h j j)] at he
  have hc (j : Fin n) : (∫ ω, P ω j j ∂μ) = ∫ ω, P ω i i ∂μ :=
    (diagLaw h j i).integral_eq
  have hs : (∑ j, ∫ ω, P ω j j ∂μ) = ∑ _j : Fin n, ∫ ω, P ω i i ∂μ :=
    Finset.sum_congr rfl fun j _ => hc j
  rw [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at he
  exact (eq_div_iff hn').2 (by rw [mul_comm, he])

lemma moments (h : UniformProjection μ P p) (hn : 2 ≤ n) (i j : Fin n) :
    (∫ ω, P ω i j ∂μ) = center p i j ∧
    (∫ ω, (P ω i j - center p i j) ^ 2 ∂μ) = entryVar p i j := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a,b]
  let D := ∫ ω, P ω i i ^ 2 ∂μ
  let B := ∫ ω, P ω a b ^ 2 ∂μ
  let t := (p : ℝ) / n
  have hm : (∫ ω, P ω i i ∂μ) = t := diagMean h hn i
  have off (k : Fin n) (hk : i ≠ k) : (∫ ω, P ω i k ^ 2 ∂μ) = B :=
    (offLaw h hk hab).sq.integral_eq
  have row (k : Fin n) : (∫ ω, P ω i k ^ 2 ∂μ) =
      B + (if k = i then D - B else 0) := by
    by_cases hk : k = i
    · subst k
      simp [D]
    · simp [hk, off k (Ne.symm hk)]
  have cross (k : Fin n) : (∫ ω, P ω i i * P ω k k ∂μ) =
      (D - 2 * B) + (if k = i then 2 * B else 0) := by
    by_cases hk : k = i
    · subst k
      simp [D, ← sq]
    rw [if_neg hk]
    have hr := rotation h (Ne.symm hk)
    rw [diffSq (intSq h i i) (intSq h k k) (intProd h i i k k), off k (Ne.symm hk)] at hr
    have hd : (∫ ω, P ω k k ^ 2 ∂μ) = D := (diagLaw h k i).sq.integral_eq
    rw [hd] at hr
    change D + D - 2 * _ = 4 * B at hr
    linarith
  have eq₁ : (n : ℝ) * B + (D - B) = t := by
    have hs : (∫ ω, ∑ k, P ω i k ^ 2 ∂μ) = ∫ ω, P ω i i ∂μ := by
      apply integral_congr_ae
      filter_upwards [h.support] with ω hw
      exact rowsq hw.1 hw.2.1 i
    rw [integral_finsetSum _ (fun k _ => intSq h i k), hm] at hs
    simpa only [row, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] using hs
  have eq₂ : (n : ℝ) * (D - 2 * B) + 2 * B = t * p := by
    have hs : (∫ ω, ∑ k, P ω i i * P ω k k ∂μ) = ∫ ω, P ω i i * (p : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [h.support] with ω hw
      rw [← Finset.mul_sum, traceRank hw.2.1 hw.2.2]
    rw [integral_finsetSum _ (fun k _ => intProd h i i k k), integral_mul_const, hm] at hs
    simpa only [cross, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] using hs
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have ht : t * (n : ℝ) = p := div_mul_cancel₀ _ (by linarith)
  have hp : (n : ℝ) + 2 ≠ 0 := by linarith
  by_cases hij : i = j
  · subst j
    simp only [center, entryVar, if_true]
    refine ⟨hm, ?_⟩
    rw [centered (intEntry h i i) (intSq h i i) hm]
    change D - t ^ 2 = 2 * t * (1 - t) / ((n : ℝ) + 2)
    apply (eq_div_iff hp).2
    linear_combination 2 * eq₁ + eq₂ - t * ht
  · simp only [center, entryVar, if_neg hij, sub_zero]
    refine ⟨offMean h hij, ?_⟩
    rw [off j hij]
    change B = (n : ℝ) * t * (1 - t) / ((n - 1 : ℝ) * (n + 2 : ℝ))
    apply (eq_div_iff (mul_ne_zero (by linarith) hp)).2
    linear_combination (n : ℝ) * eq₁ - eq₂ + t * ht

omit [IsProbabilityMeasure μ] in
lemma frobenius (h : UniformProjection μ P p) (hn : 2 ≤ n) :
    ∀ᵐ ω ∂μ, ∑ i, ∑ j, (P ω i j - center p i j) ^ 2 =
      (p : ℝ) * (1 - (p : ℝ) / n) := by
  filter_upwards [h.support] with ω hw
  let t := (p : ℝ) / n
  have ht : t * (n : ℝ) = p :=
    div_mul_cancel₀ _ (by exact_mod_cast (show n ≠ 0 by omega))
  have row (i : Fin n) : ∑ j, (P ω i j - center p i j) ^ 2 =
      P ω i i + (t ^ 2 - 2 * t * P ω i i) := by
    have he (j : Fin n) : (P ω i j - center p i j) ^ 2 =
        P ω i j ^ 2 + if j = i then t ^ 2 - 2 * t * P ω i i else 0 := by
      by_cases hij : j = i
      · subst j
        simp [center, t]
        ring
      · simp [center, hij, Ne.symm hij]
    simp_rw [he]
    rw [Finset.sum_add_distrib, rowsq hw.1 hw.2.1]
    simp
  simp_rw [row]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    traceRank hw.2.1 hw.2.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (p : ℝ) + ((n : ℝ) * t ^ 2 - 2 * t * p) = p * (1 - t)
  linear_combination t * ht

lemma tail {X : Ω → ℝ} {t v : ℝ} (hx : Integrable X μ)
    (hx2 : Integrable (fun ω => X ω ^ 2) μ) (hv : (∫ ω, (X ω - t) ^ 2 ∂μ) = v)
    (ε : ℝ) (hε : 0 < ε) :
    μ.real {ω | ε ≤ |X ω - t|} ≤ v / ε ^ 2 := by
  have hi := intDiffSq (Y := fun _ => t) hx2 (integrable_const _) hx.aestronglyMeasurable
    aestronglyMeasurable_const
  have hs : {ω | ε ≤ |X ω - t|} = {ω | ε ^ 2 ≤ (X ω - t) ^ 2} := by
    ext ω
    simp only [Set.mem_ofPred_eq, sq_le_sq, abs_of_pos hε]
  rw [hs, le_div_iff₀ (sq_pos_of_pos hε), mul_comm, ← hv]
  exact mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hi _

lemma copyError {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X Y : Ω' → ℝ} {Z : Ω → ℝ} {t v : ℝ} (hx : IdentDistrib X Z ν μ)
    (hy : IdentDistrib Y Z ν μ) (hi : IndepFun X Y ν)
    (hz : Integrable Z μ) (hz2 : Integrable (fun ω => Z ω ^ 2) μ)
    (hm : (∫ ω, Z ω ∂μ) = t) (hv : (∫ ω, (Z ω - t) ^ 2 ∂μ) = v) :
    (∫ w, (X w - Y w) ^ 2 ∂ν) = 2 * v := by
  have ix := hx.symm.integrable_snd hz
  have iy := hy.symm.integrable_snd hz
  rw [diffSq (hx.sq.symm.integrable_snd hz2) (hy.sq.symm.integrable_snd hz2)
    (hi.integrable_mul ix iy), hi.integral_fun_mul_eq_mul_integral
      ix.aestronglyMeasurable iy.aestronglyMeasurable, hx.integral_eq, hy.integral_eq,
    hx.sq.integral_eq, hy.sq.integral_eq, hm, ← hv, centered hz hz2 hm]
  ring

lemma evalLaw {ι : Type} [Fintype ι] (i : ι) {Z : Ω → ℝ} (hz : Measurable Z) :
    IdentDistrib (fun w => Z (w i)) Z (Measure.pi (fun _ : ι => μ)) μ := by
  have hm := measurePreserving_eval (fun _ : ι => μ) i
  have he : IdentDistrib (fun w => w i) id (Measure.pi (fun _ : ι => μ)) μ :=
    ⟨hm.measurable.aemeasurable, aemeasurable_id, by rw [hm.map_eq, Measure.map_id]⟩
  exact he.comp hz

lemma obstruction (h : UniformProjection μ P p) (hn : 2 ≤ n)
    (Y : (Fin n × Fin n) → Ω → ℝ) (hy : iIndepFun Y μ)
    (hl : ∀ i j, IdentDistrib (Y (i,j)) (fun ω => P ω i j) μ μ)
    (i j : Fin n) (hij : i ≠ j) :
    entryVar p i j ≤ (∫ ω, (P ω i j - Y (i,j) ω) ^ 2 ∂μ) +
                     (∫ ω, (P ω j i - Y (j,i) ω) ^ 2 ∂μ) := by
  have ih (a b : Fin n) : Integrable (fun ω => (P ω a b - Y (a,b) ω) ^ 2) μ :=
    intDiffSq (intSq h a b) ((hl a b).sq.symm.integrable_snd (intSq h a b))
      (h.meas a b).aestronglyMeasurable (hl a b).aemeasurable_fst.aestronglyMeasurable
  have hl' := (hl j i).trans (offLaw h hij.symm hij)
  have hne : (i,j) ≠ (j,i) := fun he => hij (congrArg Prod.fst he)
  have hm := moments h hn i j
  have he := copyError (hl i j) hl' (hy.indepFun hne) (intEntry h i j) (intSq h i j)
    hm.1 hm.2
  have hL := intDiffSq ((hl i j).sq.symm.integrable_snd (intSq h i j))
    (hl'.sq.symm.integrable_snd (intSq h i j)) (hl i j).aemeasurable_fst.aestronglyMeasurable
    hl'.aemeasurable_fst.aestronglyMeasurable
  have hR := ((ih i j).add (ih j i)).const_mul (2 : ℝ)
  have hle : (∫ ω, (Y (i,j) ω - Y (j,i) ω) ^ 2 ∂μ) ≤
      ∫ ω, 2 * ((P ω i j - Y (i,j) ω) ^ 2 + (P ω j i - Y (j,i) ω) ^ 2) ∂μ := by
    apply integral_mono_ae hL hR
    filter_upwards [h.support] with ω hw
    simp only [Pi.add_apply, symmetry hw.1 i j]
    nlinarith [sq_nonneg (2 * P ω i j - Y (i,j) ω - Y (j,i) ω)]
  rw [he, integral_const_mul, integral_add (ih i j) (ih j i)] at hle
  linarith

end
end ProjectionMoments

open ProjectionMoments

theorem OMA.solution : type_of% @OMA.S_mo_201438_c2.main := by
  intro n p hn Ω m μ prob P h
  refine ⟨?_, frobenius h hn, ?_, obstruction h hn⟩
  · intro i j
    obtain ⟨hm,hv⟩ := moments h hn i j
    exact ⟨hm, hv, tail (intEntry h i j) (intSq h i j) hv⟩
  · let ν := Measure.pi (fun _ : Option (Fin n × Fin n) => μ)
    have hi : iIndepFun (fun k (w : Option (Fin n × Fin n) → Ω) => w k) ν :=
      iIndepFun_pi (μ := fun _ : Option (Fin n × Fin n) => μ) (X := fun _ => id)
        (fun _ => aemeasurable_id)
    refine ⟨fun k w => P (w (some k)) k.1 k.2, measurePreserving_eval _ none, ?_, ?_⟩
    · have hs : Function.Injective (@some (Fin n × Fin n)) := fun _ _ he => Option.some.inj he
      exact (hi.precomp hs).comp (fun k ω => P ω k.1 k.2) (fun k => h.meas k.1 k.2)
    · intro i j
      have hm := moments h hn i j
      have hy := evalLaw (μ := μ) (some (i,j)) (h.meas i j)
      refine ⟨hy, ?_⟩
      exact copyError (evalLaw none (h.meas i j)) hy
        ((hi.indepFun (show none ≠ some (i,j) by simp)).comp (h.meas i j) (h.meas i j))
        (intEntry h i j) (intSq h i j) hm.1 hm.2

