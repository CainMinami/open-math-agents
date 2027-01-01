import OMAStatements.S_mo_266357_c2

section
open Matrix Filter Topology
open scoped Matrix.Norms.Frobenius

namespace OMA.S_mo_266357_c2
noncomputable section
variable {n r s : ℕ}

def mask : Col r s → ℝ := Sum.elim (fun _ => 1) (fun _ => 0)

def D : Sq r s := diagonal mask

lemma projD : Projector (D : Sq r s) := by
  refine ⟨by simp [D], ?_, by simp [D, trace, mask]⟩
  rw [D, diagonal_mul_diagonal]
  congr; ext (i | i) <;> simp [mask]

lemma row_bound {Q : Sq r s} (h : Projector Q) (i j : Col r s) :
    Q i j ^ 2 ≤ Q i i ∧ (i ≠ j → Q i j ^ 2 + Q i i ^ 2 ≤ Q i i) := by
  have he : ∑ k, Q i k ^ 2 = Q i i := by
    simpa [mul_apply, sq] using congrFun₂ (show Q * Qᵀ = Q by rw [h.1, h.2.1]) i i
  constructor
  · rw [← he]
    exact Finset.single_le_sum (f := fun k => Q i k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  · intro hij
    simpa [he, hij.symm] using Finset.sum_le_univ_sum_of_nonneg (s := {j,i}) fun k => sq_nonneg (Q i k)

lemma bounds {Q : Sq r s} (h : Projector Q) (i : Col r s) :
    0 ≤ Q i i ∧ Q i i ≤ 1 := by
  have a := (row_bound h i i).1
  constructor <;> nlinarith [sq_nonneg (Q i i)]

variable {d : Col r s → ℝ} {t : ℝ}

/- 减去阈值乘以投影的迹，最优性变成逐项非负之和不大于零。 -/
lemma unique_proj (hi : ∀ k, t < d (.inl k)) (lo : ∀ l, d (.inr l) < t)
    {Q : Sq r s} (h : Projector Q)
    (hm : (diagonal d * D).trace ≤ (diagonal d * Q).trace) : Q = D := by
  let f := fun i => (d i - t) * (mask i - Q i i)
  have pos i : 0 ≤ f i := by
    have := bounds h i
    rcases i with k | l
    · exact mul_nonneg (sub_nonneg.2 (hi k).le) (sub_nonneg.2 this.2)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (lo l).le) (sub_nonpos.2 this.1)
  have hz : ∑ i, f i = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun i _ => pos i)
    have a : ∑ i, Q i i = (r : ℝ) := h.2.2
    have b : ∑ i : Col r s, mask i = (r : ℝ) := by simp [mask]
    simp only [D, trace, diag_apply, diagonal_mul, diagonal_apply_eq] at hm
    simp only [f, sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, a, b]
    linarith
  have diagQ i : Q i i = mask i := by
    have b : d i ≠ t := by rcases i with k | l; exacts [(hi k).ne', (lo l).ne]
    have a := congrFun ((Fintype.sum_eq_zero_iff_of_nonneg pos).1 hz) i
    exact (sub_eq_zero.1 ((mul_eq_zero.1 a).resolve_left (sub_ne_zero.2 b))).symm
  ext i j
  obtain rfl | hij := eq_or_ne i j
  · simp [diagQ, D]
  have a := (row_bound h i j).2 hij
  rw [diagQ] at a
  rw [D, diagonal_apply_ne _ hij]
  cases i <;> simp [mask] at a <;> nlinarith

/- 投影的元素有界，任一聚点都满足基点处的最优性不等式。 -/
lemma base_cont {B : Mat n r s} {P : Mat n r s → Sq r s}
    (hb : Bᵀ * B = diagonal d) (hi : ∀ k, t < d (.inl k)) (lo : ∀ l, d (.inr l) < t)
    (hp : ∀ X, Principal X (P X)) : P B = D ∧ ContinuousAt P B := by
  let S : Set (Mat n r s × Sq r s) :=
    {z | Projector z.2 ∧ (z.1ᵀ * z.1 * D).trace ≤ (z.1ᵀ * z.1 * z.2).trace}
  have hs : IsClosed S := by
    simp only [S, Projector, Set.ofPred_and]
    refine .inter (.inter (isClosed_eq ?_ ?_) (.inter (isClosed_eq ?_ ?_) (isClosed_eq ?_ ?_)))
      (isClosed_le ?_ ?_) <;> fun_prop
  have mem (X) : (X, P X) ∈ S := ⟨(hp X).1, (hp X).2.2 _ projD⟩
  have uniq (Q) (hq : (B,Q) ∈ S) : Q = D :=
    unique_proj hi lo hq.1 (hb ▸ hq.2)
  have pb := uniq _ (mem B)
  refine ⟨pb, ?_⟩
  unfold ContinuousAt
  rw [pb]
  apply (show IsCompact ((Set.Icc (-1 : ℝ) 1).matrix : Set (Sq r s)) from
    isCompact_Icc.matrix).tendsto_nhds_of_unique_mapClusterPt
  · filter_upwards with X i j
    have a := (row_bound (hp X).1 i j).1
    have b := (bounds (hp X).1 i).2
    constructor <;> nlinarith
  · intro Q _ hc
    obtain ⟨U, hU, h⟩ := mapClusterPt_iff_ultrafilter.1 hc
    exact uniq _ (hs.mem_of_tendsto ((tendsto_id'.2 hU).prodMk_nhds h) (.of_forall mem))

lemma entry (hi : ∀ k, t < d (.inl k)) (lo : ∀ l, d (.inr l) < t) {A Q : Sq r s}
    (h : D * Q + Q * D - Q = 0) (h' : diagonal d * Q + A * D - (D * A + Q * diagonal d) = 0)
    (i j : Col r s) : Q i j = (mask i - mask j) * A i j / (d i - d j) := by
  have a := congrFun₂ h i j
  have b := congrFun₂ h' i j
  simp only [D, Matrix.sub_apply, Matrix.add_apply, diagonal_mul, mul_diagonal, Matrix.zero_apply] at a b
  rcases i with k | l <;> rcases j with j | m <;> simp [mask] at a b ⊢
  · exact a
  · rw [eq_div_iff (sub_ne_zero.2 ((lo m).trans (hi k)).ne')]; linarith
  · rw [eq_div_iff (sub_ne_zero.2 ((lo l).trans (hi j)).ne)]; linarith
  · exact a

/- 约束映射的导数是单射，故有连续线性左逆。复合映射只剩 Gram 矩阵和两个零块。 -/
lemma proj_deriv {B : Mat n r s} {P : Mat n r s → Sq r s}
    (hb : Bᵀ * B = diagonal d) (hi : ∀ k, t < d (.inl k)) (lo : ∀ l, d (.inr l) < t)
    (hp : ∀ X, Principal X (P X)) :
    ∃ K : Mat n r s →L[ℝ] Sq r s, HasFDerivAt P K B ∧
      ∀ H u v, K H u v = (mask u - mask v) * (Bᵀ * H + Hᵀ * B) u v / (d u - d v) := by
  obtain ⟨pb,pc⟩ := base_cont hb hi lo hp
  let T := (transposeLinearEquiv (Fin n) (Col r s) ℝ ℝ).toLinearMap.toContinuousLinearMap
  have hj := (mulLinearMap ℝ).toContinuousBilinearMap.hasFDerivAt_of_bilinear
    (T.hasFDerivAt (x := B)) (hasFDerivAt_id B)
  let g := fun X : Mat n r s => (Xᵀ * X, P X)
  let c := fun z : Sq r s × Sq r s => (z.1, z.2 * z.2 - z.2, z.1 * z.2 - z.2 * z.1)
  have ha := hasFDerivAt_fst (𝕜 := ℝ) (p := g B)
  have hq := hasFDerivAt_snd (𝕜 := ℝ) (p := g B)
  have h0 : HasFDerivAt c _ (g B) :=
    ha.prodMk (((hq.mul' hq).sub hq).prodMk ((ha.mul' hq).sub (hq.mul' ha)))
  have hl := h0.differentiableAt.hasFDerivAt
  obtain ⟨inv,hiv⟩ := (fderiv ℝ c (g B)).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun x h => by
      rw [h0.fderiv] at h
      simp [g, pb, hb, Prod.ext_iff] at h
      obtain ⟨e1, e2, e3⟩ := h
      rw [e1] at e3
      refine Prod.ext e1 ?_
      ext i j
      simpa using entry hi lo e2 e3 i j)
  have he : c ∘ g = fun X => (Xᵀ * X, (0 : Sq r s), (0 : Sq r s)) := by
    funext X
    simp [c, g, (hp X).1.2.1, (hp X).2.1]
  have hh := hj.prodMk (hasFDerivAt_const (𝕜 := ℝ) ((0 : Sq r s), (0 : Sq r s)) B)
  have hg := HasFDerivAt.of_comp_of_leftInverse (g := g) (hj.continuousAt.prodMk_nhds pc) hl hh (.of_eq he)
    (f'symm := inv.toContinuousLinearMap) (DFunLike.congr_fun hiv)
  have hk := hasFDerivAt_snd.comp B hg
  refine ⟨_, hk, fun H => ?_⟩
  have e := DFunLike.congr_fun ((hl.comp B hg).unique (he ▸ hh)) H
  rw [h0.fderiv] at e
  simp [g, pb, hb, Prod.ext_iff] at e
  obtain ⟨e1, e2, e3⟩ := e
  rw [e1] at e3
  exact entry hi lo e2 e3

lemma trace_entries (L : Mat n r s →ₗ[ℝ] Mat n r s) :
    LinearMap.trace ℝ _ L = ∑ i, ∑ j, L (single i j 1) i j := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Matrix.stdBasis ℝ _ _), trace, Fintype.sum_prod_type]
  simp only [diag_apply, LinearMap.toMatrix_apply, stdBasis_eq_single]
  rfl

end
end OMA.S_mo_266357_c2

open OMA.S_mo_266357_c2

theorem OMA.solution : type_of% @OMA.S_mo_266357_c2.main := by
  intro n r s Y V d t P _hr _rank hv hw hb hi lo hp
  obtain ⟨K,hk,ke⟩ := proj_deriv hb hi lo hp
  have pb := (base_cont hb hi lo hp).1
  /- 换回原来的列坐标，导数共轭，迹不变。 -/
  let R := (mulRightLinearMap (Fin n) ℝ Vᵀ).toContinuousLinearMap
  let S := (mulRightLinearMap (Fin n) ℝ V).toContinuousLinearMap
  have hm := (mulLinearMap ℝ : Mat n r s →ₗ[ℝ] Sq r s →ₗ[ℝ] _).toContinuousBilinearMap.hasFDerivAt_of_bilinear
    (hasFDerivAt_id (Y * V)) hk
  have hf : HasFDerivAt (fit V P) _ Y := (R.hasFDerivAt.comp Y (hm.comp Y S.hasFDerivAt) :)
  refine ⟨hf.differentiableAt, ?_⟩
  rw [hf.fderiv]
  refine (LinearMap.trace_comp_comm' _ _).trans ?_
  rw [trace_entries]
  have SR X : S (R X) = X := show X * Vᵀ * V = X by rw [Matrix.mul_assoc, hv, Matrix.mul_one]
  change ∑ i, ∑ j, (Y * V * K (S (R (single i j 1))) + S (R (single i j 1)) * P (Y * V)) i j = _
  generalize Y * V = B at hb ke pb ⊢
  have key i u v : K (single i v 1) u v = (mask u - mask v) * B i u / (d u - d v) := by
    rw [ke]
    obtain rfl | h := eq_or_ne u v
    · simp
    · simp [h]
  simp only [SR, pb, Matrix.add_apply, Finset.sum_add_distrib, mul_apply (M := B),
    key, single_mul_apply_same, D, diagonal_apply_eq, one_mul]
  simp [Fintype.sum_sum_type, mask]
  have col_sq j : ∑ i, B i j ^ 2 = d j := by
    simpa [mul_apply, sq] using congrFun₂ hb j j
  have e k l : ∑ i, (B i (.inr l) * (-B i (.inr l) / (d (.inr l) - d (.inl k))) +
      B i (.inl k) * (B i (.inl k) / (d (.inl k) - d (.inr l)))) =
        1 + 2 * (d (.inr l) / (d (.inl k) - d (.inr l))) := by
    simp only [← neg_sub (d (.inl k)), neg_div_neg_eq, mul_div, ← add_div, ← Finset.sum_div,
      Finset.sum_add_distrib, ← sq, col_sq]
    have := sub_ne_zero.2 ((lo l).trans (hi k)).ne'
    field_simp
    ring
  rw [Finset.sum_add_distrib]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin s)))]
  simp_rw [← Finset.sum_add_distrib, e]
  simp [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end
