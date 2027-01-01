import OMAStatements.S_mo_266357_c2

open Matrix Filter Topology
open scoped Matrix.Norms.Frobenius

namespace OMA.S_mo_266357_c2
noncomputable section
variable {n r s : ℕ}

def mask : Col r s → ℝ := Sum.elim (fun _ => 1) (fun _ => 0)

def D : Sq r s := diagonal mask

lemma projD : Projector (D : Sq r s) := by
  refine ⟨by simp [D], ?_, ?_⟩
  · rw [D, diagonal_mul_diagonal]
    congr 1
    funext i
    cases i <;> simp [mask]
  · simp [D, trace, Fintype.sum_sum_type, mask]

lemma row_bound {Q : Sq r s} (h : Projector Q) (i j : Col r s) :
    Q i j ^ 2 ≤ Q i i ∧ (i ≠ j → Q i j ^ 2 + Q i i ^ 2 ≤ Q i i) := by
  have he : ∑ k, Q i k ^ 2 = Q i i := by
    have e := congrArg (fun A : Sq r s => A i i) (show Q * Qᵀ = Q by rw [h.1, h.2.1])
    simpa [mul_apply, sq] using e
  constructor
  · rw [← he]
    exact Finset.single_le_sum (f := fun k => Q i k ^ 2) (by intros; positivity) (Finset.mem_univ j)
  · intro hij
    have a : ∑ k ∈ ({j,i} : Finset _), Q i k ^ 2 ≤ ∑ k, Q i k ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
    simpa [he, hij.symm] using a

lemma bounds {Q : Sq r s} (h : Projector Q) (i : Col r s) :
    0 ≤ Q i i ∧ Q i i ≤ 1 := by
  have a := (row_bound h i i).1
  constructor <;> nlinarith [sq_nonneg (Q i i)]

variable {d : Col r s → ℝ} {t : ℝ}

/- 减去阈值乘以投影的迹，最优性变成逐项非负之和不大于零。 -/
lemma unique_proj (hi : ∀ k, t < d (.inl k)) (lo : ∀ l, d (.inr l) < t)
    {Q : Sq r s} (h : Projector Q)
    (hm : (diagonal d * D).trace ≤ (diagonal d * Q).trace) : Q = D := by
  let f := fun i => (d i - t) * ((D : Sq r s) i i - Q i i)
  have pos : ∀ i, 0 ≤ f i := by
    intro i
    simp only [f, D, diagonal_apply_eq]
    cases i with
    | inl k => exact mul_nonneg (sub_nonneg.mpr (hi k).le) (sub_nonneg.mpr (bounds h _).2)
    | inr l => exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (lo l).le) (sub_nonpos.mpr (bounds h _).1)
  have hz : ∑ i, f i = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun i _ => pos i)
    have a : ∑ i, Q i i = (r : ℝ) := h.2.2
    have b : ∑ i, (D : Sq r s) i i = (r : ℝ) := projD.2.2
    simp only [trace, diag_apply, diagonal_mul] at hm
    simp only [f, sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, a, b]
    linarith
  have diagQ (i : Col r s) : Q i i = (D : Sq r s) i i := by
    have a := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => pos i).mp hz i (Finset.mem_univ i)
    have b : d i ≠ t := by
      cases i with
      | inl k => exact (hi k).ne'
      | inr l => exact (lo l).ne
    exact (sub_eq_zero.mp ((mul_eq_zero.mp a).resolve_left (sub_ne_zero.mpr b))).symm
  ext i j
  by_cases hij : i = j
  · subst j; exact diagQ i
  have a := (row_bound h i j).2 hij
  rw [diagQ i, D, diagonal_apply_eq] at a
  rw [D, diagonal_apply_ne _ hij]
  cases i <;> simp [mask] at a <;> nlinarith

/- 投影的元素有界，任一聚点都满足基点处的最优性不等式。 -/
lemma base_cont {B : Mat n r s} {P : Mat n r s → Sq r s}
    (hb : Bᵀ * B = diagonal d) (hi : ∀ k, t < d (.inl k)) (lo : ∀ l, d (.inr l) < t)
    (hp : ∀ X, Principal X (P X)) : P B = D ∧ ContinuousAt P B := by
  let S : Set (Mat n r s × Sq r s) :=
    {z | Projector z.2 ∧ (z.1ᵀ * z.1 * D).trace ≤ (z.1ᵀ * z.1 * z.2).trace}
  have hs : IsClosed S := by
    have hle := isClosed_le
      (f := fun z : Mat n r s × Sq r s => (z.1ᵀ * z.1 * (D : Sq r s)).trace)
      (g := fun z : Mat n r s × Sq r s => (z.1ᵀ * z.1 * z.2).trace)
      (by fun_prop) (by fun_prop)
    have hq : IsClosed {z : Mat n r s × Sq r s | Projector z.2} := by
      unfold Projector
      refine IsClosed.inter (isClosed_eq ?_ ?_)
        (IsClosed.inter (isClosed_eq ?_ ?_) (isClosed_eq ?_ ?_)) <;> fun_prop
    exact hq.inter hle
  have mem (X) : (X, P X) ∈ S := ⟨(hp X).1, (hp X).2.2 _ projD⟩
  have uniq (Q) (hq : (B,Q) ∈ S) : Q = D :=
    unique_proj hi lo hq.1 (by rw [← hb]; exact hq.2)
  have pb := uniq _ (mem B)
  refine ⟨pb, ?_⟩
  unfold ContinuousAt
  rw [pb]
  apply (show IsCompact ((Set.Icc (-1 : ℝ) 1).matrix : Set (Sq r s)) from
    isCompact_Icc.matrix).tendsto_nhds_of_unique_mapClusterPt
  · filter_upwards with X
    intro i j
    have a := (row_bound (hp X).1 i j).1
    have b := (bounds (hp X).1 i).2
    constructor <;> nlinarith
  · intro Q _ hc
    apply uniq
    by_contra h
    obtain ⟨U, hu, W, hw, sub⟩ := mem_nhds_prod_iff.mp (hs.isOpen_compl.mem_nhds h)
    obtain ⟨X, hx, hX⟩ := ((hc.frequently (p := fun z => z ∈ W) hw).and_eventually hu).exists
    exact sub (show (X, P X) ∈ U ×ˢ W from ⟨hX, hx⟩) (mem X)

def mm {a b c : Type} [Fintype a] [Fintype b] [Fintype c] :
    Matrix a b ℝ →L[ℝ] Matrix b c ℝ →L[ℝ] Matrix a c ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => (mulLeftLinearMap c ℝ X).toContinuousLinearMap
    map_add' := fun X Y => ContinuousLinearMap.ext fun Z => Matrix.add_mul X Y Z
    map_smul' := fun u X => ContinuousLinearMap.ext fun Z => Matrix.smul_mul u X Z }

/- 投影与 Gram 矩阵同时作为变量，线性化约束。 -/
def constraints (z : Sq r s × Sq r s) : Sq r s × Sq r s × Sq r s :=
  (z.1, z.2 * z.2 - z.2, z.1 * z.2 - z.2 * z.1)

lemma constraints_deriv (z : Sq r s × Sq r s) :
    ∃ L : (Sq r s × Sq r s) →L[ℝ] (Sq r s × Sq r s × Sq r s),
      HasFDerivAt constraints L z ∧ ∀ A Q, L (A,Q) =
        (A, z.2 * Q + Q * z.2 - Q, z.1 * Q + A * z.2 - (z.2 * A + Q * z.1)) := by
  have ha := hasFDerivAt_fst (𝕜 := ℝ) (p := z)
  have hq := hasFDerivAt_snd (𝕜 := ℝ) (p := z)
  have e := ha.prodMk (((mm.hasFDerivAt_of_bilinear hq hq).sub hq).prodMk
    ((mm.hasFDerivAt_of_bilinear ha hq).sub (mm.hasFDerivAt_of_bilinear hq ha)))
  exact ⟨_, e, fun _ _ => rfl⟩

def LinEq (d : Col r s → ℝ) (A Q : Sq r s) : Prop :=
  D * Q + Q * D - Q = 0 ∧
  diagonal d * Q + A * D - (D * A + Q * diagonal d) = 0

lemma lin_entry {A Q : Sq r s} (he : LinEq d A Q) (i j : Col r s) :
    (mask i + mask j - 1) * Q i j = 0 ∧
    (d i - d j) * Q i j = (mask i - mask j) * A i j := by
  have a := congrArg (fun M : Sq r s => M i j) he.1
  have b := congrArg (fun M : Sq r s => M i j) he.2
  simp only [D, Matrix.sub_apply, Matrix.add_apply, diagonal_mul, mul_diagonal, Matrix.zero_apply] at a b
  constructor <;> linarith

lemma lin_zero (hi : ∀ k, t < d (.inl k)) (lo : ∀ l, d (.inr l) < t)
    {Q : Sq r s} (he : LinEq d 0 Q) : Q = 0 := by
  ext i j
  obtain ⟨a,b⟩ := lin_entry he i j
  simp only [Matrix.zero_apply, mul_zero] at b ⊢
  cases i with
  | inl k =>
    cases j with
    | inl j => norm_num [mask] at a; exact a
    | inr l => exact (mul_eq_zero.mp b).resolve_left (sub_ne_zero.mpr ((lo l).trans (hi k)).ne')
  | inr l =>
    cases j with
    | inl k => exact (mul_eq_zero.mp b).resolve_left (sub_ne_zero.mpr ((lo l).trans (hi k)).ne)
    | inr j => norm_num [mask] at a; exact a

lemma gram_deriv (B : Mat n r s) : ∃ L : Mat n r s →L[ℝ] Sq r s,
    HasFDerivAt (fun X : Mat n r s => Xᵀ * X) L B ∧ ∀ H, L H = Bᵀ * H + Hᵀ * B := by
  let T := (Matrix.transposeLinearEquiv (Fin n) (Col r s) ℝ ℝ).toLinearMap.toContinuousLinearMap
  exact ⟨_, mm.hasFDerivAt_of_bilinear (T.hasFDerivAt (x := B)) (hasFDerivAt_id B), fun _ => rfl⟩

/- 约束映射的导数是单射，故有连续线性左逆。复合映射只剩 Gram 矩阵和两个零块。 -/
lemma proj_deriv {B : Mat n r s} {P : Mat n r s → Sq r s}
    (hb : Bᵀ * B = diagonal d) (hi : ∀ k, t < d (.inl k)) (lo : ∀ l, d (.inr l) < t)
    (hp : ∀ X, Principal X (P X)) :
    ∃ K : Mat n r s →L[ℝ] Sq r s, HasFDerivAt P K B ∧
      ∀ H, LinEq d (Bᵀ * H + Hᵀ * B) (K H) := by
  obtain ⟨pb,pc⟩ := base_cont hb hi lo hp
  let g := fun X : Mat n r s => (Xᵀ * X, P X)
  obtain ⟨L,hl,leq⟩ := constraints_deriv (g B)
  have hz : g B = (diagonal d, D) := Prod.ext hb pb
  rw [hz] at leq
  have ker : LinearMap.ker L.toLinearMap = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨A,Q⟩ ha
    change L (A,Q) = (0,0,0) at ha
    rw [leq, Prod.mk.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl,h⟩ := ha
    exact Prod.ext rfl (lin_zero hi lo h)
  obtain ⟨inv,hiv⟩ := L.toLinearMap.exists_leftInverse_of_injective ker
  have left : Function.LeftInverse inv.toContinuousLinearMap L :=
    fun Z => DFunLike.congr_fun hiv Z
  obtain ⟨J,hj,jeq⟩ := gram_deriv B
  have hc : ContinuousAt g B := hj.continuousAt.prodMk_nhds pc
  have he : constraints ∘ g = fun X => (Xᵀ * X, (0 : Sq r s), (0 : Sq r s)) := by
    funext X
    simp [constraints, g, (hp X).1.2.1, (hp X).2.1]
  have hh := hj.prodMk (hasFDerivAt_const (𝕜 := ℝ) ((0 : Sq r s), (0 : Sq r s)) B)
  have hg := HasFDerivAt.of_comp_of_leftInverse hc hl hh (Filter.EventuallyEq.of_eq he) left
  have hk := hasFDerivAt_snd.comp B hg
  refine ⟨_, hk, fun H => ?_⟩
  have hcomp := hl.comp B hg
  rw [he] at hcomp
  have e := DFunLike.congr_fun (hcomp.unique hh) H
  let Z := inv.toContinuousLinearMap (J H, (0 : Sq r s), (0 : Sq r s))
  change L (Z.1, Z.2) = (J H,0,0) at e
  rw [leq, Prod.mk.injEq, Prod.mk.injEq, jeq] at e
  rw [← e.1]
  exact e.2

lemma trace_entries (L : Mat n r s →ₗ[ℝ] Mat n r s) :
    LinearMap.trace ℝ _ L =
      ∑ i, ∑ j, L (single i j 1) i j := by
  let b := Matrix.stdBasis ℝ (Fin n) (Col r s)
  have repr (M : Mat n r s) (i j) : b.repr M (i,j) = M i j := by
    have e := congrArg (fun A : Mat n r s => A i j) (b.sum_repr M)
    simpa [b, Fintype.sum_prod_type, stdBasis_eq_single, Matrix.sum_apply,
      Matrix.smul_apply, single_apply, ite_and] using e
  rw [LinearMap.trace_eq_matrix_trace ℝ b, trace, Fintype.sum_prod_type]
  simp only [diag_apply, LinearMap.toMatrix_apply, repr]
  simp [b, stdBasis_eq_single]

/- 在矩阵单位方向取同一坐标的偏导，每对跨块指标贡献两项。 -/
lemma diag_contrib {B : Mat n r s} {K : Mat n r s →L[ℝ] Sq r s}
    (hi : ∀ k, t < d (.inl k)) (lo : ∀ l, d (.inr l) < t)
    (he : ∀ H, LinEq d (Bᵀ * H + Hᵀ * B) (K H)) (i : Fin n) :
    (∑ j : Col r s, (B * K (single i j 1) + single i j (1 : ℝ) * (D : Sq r s)) i j) =
      (r : ℝ) + ∑ k : Fin r, ∑ l : Fin s,
        (B i (.inl k) ^ 2 + B i (.inr l) ^ 2) / (d (.inl k) - d (.inr l)) := by
  have same (u v : Col r s) (hu : mask u = mask v) :
      K (single i v 1) u v = 0 := by
    have a := (lin_entry (he (single i v 1)) u v).1
    rw [hu] at a
    cases v <;> norm_num [mask] at a <;> exact a
  have cross (u v : Col r s) (hu : u ≠ v) :
      (d u - d v) * K (single i v 1) u v = (mask u - mask v) * B i u := by
    have a := (lin_entry (he (single i v 1)) u v).2
    simpa only [Matrix.add_apply, transpose_single, mul_single_apply_same, transpose_apply,
      single_mul_apply_of_ne _ _ _ _ _ hu, add_zero, mul_one] using a
  have left (k : Fin r) : (B * K (single i (.inl k) 1)) i (.inl k) =
      ∑ l : Fin s, B i (.inr l) ^ 2 / (d (.inl k) - d (.inr l)) := by
    rw [mul_apply, Fintype.sum_sum_type]
    have e : ∀ j : Fin r, K (single i (.inl k) 1) (.inl j) (.inl k) = 0 :=
      fun j => same _ _ rfl
    simp only [e, mul_zero, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    have a := cross (.inr l) (.inl k) (by simp)
    simp [mask] at a
    apply (eq_div_iff (sub_ne_zero.mpr ((lo l).trans (hi k)).ne')).mpr
    linear_combination -B i (.inr l) * a
  have right (l : Fin s) : (B * K (single i (.inr l) 1)) i (.inr l) =
      ∑ k : Fin r, B i (.inl k) ^ 2 / (d (.inl k) - d (.inr l)) := by
    rw [mul_apply, Fintype.sum_sum_type]
    have e : ∀ j : Fin s, K (single i (.inr l) 1) (.inr j) (.inr l) = 0 :=
      fun j => same _ _ rfl
    simp only [e, mul_zero, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    have a := cross (.inl k) (.inr l) (by simp)
    simp [mask] at a
    apply (eq_div_iff (sub_ne_zero.mpr ((lo l).trans (hi k)).ne')).mpr
    linear_combination B i (.inl k) * a
  simp only [Matrix.add_apply, Finset.sum_add_distrib, Fintype.sum_sum_type, left, right,
    single_mul_apply_same, D, diagonal_apply_eq, one_mul, add_div]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin s)))]
  simp [mask]
  ring

lemma sum_contrib {B : Mat n r s} (hb : Bᵀ * B = diagonal d)
    (hi : ∀ k, t < d (.inl k)) (lo : ∀ l, d (.inr l) < t) :
    (∑ i : Fin n, ((r : ℝ) + ∑ k : Fin r, ∑ l : Fin s,
        (B i (.inl k) ^ 2 + B i (.inr l) ^ 2) / (d (.inl k) - d (.inr l)))) =
      (r : ℝ) * (n + (s : ℝ)) +
        2 * ∑ k : Fin r, ∑ l : Fin s, d (.inr l) / (d (.inl k) - d (.inr l)) := by
  have col_sq (j : Col r s) : ∑ i, B i j ^ 2 = d j := by
    simpa [mul_apply, sq] using congrArg (fun A : Sq r s => A j j) hb
  have e (k : Fin r) (l : Fin s) :
      (∑ i, (B i (.inl k) ^ 2 + B i (.inr l) ^ 2) / (d (.inl k) - d (.inr l))) =
        1 + 2 * (d (.inr l) / (d (.inl k) - d (.inr l))) := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, col_sq, col_sq]
    have hne := sub_ne_zero.mpr ((lo l).trans (hi k)).ne'
    field_simp
    ring
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Fin s))), e]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

lemma fit_deriv {B : Mat n r s} {P : Mat n r s → Sq r s}
    (hb : Bᵀ * B = diagonal d) (hi : ∀ k, t < d (.inl k)) (lo : ∀ l, d (.inr l) < t)
    (hp : ∀ X, Principal X (P X)) :
    ∃ L : Mat n r s →L[ℝ] Mat n r s, HasFDerivAt (fun X => X * P X) L B ∧
      LinearMap.trace ℝ _ L.toLinearMap = (r : ℝ) * (n + (s : ℝ)) +
        2 * ∑ k : Fin r, ∑ l : Fin s, d (.inr l) / (d (.inl k) - d (.inr l)) := by
  obtain ⟨K,hk,ke⟩ := proj_deriv hb hi lo hp
  have pb := (base_cont hb hi lo hp).1
  refine ⟨_, mm.hasFDerivAt_of_bilinear (hasFDerivAt_id B) hk, ?_⟩
  rw [trace_entries, ← sum_contrib hb hi lo]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∑ j : Col r s, (B * K (single i j 1) + single i j (1 : ℝ) * P B) i j) = _
  rw [pb]
  exact diag_contrib hi lo ke i

end
end OMA.S_mo_266357_c2

open OMA.S_mo_266357_c2

theorem OMA.solution : type_of% @OMA.S_mo_266357_c2.main := by
  intro n r s Y V d t P _hr _rank hv hw hb hi lo hp
  obtain ⟨L,hL,ht⟩ := fit_deriv hb hi lo hp
  /- 换回原来的列坐标，导数共轭，迹不变。 -/
  let U : Mat n r s ≃ₗ[ℝ] Mat n r s := LinearEquiv.ofLinearMap
    (mulRightLinearMap (Fin n) ℝ Vᵀ) (mulRightLinearMap (Fin n) ℝ V)
    (by ext X : 1; change X * V * Vᵀ = X; rw [Matrix.mul_assoc, hw, Matrix.mul_one])
    (by ext X : 1; change X * Vᵀ * V = X; rw [Matrix.mul_assoc, hv, Matrix.mul_one])
  let R := U.toLinearMap.toContinuousLinearMap
  let S := U.symm.toLinearMap.toContinuousLinearMap
  change HasFDerivAt (fun X => X * P X) L (S Y) at hL
  have hinner := hL.comp Y (S.hasFDerivAt (x := Y))
  have hf : HasFDerivAt (fit V P) (R.comp (L.comp S)) Y := by
    exact R.hasFDerivAt.comp Y hinner
  refine ⟨hf.differentiableAt, ?_⟩
  rw [hf.fderiv]
  exact (LinearMap.trace_conj' L.toLinearMap U).trans ht
