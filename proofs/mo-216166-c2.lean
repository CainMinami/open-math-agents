import OMAStatements.S_mo_216166_c2

open Filter
open scoped ContDiff Topology
noncomputable section
namespace OMA.S_mo_216166_c2

variable {n : ℕ} {i j k : Ix n} {x : Cell n}

@[simp] lemma ps (i k : Ix n) : perm i (perm i k) = k :=
  Equiv.swap_apply_self _ _ _

@[simp] lemma pn (i : Ix n) : perm i none = i := Equiv.swap_apply_left _ _
@[simp] lemma pi' (i : Ix n) : perm i i = none := Equiv.swap_apply_right _ _

@[simp] lemma Zi (i : Ix n) (x : Cell n) : Z i x i = 1 := by simp [Z]

/- 齐次坐标在换图时分别按互逆因子缩放。用关联方程处理目标图省略的分量。 -/
lemma incidence (i : Ix n) (x : Cell n) : ∑ k, Z i x k * P i x k = 0 := by
  rw [← Equiv.sum_comp (perm i) (fun k => Z i x k * P i x k), Fintype.sum_option]
  simp [Z, P]

lemma Zt (h : Z i x j ≠ 0) (k : Ix n) :
    Z j (trans i j x) k = Z i x k / Z i x j := by
  obtain ⟨b, rfl⟩ := (perm j).surjective k
  cases b with
  | none => rw [pn, Zi, div_self h]
  | some a => simp [Z, trans]

lemma Pt (h : Z i x j ≠ 0) (k : Ix n) :
    P j (trans i j x) k = Z i x j * P i x k := by
  obtain ⟨b, rfl⟩ := (perm j).surjective k
  cases b with
  | some a => simp [P, trans]
  | none =>
    rw [pn]
    have e := incidence i x
    rw [← Equiv.sum_comp (perm j) (fun k => Z i x k * P i x k), Fintype.sum_option, pn] at e
    change P j (trans i j x) j = _
    unfold P at *
    rw [pi']
    change -(∑ a : Fin n, (Z i x (perm j (some a)) / Z i x j) *
      (Z i x j * P i x (perm j (some a)))) = _
    simp_rw [← mul_assoc, div_mul_cancel₀ _ h]
    exact (eq_neg_of_add_eq_zero_left e).symm

lemma tt (h : Z i x j ≠ 0) (_g : Z i x k ≠ 0) :
    trans j k (trans i j x) = trans i k x := by
  apply Prod.ext <;> funext a
  · change Z j (trans i j x) _ / Z j (trans i j x) k = _ / _
    rw [Zt h, Zt h, div_div_div_cancel_right₀ h]
  · change Z j (trans i j x) k * P j (trans i j x) _ = _ * _
    rw [Zt h, Pt h, ← mul_assoc, div_mul_cancel₀ _ h]

@[simp] lemma ts (i : Ix n) : trans i i = id := by
  funext x
  simp [trans, Z, P]

lemma smoothZ (i k : Ix n) : ContDiff ℂ ∞ (fun x => Z i x k) := by
  unfold Z
  cases perm i k <;> simp only [Option.elim] <;> fun_prop

lemma smoothP (i k : Ix n) : ContDiff ℂ ∞ (fun x => P i x k) := by
  unfold P
  cases perm i k <;> simp only [Option.elim] <;> fun_prop

lemma smoothT (h : Z i x j ≠ 0) : ContDiffAt ℂ ∞ (trans i j) x := by
  apply ContDiffAt.prodMk
  · exact contDiffAt_pi.mpr fun a =>
      (smoothZ i (perm j (some a))).contDiffAt.div (smoothZ i j).contDiffAt h
  · exact contDiffAt_pi.mpr fun a =>
      (smoothZ i j).contDiffAt.mul (smoothP i (perm j (some a))).contDiffAt

lemma nearZ (h : Z i x j ≠ 0) : ∀ᶠ y in 𝓝 x, Z i y j ≠ 0 :=
  (smoothZ i j).continuous.continuousAt.eventually_ne h

lemma dtt (h : Z i x j ≠ 0) (g : Z i x k ≠ 0) (v : Cell n) :
    fderiv ℂ (trans j k) (trans i j x) (fderiv ℂ (trans i j) x v) =
      fderiv ℂ (trans i k) x v := by
  have h' : Z j (trans i j x) k ≠ 0 := by rw [Zt h]; exact div_ne_zero g h
  have he : trans j k ∘ trans i j =ᶠ[𝓝 x] trans i k := by
    filter_upwards [nearZ h, nearZ g] with y hy gy using tt hy gy
  rw [← he.fderiv_eq, fderiv_comp x ((smoothT h').differentiableAt (by simp))
    ((smoothT h).differentiableAt (by simp))]
  rfl

/- 沿所有底坐标同时平移的复直线，在充分小的穿孔邻域中落入指定的交集。 -/
lemma shiftLim (x : Cell n) : Tendsto (shift x) (𝓝[≠] 0) (𝓝 x) := by
  have H : Continuous (shift x) := by unfold shift; fun_prop
  simpa [shift] using (H.continuousAt (x := 0)).continuousWithinAt
    (s := ({0} : Set ℂ)ᶜ) |>.tendsto

lemma denseShift (i j : Ix n) (x : Cell n) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), Z i (shift x t) j ≠ 0 := by
  by_cases h : Z i x j = 0
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change t ≠ 0 at ht
    unfold Z at *
    cases e : perm i j with
    | none => simp [e] at h
    | some a =>
      simp [e] at h
      simp [shift, h, ht]
  · exact (shiftLim x).eventually (nearZ h)

lemma onOverlap {V : Family n} (hv : H0 V) (h : Z i x none ≠ 0) :
    push (V none) i x = V i x := by
  have e : Z none (trans i none x) i ≠ 0 := by
    rw [Zt h, Zi]; exact div_ne_zero one_ne_zero h
  unfold push
  dsimp only
  rw [hv.2 _ _ _ e, tt h (by simp : Z i x i ≠ 0), ts, id_eq]

lemma transverse {V : Family n} (hv : H0 V) (i : Ix n) (x : Cell n) :
    Tendsto (fun t => push (V none) i (shift x t)) (𝓝[≠] (0 : ℂ)) (𝓝 (V i x)) := by
  apply (((hv.1 i).continuous.continuousAt.tendsto).comp (shiftLim x)).congr'
  filter_upwards [denseShift i none x] with t ht using (onOverlap hv ht).symm

lemma restore {V : Family n} (hv : H0 V) : recover (V none) = V := by
  funext i x
  exact (transverse hv i x).limUnder_eq

lemma contD (h : Z i x j ≠ 0) :
    ContinuousAt (fderiv ℂ (trans i j)) x :=
  ((smoothT h).fderiv_right (m := ∞) (by simp)).continuousAt

lemma recover_eq {f : LocalField n} (hf : ContDiff ℂ ∞ f) (h : Z i x none ≠ 0) :
    recover f i x = push f i x := by
  have e : Z none (trans i none x) i ≠ 0 := by
    rw [Zt h, Zi]; exact div_ne_zero one_ne_zero h
  have hc : ContinuousAt (push f i) x :=
    ((contD e).clm_apply hf.continuous.continuousAt).comp ((smoothT h).continuousAt)
  exact (hc.tendsto.comp (shiftLim x)).limUnder_eq

lemma push_trans (f : LocalField n) (h : Z i x j ≠ 0) (g : Z i x none ≠ 0) :
    fderiv ℂ (trans i j) x (push f i x) = push f j (trans i j x) := by
  have ei : Z none (trans i none x) i ≠ 0 := by
    rw [Zt g, Zi]; exact div_ne_zero one_ne_zero g
  have ej : Z none (trans i none x) j ≠ 0 := by
    rw [Zt g]; exact div_ne_zero h g
  have d := dtt ei ej (f (trans i none x))
  rw [tt g (by simp : Z i x i ≠ 0), ts, id_eq] at d
  unfold push
  dsimp only
  rw [tt h g]
  exact d

/- 先在与首图的三重交上用链式法则，再用连续性扩展到整个两图交集。 -/
lemma glue {f : LocalField n} (hf : regular f) : H0 (recover f) := by
  refine ⟨hf.2, ?_⟩
  intro i j x h
  have c₁ : ContinuousAt (fun y => fderiv ℂ (trans i j) y (recover f i y)) x :=
    (contD h).clm_apply (hf.2 i).continuous.continuousAt
  have c₂ : ContinuousAt (fun y => recover f j (trans i j y)) x :=
    (hf.2 j).continuous.continuousAt.comp (smoothT h).continuousAt
  refine tendsto_nhds_unique (c₁.tendsto.comp (shiftLim x)) ?_
  apply (c₂.tendsto.comp (shiftLim x)).congr'
  filter_upwards [denseShift i j x, denseShift i none x] with t ht gt
  have e : Z j (trans i j (shift x t)) none ≠ 0 := by
    rw [Zt ht]; exact div_ne_zero gt ht
  simp only [Function.comp_apply, recover_eq hf.1 gt, recover_eq hf.1 e, push_trans f ht gt]

lemma recover_none {f : LocalField n} (hf : regular f) : recover f none = f := by
  funext x
  rw [recover_eq hf.1 (by simp : Z none x none ≠ 0)]
  simp [push, ts]

lemma linear_H0 (c : ℂ) {V W : Family n} (hv : H0 V) (hw : H0 W) :
    H0 (c • V + W) := by
  refine ⟨?_, ?_⟩
  · intro i
    have hc : ContDiff ℂ ∞ (fun _ : Cell n => c) := contDiff_const
    change ContDiff ℂ ∞ (fun x => c • V i x + W i x)
    exact (hc.smul (hv.1 i)).add (hw.1 i)
  intro i j x h
  change fderiv ℂ (trans i j) x (c • V i x + W i x) =
    c • V j (trans i j x) + W j (trans i j x)
  rw [map_add, map_smul, hv.2 _ _ _ h, hw.2 _ _ _ h]

lemma bracket_H0 {V W : Family n} (hv : H0 V) (hw : H0 W) : H0 (bracket V W) := by
  refine ⟨fun i => (hv.1 i).lieBracket_vectorField (hw.1 i) (by simp), ?_⟩
  intro i j x h
  have dt := (smoothT h).differentiableAt (by simp)
  have eqV : (fun y => fderiv ℂ (trans i j) y (V i y)) =ᶠ[𝓝 x] V j ∘ trans i j := by
    filter_upwards [nearZ h] with y hy using hv.2 i j y hy
  have eqW : (fun y => fderiv ℂ (trans i j) y (W i y)) =ᶠ[𝓝 x] W j ∘ trans i j := by
    filter_upwards [nearZ h] with y hy using hw.2 i j y hy
  have dv := fun l => (hv.1 l).differentiable (by simp)
  have dw := fun l => (hw.1 l).differentiable (by simp)
  unfold bracket
  rw [VectorField.fderiv_apply_lieBracket (smoothT h) (by
    simp
    exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)) (dw i x) (dv i x),
    eqW.fderiv_eq, eqV.fderiv_eq, fderiv_comp x (dw j _) dt, fderiv_comp x (dv j _) dt,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hv.2 i j x h, hw.2 i j x h]
  rfl

/- 对纤维伸缩曲线在参数 1 处求导，得到 Euler 场和矩映射分量的方向导数。 -/
def dilate (x : Cell n) (t : ℂ) : Cell n := (x.1, t • x.2)
def Eul (x : Cell n) : Cell n := (0, x.2)
def moment (a : Fin n) (i : Ix n) (x : Cell n) : ℂ :=
  Z i x none * P i x (some a)

lemma Pd (i k : Ix n) (x : Cell n) (t : ℂ) :
    P i (dilate x t) k = t * P i x k := by
  unfold P
  cases perm i k with
  | none =>
    simp only [dilate, Option.elim, Pi.smul_apply, smul_eq_mul, mul_neg, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _
  | some a => rfl

lemma dilate_deriv (x : Cell n) : HasDerivAt (dilate x) (Eul x) (1 : ℂ) := by
  unfold dilate Eul
  simpa only [one_smul] using
    (hasDerivAt_const (1 : ℂ) x.1).prodMk ((hasDerivAt_id' (1 : ℂ)).smul_const x.2)

lemma dilate_one (x : Cell n) : dilate x 1 = x := by simp [dilate]

lemma Euler_trans (h : Z i x j ≠ 0) :
    fderiv ℂ (trans i j) x (Eul x) = Eul (trans i j x) := by
  have e : trans i j ∘ dilate x = dilate (trans i j x) := by
    funext t
    apply Prod.ext
    · rfl
    · funext a
      change Z i x j * P i (dilate x t) (perm j (some a)) =
        t * (Z i x j * P i x (perm j (some a)))
      rw [Pd, mul_left_comm]
  have d := ((smoothT h).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    1 (dilate_deriv x) (dilate_one x).symm
  rw [e] at d
  exact d.unique (dilate_deriv _)

lemma radH {h : ℂ → ℂ} (a : Fin n) (hh : Differentiable ℂ h) : H0 (radial a h) := by
  constructor
  · intro i
    have he : ContDiff ℂ ∞ (@Eul n) := by unfold Eul; fun_prop
    exact (hh.contDiff.comp ((smoothZ i none).mul (smoothP i (some a)))).smul he
  · intro i j x e
    change fderiv ℂ (trans i j) x (h (moment a i x) • Eul x) =
      h (moment a j (trans i j x)) • Eul (trans i j x)
    rw [map_smul, Euler_trans e]
    unfold moment
    rw [Zt e, Pt e, ← mul_assoc, div_mul_cancel₀ _ e]

lemma radInj (a : Fin n) : Set.InjOn (radial a) {h | Differentiable ℂ h} := by
  intro h hh g hg e
  change Differentiable ℂ h at hh
  change Differentiable ℂ g at hg
  have same (t : ℂ) (ht : t ≠ 0) : h t = g t := by
    have eq := congrArg (fun V : Family n => (V none (0, fun _ => t)).2 a) e
    apply mul_right_cancel₀ ht
    simpa [radial, Z, P, perm] using eq
  funext t
  by_cases ht : t = 0
  · subst t
    have he : h =ᶠ[𝓝[≠] 0] g := by
      filter_upwards [self_mem_nhdsWithin] with t ht using same t ht
    exact tendsto_nhds_unique ((hh.continuous.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).congr' he) (hg.continuous.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)
  · exact same t ht

lemma radDeriv (a : Fin n) (i : Ix n) (x : Cell n) {h : ℂ → ℂ}
    (hh : Differentiable ℂ h) :
    fderiv ℂ (radial a h i) x (Eul x) =
      (h (moment a i x) + moment a i x * deriv h (moment a i x)) • Eul x := by
  let m := moment a i x
  have d := (((radH a hh).1 i).differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq
    1 (dilate_deriv x) (dilate_one x).symm
  have e : radial a h i ∘ dilate x = fun t => (h (t * m) * t) • Eul x := by
    funext t
    change h (Z i x none * P i (dilate x t) (some a)) • Eul (dilate x t) = _
    have de : Eul (dilate x t) = t • Eul x := by simp [dilate, Eul]
    rw [de, Pd, mul_left_comm, smul_smul]
    rfl
  rw [e] at d
  have dm : HasDerivAt (fun t : ℂ => t * m) m 1 := by
    simpa using (hasDerivAt_id' (1 : ℂ)).mul_const m
  have dh : HasDerivAt (fun t : ℂ => h (t * m)) (deriv h m * m) 1 :=
    (hh m).hasDerivAt.comp_of_eq 1 dm (one_mul m).symm
  have dt := (dh.mul (hasDerivAt_id' (1 : ℂ))).smul_const (Eul x)
  simpa only [one_mul, mul_one, mul_comm (deriv h m), add_comm, m] using d.unique dt

lemma radBracket (a : Fin n) {h g : ℂ → ℂ} (hh : Differentiable ℂ h)
    (hg : Differentiable ℂ g) :
    bracket (radial a h) (radial a g) =
      radial a (fun t => t * (h t * deriv g t - g t * deriv h t)) := by
  funext i x
  let m := moment a i x
  change fderiv ℂ (radial a g i) x (h m • Eul x) -
    fderiv ℂ (radial a h i) x (g m • Eul x) =
    (m * (h m * deriv g m - g m * deriv h m)) • Eul x
  rw [map_smul, map_smul, radDeriv a i x hg, radDeriv a i x hh,
    smul_smul, smul_smul, ← sub_smul]
  congr 1
  dsimp [m]
  ring

end OMA.S_mo_216166_c2

open OMA.S_mo_216166_c2

theorem OMA.solution : type_of% @OMA.S_mo_216166_c2.main := by
  intro n
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro V hv
    refine ⟨⟨hv.1 none, ?_⟩, restore hv⟩
    rw [restore hv]
    exact hv.1
  · intro f hf
    refine ⟨glue hf, recover_none hf, ?_⟩
    intro i x
    have ht := transverse (glue hf) i x
    rw [recover_none hf] at ht
    exact ht
  · intro c V W hv hw
    refine ⟨linear_H0 c hv hw, ?_⟩
    change recover ((c • V + W) none) = c • V + W
    exact restore (linear_H0 c hv hw)
  · intro V W hv hw
    refine ⟨bracket_H0 hv hw, ?_⟩
    change recover (bracket V W none) = bracket V W
    exact restore (bracket_H0 hv hw)
  · intro a
    exact ⟨fun _ hh => radH a hh, radInj a, fun _ _ hh hg => radBracket a hh hg⟩

end
