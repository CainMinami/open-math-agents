import OMAStatements.S_mo_254572_c2

open OMA.S_mo_254572_c2 Asymptotics Set Filter
open scoped Topology
noncomputable section
variable {n q m : ℕ} {s : Nodes n q}

private lemma partition (m : ℕ) (s : Nodes n q) (x : Space n) :
    ∑ i, weight m s i x = 1 := by
  simp only [weight, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  have h : ∑ i, basis s i x ^ (m+1) = 1 - defect m s x := by unfold defect; ring
  rw [h]
  linarith [geom_sum_mul (defect m s x) (m+1)]

private lemma cardinal (hs : Function.Injective s) (i j : Fin (q+1)) :
    basis s i (s j) = if i = j then 1 else 0 := by
  unfold basis
  split
  · subst j
    exact Finset.prod_eq_one fun k hk => div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr (hs.ne (Finset.mem_erase.mp hk).1.symm))))
  · rename_i h
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ _⟩)
      (by simp)

private lemma remainder {D : Set (Space n)} (hD : Convex ℝ D)
    {a x : Space n} (ha : a ∈ D) (hx : x ∈ D)
    {f : Space n → ℝ} {M : ℝ} (hf : ContDiff ℝ (m+1 : ℕ) f)
    (hb : ∀ z ∈ D, ‖iteratedFDeriv ℝ (m+1) f z‖ ≤ M) :
    |f x - jet m f a x| ≤ M / (m+1).factorial * ‖x-a‖ ^ (m+1) := by
  let L : ℝ →L[ℝ] Space n := (1 : ℝ →L[ℝ] ℝ).smulRight (x-a)
  let g : ℝ → ℝ := fun t => f (a + t • (x-a))
  have hg : ContDiff ℝ (m+1 : ℕ) g :=
    hf.comp (contDiff_const.add L.contDiff)
  have derivs (k : ℕ) (hk : k ≤ m+1) (t : ℝ) :
      iteratedDeriv k g t = iteratedFDeriv ℝ k f (a + t • (x-a)) (fun _ => x-a) := by
    have hc : ContDiff ℝ (m+1 : ℕ) (fun y => f (a+y)) :=
      hf.comp (contDiff_const.add contDiff_id)
    rw [iteratedDeriv_eq_iteratedFDeriv]
    change (iteratedFDeriv ℝ k ((fun y => f (a+y)) ∘ L) t) _ = _
    rw [L.iteratedFDeriv_comp_right hc t (by exact_mod_cast hk : (k : WithTop ℕ∞) ≤ ↑(m+1 : ℕ)),
      iteratedFDeriv_comp_add_left]
    simp [L]
  have ht : taylorWithinEval g m (uIcc 0 1) 0 1 = jet m f a x := by
    rw [taylor_within_apply, jet]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkm := (Finset.mem_range.mp hk).le
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc zero_ne_one)
      ((hg.of_le (by exact_mod_cast hkm : (k : WithTop ℕ∞) ≤ ↑(m+1 : ℕ))).contDiffAt)
      left_mem_uIcc, derivs k hkm]
    simp
  obtain ⟨t, htm, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := m) (zero_ne_one : (0 : ℝ) ≠ 1) (by simpa using hg.contDiffOn (s := uIcc 0 1))
  rw [ht, derivs _ le_rfl, show g 1 = f x by simp [g], sub_zero, one_pow, mul_one] at he
  have hz := hD.add_smul_sub_mem ha hx (show t ∈ Icc (0 : ℝ) 1 by
    simpa [uIoo, uIcc] using (Ioo_subset_Icc_self htm))
  rw [he, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m+1).factorial),
    div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Real.norm_eq_abs]
  refine le_trans (ContinuousMultilinearMap.le_opNorm _ _) ?_
  simpa using mul_le_mul_of_nonneg_right (hb _ hz) (by positivity : 0 ≤ ‖x-a‖ ^ (m+1))

private lemma vanish {a : Space n} {u : Space n → ℝ}
    (hu : Differentiable ℝ u) (hz : u a = 0) (m : ℕ) :
    (fun x => u x ^ (m+1)) =O[𝓝 a] (fun x => ‖x-a‖ ^ (m+1)) := by
  simpa only [hz, sub_zero] using (hu a).isBigO_sub.norm_right.pow (m+1)

private lemma boundedMul {a : Space n} {u v w : Space n → ℝ}
    (hu : u =O[𝓝 a] w) (hv : Continuous v) :
    (fun x => u x * v x) =O[𝓝 a] w := by
  simpa only [mul_one] using hu.mul ((hv.tendsto a).isBigO_one ℝ)

private lemma jetCont (m : ℕ) (f : Space n → ℝ) (a : Space n) :
    Continuous (jet m f a) := by
  unfold jet
  apply continuous_finsetSum
  intro k _
  exact continuous_const.mul ((iteratedFDeriv ℝ k f a).cont.comp
    (continuous_pi fun _ => continuous_id.sub continuous_const))

private lemma basisDiff (s : Nodes n q) (i : Fin (q+1)) :
    Differentiable ℝ (basis s i) := by
  unfold basis
  generalize Finset.univ.erase i = U
  induction U using Finset.induction_on with
  | empty => simp
  | @insert j U hj ih =>
    simp only [Finset.prod_insert hj]
    refine Differentiable.mul ?_ ih
    simp only [div_eq_mul_inv]
    exact ((differentiable_id.sub (differentiable_const (s j))).norm_sq ℝ).mul
      (differentiable_const _)

private lemma contact (m : ℕ) (hs : Function.Injective s)
    (f : Space n → ℝ) (j : Fin (q+1)) :
    (fun x => hermite m s f x - jet m f (s j) x)
      =O[𝓝 (s j)] (fun x => ‖x-s j‖ ^ (m+1)) := by
  have hd : Differentiable ℝ (defect m s) := by
    unfold defect
    exact (differentiable_const _).sub (Differentiable.fun_sum
      fun i _ => (basisDiff s i).pow _)
  have hz : defect m s (s j) = 0 := by
    simp [defect, cardinal hs, ite_pow]
  have he : (fun x => hermite m s f x - jet m f (s j) x) =
      fun x => ∑ i, weight m s i x * (jet m f (s i) x - jet m f (s j) x) := by
    funext x
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, partition, one_mul, hermite]
  rw [he]
  generalize (Finset.univ : Finset (Fin (q+1))) = U
  induction U using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact isBigO_zero _ _
  | @insert i U hi ih =>
    simp only [Finset.sum_insert hi]
    refine IsBigO.add ?_ ih
    by_cases hij : i = j
    · simp only [hij, sub_self, mul_zero]; exact isBigO_zero _ _
    refine boundedMul ?_ ((jetCont m f (s i)).sub (jetCont m f (s j)))
    unfold weight
    refine IsBigO.add (boundedMul (vanish (basisDiff s i)
      (by rw [cardinal hs, if_neg hij]) m) (continuous_finsetSum _ fun k _ =>
        hd.continuous.pow k)) ?_
    by_cases h : i = 0
    · simp only [if_pos h]; exact vanish hd hz m
    · simp only [if_neg h]; exact isBigO_zero _ _

private lemma estimate (s : Nodes n q) {D : Set (Space n)}
    (hc : Convex ℝ D) (hs : ∀ i, s i ∈ D)
    {f : Space n → ℝ} {M : ℝ} (hf : ContDiff ℝ (m+1 : ℕ) f)
    (hb : ∀ z ∈ D, ‖iteratedFDeriv ℝ (m+1) f z‖ ≤ M)
    {x : Space n} (hx : x ∈ D) :
    |f x - hermite m s f x| ≤ M / (m+1).factorial * cost m s x := by
  have he : f x - hermite m s f x =
      ∑ i, weight m s i x * (f x - jet m f (s i) x) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, partition, one_mul, hermite]
  rw [he, cost, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, mul_left_comm (M / _)]
  exact mul_le_mul_of_nonneg_left (remainder hc (hs i) hx hf hb) (abs_nonneg _)

private lemma joint (m : ℕ) {D : Set (Space n)} {A : Set (Nodes n q)}
    (ha : ∀ s ∈ A, Function.Injective s ∧ ∀ i, s i ∈ D) :
    Continuous (fun p : A × D => cost m p.1.val p.2.val) := by
  have ev (i : Fin (q+1)) : Continuous (fun p : A × D => p.1.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  have cx : Continuous (fun p : A × D => p.2.val) := by fun_prop
  have cb (i : Fin (q+1)) : Continuous (fun p : A × D => basis p.1.val i p.2.val) := by
    unfold basis
    refine continuous_finsetProd _ fun j hj => Continuous.div ?_ ?_ ?_
    · exact (cx.sub (ev j)).norm.pow _
    · exact ((ev i).sub (ev j)).norm.pow _
    · intro p
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr
        ((ha _ p.1.property).1.ne (Finset.mem_erase.mp hj).1.symm)))
  have cd : Continuous (fun p : A × D => defect m p.1.val p.2.val) :=
    continuous_const.sub (continuous_finsetSum _ fun i _ => (cb i).pow _)
  unfold cost
  apply continuous_finsetSum
  intro i _
  refine Continuous.mul (Continuous.abs ?_) ((cx.sub (ev i)).norm.pow _)
  unfold weight
  refine Continuous.add (((cb i).pow _).mul
    (continuous_finsetSum _ fun k _ => cd.pow k)) ?_
  by_cases h : i = 0
  · simp only [if_pos h]; exact cd.pow _
  · simp only [if_neg h]; exact continuous_const

private lemma positiveCost (m : ℕ) (s : Nodes n q) (x : Space n) : 0 ≤ cost m s x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (by positivity)

theorem OMA.solution : type_of% @OMA.S_mo_254572_c2.main := by
  intro n q m D A hD neD hc hA neA ha
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let : Nonempty D := neD.to_subtype
  let : Nonempty A := neA.to_subtype
  let F : C(A × D, ℝ) := ⟨_, joint m ha⟩
  let G := F.curry
  obtain ⟨s, _, hs⟩ := isCompact_univ.exists_isMinOn
    (univ_nonempty : (univ : Set A).Nonempty) G.continuous.norm.continuousOn
  refine ⟨s.val, s.property, ‖G s‖, ?_, ?_, ?_⟩
  · intro x hx
    exact (le_abs_self _).trans ((G s).norm_coe_le_norm ⟨x,hx⟩)
  · intro t ht
    let u : A := ⟨t,ht⟩
    obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMaxOn
      (univ_nonempty : (univ : Set D).Nonempty) (G u).continuous.continuousOn
    refine ⟨y.val, y.property, (show ‖G s‖ ≤ ‖G u‖ from hs (mem_univ u)).trans
      (((G u).norm_le (positiveCost m t y.val)).mpr ?_)⟩
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ G u z from positiveCost m t z.val)]
    exact hy (mem_univ z)
  · intro f M hM hf hb
    refine ⟨contact m (ha _ s.property).1 f, ?_⟩
    intro x hx
    refine (estimate s.val hc (ha _ s.property).2 hf hb hx).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (le_abs_self _).trans ((G s).norm_coe_le_norm ⟨x,hx⟩)

end
