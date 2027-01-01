import OMAStatements.S_mo_436715_c2

/-!
反例取 ℓ¹ 上的恒等半群。每段时间 J n 上的算子为第 n 个坐标投影
除以区间长度。对每个 x，轨道范数的积分等于 ‖x‖，卷积恰为 x。
若单位向量列有弱聚点，其每个坐标均为零，坐标和却为一。
-/

open MeasureTheory Set Filter Topology OMA.S_mo_436715_c2
noncomputable section
namespace MO436715

abbrev E := fun _ : ℕ => ℝ
abbrev X := lp E 1
def e (n : ℕ) : X := lp.single 1 n (1 : ℝ)
def ev (n : ℕ) : X →L[ℝ] ℝ := lp.evalCLM ℝ E 1 n

lemma mass (x : X) : HasSum (fun n => ‖x n‖) ‖x‖ := by
  simpa using lp.hasSum_norm (p := 1) (by simp) x

lemma summ (x : X) : Summable (fun n => x n) :=
  Summable.of_norm (mass x).summable

def total : X →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := fun x : X => ∑' n, x n
       map_add' := fun x y => (summ x).tsum_add (summ y)
       map_smul' := fun c x => by
         change (∑' n, c • x n) = c • ∑' n, x n
         exact ((summ x).hasSum.const_smul c).tsum_eq } : X →ₗ[ℝ] ℝ)
    1 (fun x => by
      change ‖∑' n, x n‖ ≤ 1 * ‖x‖
      rw [one_mul, ← (mass x).tsum_eq]
      exact norm_tsum_le_tsum_norm (mass x).summable)

lemma impossible (K : Set (WeakSpace ℝ X)) (hk : IsCompact K)
    (h : ∀ x : X, ‖x‖ ≤ 1 → toWeakSpace ℝ X x ∈ K) : False := by
  let u : ℕ → WeakSpace ℝ X := fun n => toWeakSpace ℝ X (e n)
  obtain ⟨x, _, hx⟩ := hk.exists_mapClusterPt (u := u) (f := atTop)
    (le_principal_iff.mpr (show ∀ᶠ n in atTop, u n ∈ K from
      Eventually.of_forall fun n => h (e n) (by
        unfold e
        rw [lp.norm_single zero_lt_one]
        simp)))
  have test (L : X →L[ℝ] ℝ) (c : ℝ) (hc : ∀ᶠ n in atTop, L (e n) = c) :
      L ((toWeakSpace ℝ X).symm x) = c := by
    have cont : Continuous (fun y : WeakSpace ℝ X => L ((toWeakSpace ℝ X).symm y)) :=
      WeakBilin.eval_continuous (topDualPairing ℝ X).flip L
    by_contra hn
    have hh := hx.frequently (p := fun y => L ((toWeakSpace ℝ X).symm y) ≠ c)
      (cont.continuousAt.eventually (isOpen_ne.mem_nhds hn))
    exact hh (hc.mono fun _ he hn => hn he)
  have hz : (toWeakSpace ℝ X).symm x = 0 := by
    apply lp.ext
    funext k
    apply test (ev k) 0
    filter_upwards [eventually_gt_atTop k] with n hn
    exact lp.single_apply_ne (E := E) 1 n 1 hn.ne
  have ho := test total 1 (Eventually.of_forall fun n => by
    change (∑' k, e n k) = 1
    rw [tsum_eq_single n]
    · exact lp.single_apply_self (E := E) 1 n 1
    · exact fun k hk => lp.single_apply_ne (E := E) 1 n 1 hk)
  rw [hz, map_zero] at ho
  exact zero_ne_one ho

def a (n : ℕ) : ℝ := (1/2 : ℝ)^n
lemma dec : StrictAnti a := strictAnti_nat_of_succ_lt fun n => by
  unfold a
  rw [pow_succ]
  have : 0 < (1/2 : ℝ)^n := by positivity
  linarith

def J (n : ℕ) := Ioc (a (n+1)) (a n)
lemma disj : Pairwise (Function.onFun Disjoint J) := by
  intro m n h
  apply Set.disjoint_left.mpr
  intro s hm hn
  rcases lt_or_gt_of_ne h with h' | h'
  · exact hm.1.not_ge (hn.2.trans (dec.antitone h'))
  · exact hn.1.not_ge (hm.2.trans (dec.antitone h'))

def d (n : ℕ) := volume.real (J n)
lemma pos (n : ℕ) : 0 < d n := by
  unfold d J
  rw [Real.volume_real_Ioc]
  exact lt_max_of_lt_left (sub_pos.mpr (dec (Nat.lt_succ_self n)))

def P (n : ℕ) : X →L[ℝ] X :=
  ((d n)⁻¹ • lp.singleContinuousLinearMap ℝ E 1 n).comp (ev n)

open Classical in
def B (s : ℝ) : X →L[ℝ] X :=
  if h : ∃ n, s ∈ J n then P h.choose else 0

lemma onJ {s : ℝ} {n : ℕ} (hs : s ∈ J n) : B s = P n := by
  have h : ∃ k, s ∈ J k := ⟨n, hs⟩
  unfold B
  rw [dif_pos h]
  congr 1
  exact Classical.byContradiction fun hn => Set.disjoint_left.mp (disj hn) h.choose_spec hs

lemma compactB (s : ℝ) : IsCompactOperator (B s) := by
  unfold B
  split
  · rename_i h
    have hi : IsCompactOperator (id : ℝ → ℝ) :=
      (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ)).mpr inferInstance
    exact (hi.comp_clm (ev h.choose)).clm_comp
      ((d h.choose)⁻¹ • lp.singleContinuousLinearMap ℝ E 1 h.choose)
  · exact isCompactOperator_zero

lemma avg (x : X) (n : ℕ) : d n • P n x = lp.single 1 n (x n) := by
  change d n • ((d n)⁻¹ • (lp.single 1 n (x n) : X)) = _
  exact smul_inv_smul₀ (pos n).ne' _

lemma integralB (x : X) :
    IntegrableOn (fun s => B s x) (Ioc 0 1) ∧ (∫ s in Ioc 0 1, B s x) = x := by
  have mj (n : ℕ) : MeasurableSet (J n) := measurableSet_Ioc
  have eq (n : ℕ) : EqOn (fun s => B s x) (fun _ => P n x) (J n) :=
    fun _ hs => by simp only [onJ hs]
  have hu : IntegrableOn (fun s => B s x) (⋃ n, J n) := by
    apply integrableOn_iUnion_of_summable_integral_norm
    · intro n
      rw [integrableOn_congr_fun (eq n) (mj n)]
      exact integrableOn_const (measure_Ioc_lt_top.ne)
    · apply (mass x).summable.congr
      intro n
      rw [setIntegral_congr_fun (mj n) (g := fun _ => ‖P n x‖)
        (fun s hs => by simp only [onJ hs]), setIntegral_const]
      change ‖x n‖ = d n * ‖P n x‖
      have ht := congrArg norm (avg x n)
      rw [norm_smul, Real.norm_of_nonneg (pos n).le, lp.norm_single zero_lt_one] at ht
      exact ht.symm
  have hz (s : ℝ) (hs : s ∉ ⋃ n, J n) : B s x = 0 := by
    rw [mem_iUnion] at hs
    unfold B
    rw [dif_neg hs]
    rfl
  have sub : (⋃ n, J n) ⊆ Ioc 0 1 := by
    intro s hs
    obtain ⟨n, hn⟩ := mem_iUnion.mp hs
    exact ⟨lt_trans (show 0 < a (n+1) by unfold a; positivity) hn.1,
      hn.2.trans ((dec.antitone (Nat.zero_le n)).trans (by simp [a]))⟩
  constructor
  · have hi := (integrable_indicator_iff (MeasurableSet.iUnion mj)).mpr hu
    have he : (⋃ n, J n).indicator (fun s => B s x) = fun s => B s x := by
      funext s
      by_cases hs : s ∈ ⋃ n, J n
      · exact indicator_of_mem hs _
      · rw [indicator_of_notMem hs, hz s hs]
    rw [he] at hi
    exact hi.integrableOn
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun s hs => hz s (mt (@sub s) hs)),
        ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    apply (hasSum_integral_iUnion mj disj hu).unique
    convert lp.hasSum_single (by simp) x using 1
    funext n
    rw [setIntegral_congr_fun (mj n) (eq n), setIntegral_const]
    exact avg x n
end MO436715

open MO436715

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436715_c2.main) := by
  intro claim
  let I : X →L[ℝ] X := ContinuousLinearMap.id ℝ X
  let T : ℝ → X →L[ℝ] X := fun _ => I
  have c : Czero T :=
    ⟨fun _ => rfl, fun _ _ _ _ _ => rfl, fun _ => continuousOn_const⟩
  have extn : Extrapolation T T I := by
    refine ⟨c, c, fun _ _ h => h, (show Function.Surjective I from
      fun x => ⟨x, rfl⟩).denseRange, fun _ _ _ => rfl, 1, I, fun _ => rfl, ?_⟩
    intro x y
    change HasDerivWithinAt (fun _ : ℝ => x) y (Ici 0) 0 ↔ (1 : ℝ) • x - y = x
    rw [one_smul, sub_eq_self]
    have h := hasDerivWithinAt_const (0 : ℝ) (Ici 0) x
    exact ⟨fun hy => (hy.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (h.derivWithin (uniqueDiffWithinAt_Ici 0)), fun hy => hy.symm ▸ h⟩
  have fav : Favard T I := by
    refine ⟨fun _ _ h => h, ?_⟩
    intro y b
    constructor
    · rintro ⟨z, rfl, hz⟩
      refine ⟨hz, fun t ht => ?_⟩
      change ‖z - z‖ ≤ t * b
      rw [sub_self, norm_zero]
      exact mul_nonneg ht.1.le ((norm_nonneg z).trans hz)
    · exact fun h => ⟨y, rfl, h.1⟩
  obtain ⟨K, hk, h⟩ := claim X X X T T I I extn fav 1 zero_le_one B
    (fun s _ => compactB s) (fun x => (integralB x).1) I (fun x => (integralB x).2.symm)
  exact impossible K hk h
