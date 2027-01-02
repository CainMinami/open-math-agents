import OMAStatements.S_mo_88739

namespace OMA.Mo88739Aux

open Metric Set Submodule

abbrev X := Fin 3 → ℝ
abbrev Y := Fin 2 → ℝ
abbrev D := Fin 2 → Fin 27

noncomputable def e : D ≃ (Fin 3 → Fin 9) := finFunctionFinEquiv.trans (finFunctionFinEquiv (m := 9) (n := 3)).symm

noncomputable def t (d : D) : X := fun l => 2 * (e d l : ℝ) - 8

noncomputable def c (d : D) : Y := fun l => (d l : ℝ) / 26

lemma t_norm (d : D) : ‖t d‖ ≤ 8 :=
  (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun l => by
    have : (e d l : ℝ) ≤ 8 := by exact_mod_cast (e d l).is_le
    have : (0:ℝ) ≤ e d l := Nat.cast_nonneg _
    exact abs_le.2 (by unfold t; constructor <;> linarith)

lemma other {x : X} {d : D} (h : ‖x - t d‖ < 1) : ∀ d' ≠ d, 1 ≤ ‖x - t d'‖ := fun d' hd' => by
  by_contra! h'
  refine hd' (e.injective <| funext fun l => ?_)
  have : ‖t d' - t d‖ < 2 := by
    rw [← dist_eq_norm] at *
    linarith [dist_triangle_left (t d') (t d) x]
  have hl := abs_lt.1 ((norm_le_pi_norm _ l).trans_lt this)
  simp only [t, Pi.sub_apply] at hl
  have a : (e d l : ℝ) < e d' l + 1 := by linarith
  have b : (e d' l : ℝ) < e d l + 1 := by linarith
  norm_cast at a b
  exact Fin.ext (by omega)

lemma pick (x : X) : ∃ d, ∀ d' ≠ d, 1 ≤ ‖x - t d'‖ := by
  by_cases h : ∃ d, ‖x - t d‖ < 1
  · exact h.imp fun _ => other
  · exact ⟨0, fun d _ => not_lt.1 (not_exists.1 h d)⟩

noncomputable def Φ (g : D → X → Y) (x : X) : Y := ∑ d, g d ((10:ℝ) • x - t d)

lemma Φ_eq {g : D → X → Y} (hg : ∀ d, ContDiff ℝ 1 (g d)) (hv : ∀ d, tsupport (g d) ⊆ ball 0 1)
    {x : X} {d : D} (h : ∀ d' ≠ d, 1 ≤ ‖(10:ℝ) • x - t d'‖) :
    Φ g x = g d ((10:ℝ) • x - t d) ∧
    fderiv ℝ (Φ g) x = (10:ℝ) • fderiv ℝ (g d) ((10:ℝ) • x - t d) := by
  have out : ∀ d' ≠ d, (10:ℝ) • x - t d' ∉ tsupport (g d') := fun d' hd' h' =>
    (mem_ball_zero_iff.1 (hv d' h')).not_ge (h d' hd')
  have : fderiv ℝ (Φ g) x = ∑ d, (10:ℝ) • fderiv ℝ (g d) ((10:ℝ) • x - t d) := by
    unfold Φ
    rw [fderiv_fun_sum fun d _ => by have := (hg d).differentiable one_ne_zero; fun_prop]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [fderiv_comp_smul (f := fun z => g d (z - t d)), fderiv_comp_sub]
  rw [this]
  exact ⟨Fintype.sum_eq_single d fun d' hd' => image_eq_zero_of_notMem_tsupport (out d' hd'),
    Fintype.sum_eq_single d fun d' hd' => by rw [fderiv_of_notMem_tsupport ℝ (out d' hd'), smul_zero]⟩

lemma Φ_prop {g : D → X → Y} (hg : ∀ d, ContDiff ℝ 1 (g d)) (hv : ∀ d, tsupport (g d) ⊆ ball 0 1) :
    ContDiff ℝ 1 (Φ g) ∧ tsupport (Φ g) ⊆ closedBall 0 0.9 := by
  refine ⟨by unfold Φ; fun_prop,
    closure_minimal (Function.support_subset_iff'.2 fun z hz => ?_) isClosed_closedBall⟩
  refine Finset.sum_eq_zero fun d _ => image_eq_zero_of_notMem_tsupport fun h => ?_
  have h1 := norm_sub_norm_le ((10:ℝ) • z) (t d)
  rw [norm_smul] at h1
  rw [mem_closedBall_zero_iff] at hz
  norm_num at h1 hz
  linarith [t_norm d, mem_ball_zero_iff.1 (hv d h)]

noncomputable def β : ContDiffBump (0 : X) := ⟨0.95, 0.98, by norm_num, by norm_num⟩

noncomputable def gP (d : D) (z : X) : Y := β z • c d

noncomputable def T : ℕ → X → Y
  | 0 => Φ gP
  | n + 1 => Φ (fun _ z => (1/26 : ℝ) • T n z)

lemma gP_cd (d : D) : ContDiff ℝ 1 (gP d) := β.contDiff.smul contDiff_const

lemma gP_van (d : D) : tsupport (gP d) ⊆ ball 0 1 :=
  (tsupport_smul_subset_left _ _).trans <| β.tsupport_eq.trans_subset <|
    closedBall_subset_ball (by norm_num [β])

lemma sT_van {n : ℕ} (h : tsupport (T n) ⊆ closedBall 0 0.9) (_ : D) :
    tsupport (fun z => (1/26:ℝ) • T n z) ⊆ ball 0 1 :=
  (tsupport_smul_subset_right _ _).trans (h.trans (closedBall_subset_ball (by norm_num)))

lemma T_prop (n : ℕ) : ContDiff ℝ 1 (T n) ∧ tsupport (T n) ⊆ closedBall 0 0.9 := by
  induction n with
  | zero => exact Φ_prop gP_cd gP_van
  | succ n ih => exact Φ_prop (fun _ => ih.1.const_smul _) (sT_van ih.2)

lemma T_step {x : X} {d : D} (h : ∀ d' ≠ d, 1 ≤ ‖(10:ℝ) • x - t d'‖) (n : ℕ) :
    T (n+1) x = (1/26:ℝ) • T n ((10:ℝ) • x - t d) ∧
    fderiv ℝ (T (n+1)) x = (10/26:ℝ) • fderiv ℝ (T n) ((10:ℝ) • x - t d) := by
  have := Φ_eq (fun _ => (T_prop n).1.const_smul (1/26:ℝ)) (sT_van (T_prop n).2) h
  refine ⟨this.1, this.2.trans ?_⟩
  rw [fderiv_fun_const_smul ((T_prop n).1.differentiable one_ne_zero _), smul_smul, mul_one_div]

lemma T0 {x : X} {d : D} (h : ∀ d' ≠ d, 1 ≤ ‖(10:ℝ) • x - t d'‖) :
    T 0 x = β ((10:ℝ) • x - t d) • c d ∧
    fderiv ℝ (T 0) x = (10:ℝ) • (fderiv ℝ β ((10:ℝ) • x - t d)).smulRight (c d) := by
  have := Φ_eq gP_cd gP_van h
  exact ⟨this.1, this.2.trans (congrArg _ (fderiv_smul_const ((β.contDiff (n := 1)).differentiable one_ne_zero _) _))⟩

lemma T_good (n : ℕ) (x : X) : ∃ v : Y, ∀ w, fderiv ℝ (T n) x w ∈ ℝ ∙ v := by
  induction n generalizing x with
  | zero =>
    obtain ⟨d, hd⟩ := pick ((10:ℝ) • x)
    rw [(T0 hd).2]
    exact ⟨c d, fun w => smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _))⟩
  | succ n ih =>
    obtain ⟨d, hd⟩ := pick ((10:ℝ) • x)
    rw [(T_step hd n).2]
    exact (ih _).imp fun v h w => smul_mem _ _ (h w)

lemma T_cross : ∀ (n m : ℕ) (x : X), n < m → fderiv ℝ (T n) x = 0 ∨ fderiv ℝ (T m) x = 0
  | _, 0, _, h => nomatch h
  | 0, m + 1, x, _ => by
    obtain ⟨d, hd⟩ := pick ((10:ℝ) • x)
    rw [(T0 hd).2, (T_step hd m).2]
    by_cases hz : ‖(10:ℝ) • x - t d‖ < 0.95
    · left
      rw [(β.eventuallyEq_one_of_mem_ball (mem_ball_zero_iff.2 hz)).fderiv_eq]
      simp
    · right
      have : (10:ℝ) • x - t d ∉ tsupport (T m) := fun h => by
        linarith [mem_closedBall_zero_iff.1 ((T_prop m).2 h)]
      simp [fderiv_of_notMem_tsupport ℝ this]
  | n + 1, m + 1, x, h => by
    obtain ⟨d, hd⟩ := pick ((10:ℝ) • x)
    rw [(T_step hd n).2, (T_step hd m).2]
    rcases T_cross n m ((10:ℝ) • x - t d) (by omega) with h | h <;> simp [h]

noncomputable def F (x : X) : Y := ∑' n, T n x

lemma geo (M : ℝ) : Summable fun n : ℕ => M * (10/26:ℝ)^n :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M

lemma T_bound : ∃ M : ℝ, ∀ n x, ‖T n x‖ + ‖fderiv ℝ (T n) x‖ ≤ M * (10/26:ℝ)^n := by
  have h : HasCompactSupport (T 0) :=
    (isCompact_closedBall (0:X) 0.9).of_isClosed_subset (isClosed_tsupport _) (T_prop 0).2
  obtain ⟨M0, h0⟩ := (T_prop 0).1.continuous.bounded_above_of_compact_support h
  obtain ⟨M1, h1⟩ := ((T_prop 0).1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (h.fderiv ℝ)
  refine ⟨M0 + M1, fun n => ?_⟩
  induction n with
  | zero => exact fun x => by simpa using add_le_add (h0 x) (h1 x)
  | succ n ih =>
    intro x
    obtain ⟨d, hd⟩ := pick ((10:ℝ) • x)
    rw [(T_step hd n).1, (T_step hd n).2, norm_smul, norm_smul, pow_succ]
    norm_num
    linarith [ih ((10:ℝ) • x - t d), norm_nonneg (T n ((10:ℝ) • x - t d))]

lemma T_sum (x : X) : Summable fun n => T n x := by
  obtain ⟨M, hb⟩ := T_bound
  exact .of_norm_bounded (geo M) fun n => by linarith [hb n x, norm_nonneg (fderiv ℝ (T n) x)]

lemma F_cd : ContDiff ℝ 1 F := by
  obtain ⟨M, hb⟩ := T_bound
  refine contDiff_tsum (v := fun _ n => M * (10/26:ℝ)^n) (fun n => (T_prop n).1) (fun _ _ => geo M)
    fun k n x hk => ?_
  have : k ≤ 1 := by exact_mod_cast hk
  interval_cases k <;> simp <;> linarith [hb n x, norm_nonneg (T n x), norm_nonneg (fderiv ℝ (T n) x)]

lemma F_not_surj (x : X) : ¬ Function.Surjective (fderiv ℝ F x) := by
  obtain ⟨M, hb⟩ := T_bound
  obtain ⟨n, hn⟩ : ∃ n, fderiv ℝ F x = fderiv ℝ (T n) x := by
    unfold F
    rw [fderiv_tsum_apply (geo M) (fun n => (T_prop n).1.differentiable one_ne_zero)
      (fun n y => by linarith [hb n y, norm_nonneg (T n y)]) (T_sum 0)]
    by_cases h : ∃ n, fderiv ℝ (T n) x ≠ 0
    · obtain ⟨n, hn⟩ := h
      exact ⟨n, tsum_eq_single n fun m hm => hm.lt_or_gt.elim
        (fun l => (T_cross m n x l).resolve_right hn) fun l => (T_cross n m x l).resolve_left hn⟩
    · push Not at h
      exact ⟨0, by simp [h]⟩
  obtain ⟨v, hv⟩ := T_good n x
  rw [hn]
  intro hs
  have : ⊤ ≤ ℝ ∙ v := fun y _ => by
    obtain ⟨w, rfl⟩ := hs y
    exact hv w
  have := (finrank_mono this).trans (finrank_span_le_card _)
  simp at this

lemma F_self {x : X} {d : D} (h : ‖(10:ℝ) • x - t d‖ ≤ 0.9) :
    F x = c d + (1/26:ℝ) • F ((10:ℝ) • x - t d) := by
  have hd := other (h.trans_lt (by norm_num))
  unfold F
  rw [(T_sum x).tsum_eq_zero_add, (T0 hd).1,
    β.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (h.trans (by norm_num [β]))), one_smul,
    ← tsum_const_smul'']
  exact congrArg _ (tsum_congr fun n => (T_step hd n).1)

lemma cov {y : Y} (hy : y ∈ Icc 0 1) : ∃ d, (26:ℝ) • (y - c d) ∈ Icc (0:Y) 1 := by
  have h l : ⌊26 * y l⌋₊ < 27 := Nat.lt_succ_of_le <| Nat.floor_le_of_le <| by
    push_cast; linarith [show y l ≤ 1 from hy.2 l]
  refine ⟨fun l => ⟨_, h l⟩, fun l => ?_, fun l => ?_⟩
  · have := Nat.floor_le (show 0 ≤ 26 * y l by linarith [show 0 ≤ y l from hy.1 l])
    simp [c]; linarith
  · have := Nat.lt_floor_add_one (26 * y l)
    simp [c]; linarith

lemma approx (N : ℕ) : ∀ y ∈ Icc (0:Y) 1, ∃ x : X, ‖x‖ ≤ 0.9 ∧ ‖F x - y‖ ≤ (‖F 0‖ + 1) * (1/26:ℝ)^N := by
  induction N with
  | zero =>
    intro y hy
    have : ‖y‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
      abs_le.2 ⟨le_trans (by norm_num) (hy.1 i), hy.2 i⟩
    exact ⟨0, by norm_num, by linarith [norm_sub_le (F 0) y]⟩
  | succ N ih =>
    intro y hy
    obtain ⟨d, hd⟩ := cov hy
    obtain ⟨x, hx, hF⟩ := ih _ hd
    have he : (10:ℝ) • (1/10:ℝ) • (x + t d) - t d = x := by module
    refine ⟨(1/10:ℝ) • (x + t d), ?_, ?_⟩
    · rw [norm_smul]; norm_num; linarith [norm_add_le x (t d), t_norm d]
    · rw [F_self (by rwa [he]), he,
        show c d + (1/26:ℝ) • F x - y = (1/26:ℝ) • (F x - (26:ℝ) • (y - c d)) by module,
        norm_smul, pow_succ]
      norm_num; linarith

lemma S_sub : Icc 0 1 ⊆ F '' closedBall (0:X) 0.9 := fun y hy => by
  rw [← ((isCompact_closedBall _ _).image F_cd.continuous).isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (‖F 0‖ + 1) by positivity)
    (show (1/26:ℝ) < 1 by norm_num)
  obtain ⟨x, hx, hF⟩ := approx N y hy
  refine ⟨F x, mem_image_of_mem F (mem_closedBall_zero_iff.2 hx), ?_⟩
  rw [dist_comm, dist_eq_norm]
  rw [lt_div_iff₀' (by positivity)] at hN
  exact hF.trans_lt hN

end OMA.Mo88739Aux

open OMA.Mo88739Aux Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_88739.main) := by
  intro hmain
  let e3 := EuclideanSpace.equiv (Fin 3) ℝ
  let e2 := EuclideanSpace.equiv (Fin 2) ℝ
  have hG : ContDiff ℝ 1 (e2.symm ∘ F ∘ e3) := e2.symm.contDiff.comp (F_cd.comp e3.contDiff)
  let V := e2 ⁻¹' univ.pi fun _ => Ioo 0 1
  have hV : IsOpen V := (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo).preimage e2.continuous
  have hVr : V ⊆ range (e2.symm ∘ F ∘ e3) := fun y hy => by
    obtain ⟨x, -, hx⟩ := S_sub ⟨fun i => (hy i trivial).1.le, fun i => (hy i trivial).2.le⟩
    exact ⟨e3.symm x, by simp [hx]⟩
  obtain ⟨x, -, hs⟩ := hmain _ V _ (hV.preimage hG.continuous) hV
    (((univ_pi_nonempty_iff.2 fun _ => nonempty_Ioo.2 one_pos).preimage e2.surjective).preimage' hVr)
    hG.contDiffOn (image_preimage_eq_of_subset hVr)
  rw [e2.symm.comp_fderiv, e3.comp_right_fderiv] at hs
  refine F_not_surj (e3 x) fun w => ?_
  obtain ⟨u, hu⟩ := hs (e2.symm w)
  exact ⟨e3 u, e2.symm.injective hu⟩
