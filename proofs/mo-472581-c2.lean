import OMAStatements.S_mo_472581_c2
open OMA.S_mo_472581_c2
open scoped ContDiff
open Set Metric Filter Topology
noncomputable section
namespace Interpolation
variable {n k : ℕ}

private theorem necessary (P : Fin k → Space n → ℝ) (f : Space n → ℝ)
    (g : Target k → ℝ) (hg : ContDiff ℝ ∞ g) (hf : ∀ x, f x = g (fun i => P i x)) :
    finiteTest P f := by
  let J : Jets k := fun m => iteratedFDeriv ℝ m g
  have hd (m : ℕ) : Differentiable ℝ (J m) :=
    hg.differentiable_iteratedFDeriv (m := m) (by exact_mod_cast ENat.natCast_lt_top m)
  have hb (m r : ℕ) := (isCompact_closedBall (0 : Target k) ((r : ℝ) + 1)).exists_bound_of_continuousOn
    (hd m).continuous.continuousOn
  choose B hB using hb
  let M := fun m r => max 0 (max (B m r) (B (m+2) r))
  refine ⟨M, fun m r => le_max_left _ _, fun S T => ⟨J, ?_, ?_, ?_⟩⟩
  · intro m a
    apply le_trans (hB m ⌈‖a‖⌉₊ a ?_) ((le_max_left _ _).trans (le_max_right _ _))
    rw [mem_closedBall, dist_zero_right]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  · intro x _
    exact (hf x).symm
  · rintro _ _ m a b rfl hab
    let r := ⌈‖a‖⌉₊
    let D := closedBall a ‖b - a‖
    have cv : Convex ℝ D := convex_closedBall _ _
    have ha : a ∈ D := mem_closedBall_self (norm_nonneg _)
    have hb' : b ∈ D := by simp [D, dist_eq_norm]
    have bound (z : Target k) (hz : z ∈ D) : ‖fderiv ℝ (J (m+1)) z‖ ≤ M m r := by
      rw [show J (m+1) = iteratedFDeriv ℝ (m+1) g from rfl, norm_fderiv_iteratedFDeriv]
      apply le_trans (hB (m+2) r z ?_) ((le_max_right _ _).trans (le_max_right _ _))
      rw [mem_closedBall, dist_zero_right]
      have hz' : ‖z - a‖ ≤ ‖b - a‖ := by simpa [D, dist_eq_norm] using hz
      have har : ‖a‖ ≤ (r : ℝ) := Nat.le_ceil _
      linarith [norm_sub_norm_le z a]
    apply cv.norm_image_sub_le_of_norm_fderiv_le' (f := J m) (fun z _ => hd m z) _ ha hb'
    intro z hz
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) => Target k) ℝ
    change ‖e (J (m+1) z) - e (J (m+1) a)‖ ≤ _
    have he := e.isometry.dist_eq (J (m+1) z) (J (m+1) a)
    simp only [dist_eq_norm] at he
    refine he.le.trans ?_
    have hz' : ‖z - a‖ ≤ ‖b - a‖ := by simpa [D, dist_eq_norm] using hz
    exact (cv.norm_image_sub_le_of_norm_fderiv_le (fun y _ => hd (m+1) y) bound ha hz).trans
      (mul_le_mul_of_nonneg_left hz' (le_max_left _ _))

private theorem tensorFD (k m : ℕ) : FiniteDimensional ℝ (Tensor k m) := by
  induction m with
  | zero => exact (continuousMultilinearCurryFin0 ℝ (Target k) ℝ).symm.toLinearEquiv.finiteDimensional
  | succ m ih =>
    let _ := ih
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) => Target k) ℝ).symm.toLinearEquiv.finiteDimensional

private theorem closed_all {X : Type} {I : Sort*} [TopologicalSpace X] {R : X → I → Prop}
    (h : ∀ i, IsClosed {x | R x i}) : IsClosed {x | ∀ i, R x i} := by
  rw [show {x | ∀ i, R x i} = ⋂ i, {x | R x i} by ext; simp]
  exact isClosed_iInter h


private theorem sufficient (P : Fin k → Space n → ℝ) (f : Space n → ℝ)
    (h : finiteTest P f) :
    ∃ g : Target k → ℝ, ContDiff ℝ ∞ g ∧ ∀ x, f x = g (fun i => P i x) := by
  classical
  obtain ⟨M, hM, ht⟩ := h
  let K : Set (Jets k) := {J | ∀ m a, ‖J m a‖ ≤ M m ⌈‖a‖⌉₊}
  have hc : IsCompact K := by
    let B (m : ℕ) (a : Target k) := closedBall (0 : Tensor k m) (M m ⌈‖a‖⌉₊)
    have eq : K = Set.pi univ (fun m => Set.pi univ (B m)) := by
      ext J
      simp [K, Set.mem_pi, B, mem_closedBall]
    rw [eq]
    apply isCompact_univ_pi
    intro m
    have := tensorFD k m
    exact isCompact_univ_pi fun a => isCompact_closedBall _ _
  let C (i : Finset (Space n) × Finset (ℕ × Target k × Target k)) : Set (Jets k) :=
    K ∩ ({J | ∀ x ∈ i.1, J 0 (fun j => P j x) 0 = f x} ∩
      {J | ∀ t ∈ i.2, ∀ m a b, t = (m,a,b) → ‖b - a‖ ≤ 1 →
        ‖J m b - J m a - slope J m a (b - a)‖ ≤ M m ⌈‖a‖⌉₊ * ‖b - a‖ * ‖b - a‖})
  have ev (m : ℕ) (a : Target k) : Continuous (fun J : Jets k => J m a) :=
    (continuous_apply a).comp (continuous_apply m)
  have cl (i) : IsClosed (C i) := by
    refine hc.isClosed.inter (IsClosed.inter ?_ ?_)
    · refine closed_all fun x => closed_all fun _ => isClosed_eq ?_ continuous_const
      exact (continuousMultilinearCurryFin0 ℝ (Target k) ℝ).continuous.comp (ev 0 _)
    · refine closed_all fun t => closed_all fun _ => closed_all fun m =>
        closed_all fun a => closed_all fun b => closed_all fun _ => closed_all fun _ =>
          isClosed_le ?_ continuous_const
      exact (((ev m b).sub (ev m a)).sub
        (((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) => Target k) ℝ).continuous.comp
          (ev (m+1) a)).clm_apply continuous_const)).norm
  have dir : Directed (· ⊇ ·) C := by
    have mono : Antitone C := by
      intro i j hij J hJ
      exact ⟨hJ.1, fun x hx => hJ.2.1 x (hij.1 hx), fun t ht' => hJ.2.2 t (hij.2 ht')⟩
    exact fun i j => ⟨i ⊔ j, mono le_sup_left, mono le_sup_right⟩
  obtain ⟨J, hJ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C dir
    (fun i => ht i.1 i.2) (fun i => hc.of_isClosed_subset (cl i) inter_subset_left) cl
  have allC := mem_iInter.mp hJ
  have deriv (m : ℕ) (a : Target k) : HasFDerivAt (J m) (slope J m a) a := by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have aux : Continuous (fun b : Target k => M m ⌈‖a‖⌉₊ * ‖b - a‖) := by fun_prop
    have small := aux.continuousAt (x := a) |>.eventually
      (gt_mem_nhds (show M m ⌈‖a‖⌉₊ * ‖a - a‖ < ε by simpa using hε))
    filter_upwards [small, ball_mem_nhds a zero_lt_one] with b hb hb'
    have near : ‖b - a‖ ≤ 1 := by simpa [mem_ball, dist_eq_norm] using
      (show dist b a ≤ 1 from le_of_lt hb')
    exact ((allC (∅, {(m,a,b)})).2.2 _ (Finset.mem_singleton_self _) m a b rfl near).trans
      (mul_le_mul_of_nonneg_right (le_of_lt hb) (norm_nonneg _))
  let g := fun a => J 0 a 0
  have eq (m : ℕ) : iteratedFDeriv ℝ m g = J m := by
    induction m with
    | zero =>
      funext a
      exact (continuousMultilinearCurryFin0 ℝ (Target k) ℝ).symm_apply_apply (J 0 a)
    | succ m ih =>
      rw [iteratedFDeriv_succ_eq_comp_left, ih]
      funext a
      rw [Function.comp_apply, (deriv m a).fderiv]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) => Target k) ℝ).symm_apply_apply _
  refine ⟨g, contDiff_of_differentiable_iteratedFDeriv ?_, fun x =>
    ((allC ({x}, ∅)).2.1 x (Finset.mem_singleton_self _)).symm⟩
  intro m _
  rw [eq m]
  exact fun a => (deriv m a).differentiableAt

private theorem polynomial (Q : Fin k → Space n → ℝ) (p : Space n → ℝ)
    (hp : p ∈ Algebra.adjoin ℝ (range Q)) :
    ∃ g : Target k → ℝ, ContDiff ℝ ∞ g ∧ ∀ x, p x = g (fun i => Q i x) := by
  induction hp using Algebra.adjoin_induction with
  | mem p h =>
    obtain ⟨i, rfl⟩ := h
    exact ⟨fun y => y i, by fun_prop, fun _ => rfl⟩
  | algebraMap r => exact ⟨fun _ => r, contDiff_const, fun _ => rfl⟩
  | add p q _ _ ih jh =>
    obtain ⟨u, hu, eu⟩ := ih
    obtain ⟨v, hv, ev⟩ := jh
    exact ⟨fun y => u y + v y, hu.add hv, fun x => congrArg₂ (· + ·) (eu x) (ev x)⟩
  | mul p q _ _ ih jh =>
    obtain ⟨u, hu, eu⟩ := ih
    obtain ⟨v, hv, ev⟩ := jh
    exact ⟨fun y => u y * v y, hu.mul hv, fun x => congrArg₂ (· * ·) (eu x) (ev x)⟩
end Interpolation

open Interpolation
theorem OMA.solution : type_of% @OMA.S_mo_472581_c2.main := by
  intro n k G _ E _ Q hQ
  constructor
  · intro h
    refine ⟨k, Q, hQ, fun f hf hi => ?_⟩
    obtain ⟨g, hg, he⟩ := h f hf hi
    exact necessary Q f g hg he
  · rintro ⟨l, P, hP, ht⟩ f hf hi
    obtain ⟨g, hg, he⟩ := sufficient P f (ht f hf hi)
    have hp (i : Fin l) : P i ∈ Algebra.adjoin ℝ (range Q) :=
      (hQ _).mpr ((hP _).mp (Algebra.subset_adjoin (mem_range_self i)))
    choose u hu eu using fun i => polynomial Q (P i) (hp i)
    refine ⟨g ∘ (fun y i => u i y), hg.comp (contDiff_pi.mpr hu), fun x => ?_⟩
    exact (he x).trans (congrArg g (funext fun i => eu i x))
