import OMAStatements.S_mo_109237_c2

open scoped ContDiff Topology
open Metric Asymptotics Filter
namespace OMA.S_mo_109237_c2
noncomputable section

variable {D : Set V}

private def colMap (J : Table) (w : Word) (x : V) : V →L[ℝ] V :=
  ∑ i : Fin 3, (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).smulRight (J (i :: w) x)

private lemma col_apply (J : Table) (w : Word) (x v : V) :
    colMap J w x v = ∑ i, v i • J (i :: w) x := by
  unfold colMap
  rw [sum_apply]
  rfl

private lemma col_basis (J : Table) (w : Word) (x : V) (i : Fin 3) :
    colMap J w x (basisVec i) = J (i :: w) x := by
  rw [col_apply, Finset.sum_eq_single i]
  · simp [basisVec]
  · intro j _ hji
    simp [basisVec, Pi.single_eq_of_ne hji]
  · simp

private def jets (s : V → V) : Table
  | [] => s
  | i :: w => fun x => fderiv ℝ (jets s w) x (basisVec i)

private lemma jet_deriv (hD : IsOpen D) {s : V → V} (hs : ContDiffOn ℝ ∞ s D)
    (w : Word) (x : D) : HasFDerivAt (jets s w) (colMap (jets s) w x) x.val := by
  have smooth : ContDiffOn ℝ ∞ (jets s w) D := by
    induction w with
    | nil => exact hs
    | cons i w ih =>
      exact ((contDiffOn_infty_iff_fderiv_of_isOpen hD).mp ih).2.clm_apply contDiffOn_const
  have he : colMap (jets s) w x = fderiv ℝ (jets s w) x := by
    apply ContinuousLinearMap.ext
    intro v
    rw [col_apply]
    change (∑ i, v i • fderiv ℝ (jets s w) x (basisVec i)) = _
    simp only [← map_smul, ← map_sum]
    congr 1
    ext j
    simp [Finset.sum_apply, basisVec, Pi.single_apply]
  rw [he]
  exact (((contDiffOn_infty_iff_fderiv_of_isOpen hD).mp smooth).1 x x.property
    |>.differentiableAt (hD.mem_nhds x.property)).hasFDerivAt

private lemma closed_pass (A : V → V) (m : D → Pos) (δ : Word → D → Pos → Pos)
    (t : Test D) : IsClosed {J : Table | passes A m δ t J} := by
  obtain ⟨x,y,w,ε⟩ := t
  unfold passes
  dsimp only
  rw [Set.ofPred_and, Set.ofPred_and]
  refine (isClosed_le continuous_const ?_).inter (IsClosed.inter ?_ ?_)
  · unfold density
    fun_prop
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (by fun_prop) (by fun_prop)
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const

private lemma glue {A : V → V} (h : finiteCriterion D A) :
    ∃ (m : D → Pos) (δ : Word → D → Pos → Pos) (J : Table), ∀ t, passes A m δ t J := by
  classical
  obtain ⟨R,m,δ,_,hf⟩ := h
  let K : Set Table := {J | ∀ w x, J w x ∈ closedBall (0 : V) (R w x)}
  have hk : IsCompact K :=
    isCompact_pi_infinite fun w => isCompact_pi_infinite fun x => isCompact_closedBall _ _
  let C : Finset (Test D) → Set Table := fun F =>
    K ∩ ⋂ t ∈ F, {J | passes A m δ t J}
  have hc (F) : IsClosed (C F) :=
    hk.isClosed.inter (isClosed_iInter fun t => isClosed_iInter fun _ => closed_pass A m δ t)
  have monoC : Antitone C := by
    intro F G hFG J hJ
    exact ⟨hJ.1, Set.mem_iInter₂.mpr fun t ht => Set.mem_iInter₂.mp hJ.2 t (hFG ht)⟩
  have hn (F) : (C F).Nonempty := by
    obtain ⟨J,hJ,hp⟩ := hf F
    exact ⟨J,hJ,Set.mem_iInter₂.mpr hp⟩
  obtain ⟨J,hJ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
    (fun F G => ⟨F ⊔ G, monoC le_sup_left, monoC le_sup_right⟩) hn
    (fun F => hk.of_isClosed_subset (hc F) Set.inter_subset_left) hc
  exact ⟨m,δ,J,fun t => Set.mem_iInter₂.mp (Set.mem_iInter.mp hJ {t}).2 t (by simp)⟩

private lemma smooth_table (hD : IsOpen D) (J : Table)
    (h : ∀ w x, x ∈ D → HasFDerivAt (J w) (colMap J w x) x) :
    ContDiffOn ℝ ∞ (J []) D := by
  have aux (n : ℕ) (w : Word) : ContDiffOn ℝ n (J w) D := by
    induction n generalizing w with
    | zero =>
      rw [Nat.cast_zero, contDiffOn_zero]
      exact fun x hx => (h w x hx).continuousAt.continuousWithinAt
    | succ n ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hD]
      refine ⟨fun x hx => (h w x hx).differentiableAt.differentiableWithinAt,
        fun hn => by simp at hn, ?_⟩
      have hc : ContDiffOn ℝ n (colMap J w) D := by
        unfold colMap
        apply ContDiffOn.sum
        intro i _
        exact contDiffOn_const.smulRight (ih (i :: w))
      exact hc.congr fun x hx => (h w x hx).fderiv
  exact contDiffOn_infty.mpr fun n => aux n []

end
end OMA.S_mo_109237_c2

open OMA.S_mo_109237_c2

theorem OMA.solution : type_of% @OMA.S_mo_109237_c2.main := by
  intro D A hD _ _ _
  constructor
  · rintro ⟨s,hs,hclosed,hne⟩
    have rad (w : Word) (x : D) (ε : Pos) :
        ∃ r : Pos, ∀ y : V, dist y x.val < r.val →
          ‖jets s w y - jets s w x - colMap (jets s) w x (y - x.val)‖ ≤
            ε.val * ‖y - x.val‖ := by
      obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp
        (isLittleO_iff.mp (jet_deriv hD hs w x).isLittleO ε.property)
      exact ⟨⟨r,hr⟩, fun _ hy => he hy⟩
    choose δ hd using rad
    refine ⟨fun w x => ‖jets s w x‖, fun x => ⟨|density A x (s x)|,
      abs_pos.mpr (hne x x.property)⟩, δ, fun _ _ => norm_nonneg _, fun F =>
      ⟨jets s, fun w x => by simp [mem_closedBall], ?_⟩⟩
    rintro ⟨x,y,w,ε⟩ _
    refine ⟨le_rfl, hclosed x x.property, fun hy => ?_⟩
    simpa only [col_apply] using hd w x ε y hy
  · intro hf
    obtain ⟨m,δ,J,hp⟩ := glue hf
    have hd (w : Word) (x : V) (hx : x ∈ D) : HasFDerivAt (J w) (colMap J w x) x := by
      apply HasFDerivAt.of_isLittleO
      rw [isLittleO_iff]
      intro c hc
      let ε : Pos := ⟨c,hc⟩
      let u : D := ⟨x,hx⟩
      filter_upwards [hD.mem_nhds hx, ball_mem_nhds x (δ w u ε).property] with y hy hxy
      rw [col_apply]
      exact (hp (u,⟨y,hy⟩,w,ε)).2.2 hxy
    have base (x : D) := hp (x,x,[],⟨1,one_pos⟩)
    refine ⟨J [], smooth_table hD J hd, ?_, ?_⟩
    · intro x hx i j
      rw [(hd [] x hx).fderiv, col_basis, col_basis]
      exact (base ⟨x,hx⟩).2.1 i j
    · intro x hx
      exact abs_pos.mp ((m ⟨x,hx⟩).property.trans_le (base ⟨x,hx⟩).1)
