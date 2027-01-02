import OMAStatements.S_mo_333425_c2

open OMA.S_mo_333425_c2
open scoped Manifold ContDiff RealInnerProductSpace NNReal Topology
open Set Metric Filter

noncomputable section

namespace OMA.S_mo_333425_c2

private def cut : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩

private def field (P Q : Coeff) (u : E) : E :=
  cut u • (⟪u, u⟫ • horizontal P Q u - ⟪u, horizontal P Q u⟫ • u)

private lemma tangent (P Q : Coeff) (u : E) : ⟪u, field P Q u⟫ = 0 := by
  simp [field, inner_smul_right, inner_sub_right, mul_comm]

private lemma onSphere (P Q : Coeff) (x : S) : field P Q x = compactification P Q x := by
  have hx : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hc : cut x = 1 := cut.one_of_mem_closedBall (show dist (x : E) 0 ≤ 1 by simp [hx])
  simp [field, compactification, hc, hx]

private lemma smoothHomog (a : Coeff) : ContDiff ℝ 1 (homog a) := by
  have h (i : Fin 3) : ContDiff ℝ 1 (fun u : E => u i) :=
    (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff
  unfold homog
  fun_prop

private lemma smoothField (P Q : Coeff) : ContDiff ℝ 1 (field P Q) := by
  have h : ContDiff ℝ 1 (horizontal P Q) :=
    ((smoothHomog P).smul contDiff_const).add ((smoothHomog Q).smul contDiff_const)
  exact cut.contDiff.smul (((contDiff_id.inner ℝ contDiff_id).smul h).sub
    ((contDiff_id.inner ℝ h).smul contDiff_id))

private lemma compactField (P Q : Coeff) : HasCompactSupport (field P Q) := by
  rw [hasCompactSupport_iff_eventuallyEq]
  filter_upwards [hasCompactSupport_iff_eventuallyEq.mp cut.hasCompactSupport] with u hu
  change cut u = 0 at hu
  simp [field, hu]

private lemma fieldLip (P Q : Coeff) : ∃ K, LipschitzWith K (field P Q) :=
  ContDiff.lipschitzWith_of_hasCompactSupport (compactField P Q) (smoothField P Q) one_ne_zero

/- 截断场有全局界，可在每个有限时间窗上对所有球面初值同时应用 Picard–Lindelöf。 -/
private lemma window (P Q : Coeff) (R : ℝ) (hR : 0 < R) :
    ∃ a : S × ℝ → E, ContinuousOn a (univ ×ˢ Ioo (-R) R) ∧
      ∀ x : S, a (x, 0) = x ∧ ∀ t ∈ Ioo (-R) R,
        HasDerivAt (fun r => a (x, r)) (field P Q (a (x, t))) t := by
  obtain ⟨K, hK⟩ := fieldLip P Q
  obtain ⟨C, hC⟩ := (compactField P Q).exists_bound_of_continuous (smoothField P Q).continuous
  let L : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  let A : ℝ≥0 := ⟨L * R + 2, by positivity⟩
  let t₀ : Icc (-R) R := ⟨0, neg_nonpos.mpr hR.le, hR.le⟩
  have hpl : IsPicardLindelof (fun _ => field P Q) t₀ 0 A 2 L K := by
    refine ⟨fun _ _ => hK.lipschitzOnWith, fun _ _ => continuousOn_const,
      fun _ _ u _ => (hC u).trans (le_max_left C 0), ?_⟩
    simp [t₀]
    change (L : ℝ) * R ≤ L * R + 2 - 2
    rw [add_sub_cancel_right]
  obtain ⟨b, hb, hc⟩ := hpl.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hx (x : S) : (x : E) ∈ closedBall (0 : E) (↑(2 : ℝ≥0) : ℝ) := by
    rw [mem_closedBall, mem_sphere.mp x.property]
    norm_num
  refine ⟨fun p => b (p.1, p.2), ?_, fun x => ⟨(hb x (hx x)).1, fun t ht => ?_⟩⟩
  · exact hc.comp (continuous_subtype_val.comp continuous_fst |>.prodMk continuous_snd
      |>.continuousOn) (fun p hp => ⟨hx p.1, Ioo_subset_Icc_self hp.2⟩)
  · exact ((hb x (hx x)).2 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

private lemma globalCurves (P Q : Coeff) :
    ∃ a : S × ℝ → E, Continuous a ∧
      ∀ x : S, a (x, 0) = x ∧ ∀ t : ℝ,
        HasDerivAt (fun r => a (x, r)) (field P Q (a (x, t))) t := by
  obtain ⟨K, hK⟩ := fieldLip P Q
  let R (s : ℝ) := |s| + 1
  have pos (s : ℝ) : 0 < R s := by unfold R; positivity
  have mem (s : ℝ) : s ∈ Ioo (-(R s)) (R s) :=
    abs_lt.mp (lt_add_one _)
  choose b hc hb using fun s => window P Q (R s) (pos s)
  let a (p : S × ℝ) := b p.2 p
  have eq (s : ℝ) (x : S) (t : ℝ) (ht : t ∈ Ioo (-(R s)) (R s)) :
      a (x,t) = b s (x,t) := by
    let T := min (R t) (R s)
    have hp : 0 < T := lt_min (pos t) (pos s)
    have h₁ : Ioo (-T) T ⊆ Ioo (-(R t)) (R t) :=
      Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
    have h₂ : Ioo (-T) T ⊆ Ioo (-(R s)) (R s) :=
      Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
    exact ODE_solution_unique_of_mem_Ioo (s := fun _ => univ) (v := fun _ => field P Q)
      (f := fun u => b t (x,u)) (g := fun u => b s (x,u))
      (fun _ _ => hK.lipschitzOnWith) (show (0 : ℝ) ∈ Ioo (-T) T from ⟨neg_lt_zero.mpr hp, hp⟩)
      (fun u hu => ⟨(hb t x).2 u (h₁ hu), trivial⟩)
      (fun u hu => ⟨(hb s x).2 u (h₂ hu), trivial⟩)
      ((hb t x).1.trans (hb s x).1.symm)
      (abs_lt.mp (lt_min (abs_lt.mpr (mem t)) (abs_lt.mpr ht)))
  refine ⟨a, continuous_iff_continuousAt.mpr ?_, fun x => ⟨(hb 0 x).1, fun t => ?_⟩⟩
  · rintro ⟨x,t⟩
    have hn : univ ×ˢ Ioo (-(R t)) (R t) ∈ 𝓝 (x,t) :=
      (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, mem t⟩
    apply ((hc t).continuousAt hn).congr_of_eventuallyEq
    filter_upwards [hn] with p hp using eq t p.1 p.2 hp.2
  · apply ((hb t x).2 t (mem t)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds (mem t)] with u hu using eq t x u hu

private lemma uniqueCurve {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {v : V → V} {K : ℝ≥0} (hv : LipschitzWith K v) {f g : ℝ → V}
    (hf : ∀ t, HasDerivAt f (v (f t)) t) (hg : ∀ t, HasDerivAt g (v (g t)) t)
    (h : f 0 = g 0) : f = g :=
  ODE_solution_unique_univ (s := fun _ => univ) (v := fun _ => v)
    (fun _ => hv.lipschitzOnWith) (fun t => ⟨hf t, trivial⟩) (fun t => ⟨hg t, trivial⟩) h

private lemma baseFlow (P Q : Coeff) :
    ∃ ψ : Flow ℝ S, ∀ (x : S) (t : ℝ),
      HasDerivAt (fun u => (ψ u x : E)) (field P Q (ψ t x)) t := by
  obtain ⟨a, hc, ha⟩ := globalCurves P Q
  have stays (x : S) (t : ℝ) : a (x,t) ∈ sphere (0 : E) 1 := by
    have h (s : ℝ) : HasDerivAt (fun r => ‖a (x,r)‖ ^ 2) 0 s := by
      simpa only [tangent, mul_zero] using ((ha x).2 s).norm_sq
    have he := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt)
      (fun s => (h s).deriv) t 0
    rw [(ha x).1, mem_sphere_zero_iff_norm.mp x.property] at he
    rw [mem_sphere_zero_iff_norm]
    nlinarith [norm_nonneg (a (x,t))]
  let ψ (t : ℝ) (x : S) : S := ⟨a (x,t), stays x t⟩
  have h₀ (x : S) : ψ 0 x = x := Subtype.ext (ha x).1
  have hadd (t s : ℝ) (x : S) : ψ (t+s) x = ψ t (ψ s x) := by
    obtain ⟨K, hK⟩ := fieldLip P Q
    have hu := uniqueCurve hK (f := fun u => a (x,u+s)) (g := fun u => a (ψ s x,u))
      (fun u => ((ha x).2 (u+s)).comp_add_const u s) (ha (ψ s x)).2
      (by rw [zero_add, (ha (ψ s x)).1])
    exact Subtype.ext (congrFun hu t)
  exact ⟨⟨ψ, (hc.comp continuous_swap).subtype_mk _, hadd, h₀⟩, fun x => (ha x).2⟩


private def liftFlow (ψ : Flow ℝ S) : Flow ℝ M where
  toFun t p := (ψ t p.1, Circle.exp t * p.2)
  cont' := by
    change Continuous (fun p : ℝ × M => (ψ p.1 p.2.1, Circle.exp p.1 * p.2.2))
    exact (ψ.continuous continuous_fst continuous_snd.fst).prodMk
      (((contMDiff_circleExp (m := ∞)).continuous.comp continuous_fst).mul continuous_snd.snd)
  map_add' t s p := by simp [ψ.map_add, Circle.exp_add, mul_assoc]
  map_zero' p := by simp

private lemma rotation (z : Circle) (t : ℝ) :
    HasDerivAt (fun u => (↑(Circle.exp u * z) : ℂ))
      (Complex.I * (↑(Circle.exp t * z) : ℂ)) t := by
  have hd := (((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).cexp).mul_const (z : ℂ)
  simpa only [Circle.coe_mul, Circle.coe_exp, Complex.ofReal_one, mul_one,
    mul_assoc, mul_left_comm, mul_comm] using hd

private lemma angularLip : LipschitzWith 1 (fun z : ℂ => Complex.I * z) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp [dist_eq_norm, ← mul_sub]

private lemma flowUnique {P Q : Coeff} {Φ Ψ : Flow ℝ M}
    (hΦ : Generates P Q Φ) (hΨ : Generates P Q Ψ) : Ψ = Φ := by
  obtain ⟨K, hK⟩ := fieldLip P Q
  apply Flow.ext
  intro t p
  apply Prod.ext
  · have h := uniqueCurve hK (f := fun s => ((Ψ s p).1 : E)) (g := fun s => ((Φ s p).1 : E))
      (fun s => by rw [onSphere]; exact (hΨ p s).1)
      (fun s => by rw [onSphere]; exact (hΦ p s).1) (by simp)
    exact Subtype.ext (congrFun h t)
  · have h := uniqueCurve angularLip (f := fun s => ((Ψ s p).2 : ℂ))
      (g := fun s => ((Φ s p).2 : ℂ)) (fun s => (hΨ p s).2) (fun s => (hΦ p s).2) (by simp)
    exact Subtype.ext (congrFun h t)

private def coords : Trivialization := Diffeomorph.refl ((𝓡 2).prod (𝓡 1)) M ∞

private lemma connectedLeaf (z : Circle) : IsConnected (leaf coords z) := by
  have : ConnectedSpace S := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [E])) (0 : E) zero_le_one)
  have he : leaf coords z = range (fun x : S => (x,z)) := by
    ext p
    change p.2 = z ↔ ∃ x : S, (x,z) = p
    exact ⟨fun h => ⟨p.1, by rw [← h]⟩, fun ⟨_,h⟩ => (congrArg Prod.snd h).symm⟩
  rw [he]
  exact isConnected_range (continuous_id.prodMk continuous_const)

private lemma transport (ψ : Flow ℝ S) (t : ℝ) (z : Circle) :
    liftFlow ψ t '' leaf coords z = leaf coords (Circle.exp t * z) := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact congrArg (Circle.exp t * ·) (show q.2 = z from hq)
  · intro hp
    change p.2 = Circle.exp t * z at hp
    refine ⟨(ψ (-t) p.1, z), rfl, ?_⟩
    change (ψ t (ψ (-t) p.1), Circle.exp t * z) = p
    rw [← ψ.map_add, add_neg_cancel, ψ.map_zero_apply, ← hp]

end OMA.S_mo_333425_c2

theorem OMA.solution : type_of% @OMA.S_mo_333425_c2.main := by
  intro P Q
  obtain ⟨ψ, hψ⟩ := baseFlow P Q
  have hg : Generates P Q (liftFlow ψ) := by
    intro p t
    refine ⟨?_, rotation p.2 t⟩
    rw [← onSphere]
    exact hψ p.1 t
  refine ⟨liftFlow ψ, hg, fun _ h => flowUnique hg h, coords, connectedLeaf, ?_, transport ψ⟩
  intro p
  exact ((hg p 0).2.deriv.trans_ne
    (mul_ne_zero Complex.I_ne_zero (Circle.coe_ne_zero _)))

end
