import OMAStatements.S_mo_303140_c2

open NormedSpace Topology Set OMA.S_mo_303140_c2

namespace Witt

section RealAlgebra

variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

private lemma expUnit_zero : expUnit (0 : A) = 1 :=
  Units.ext exp_zero

private lemma expUnit_add (x y : A) : expUnit (x + y) = expUnit x * expUnit y := by
  let : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  exact Units.ext exp_add

private lemma expUnit_neg (x : A) : expUnit (-x) = (expUnit x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← expUnit_add, neg_add_cancel, expUnit_zero]

private noncomputable def tangent (x : A) : A ≃L[ℝ] A :=
  ContinuousLinearEquiv.smulLeft (expUnit x)

private lemma derivative (x : A) :
    HasStrictFDerivAt exp (tangent x : A →L[ℝ] A) x := by
  have h : (tangent x : A →L[ℝ] A) = exp x • (1 : A →L[ℝ] A) := by
    ext y
    rfl
  rw [h]
  exact hasStrictFDerivAt_exp

/-- 由逆函数定理，周期子群离散，指数映射的像是开子群。每条纤维恰为周期子群的陪集。 -/
theorem covering : IsCoveringMap (expUnit (A := A)) := by
  let p := expUnit (A := A)
  have op : IsOpenMap p :=
    Units.isOpenEmbedding_val.isOpenMap_iff.mpr
      (isOpenMap_of_hasStrictFDerivAt_equiv (f' := tangent) derivative)
  have cont : Continuous p :=
    Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
      (continuous_iff_continuousAt.mpr fun x => (derivative x).continuousAt)
  let H : AddSubgroup A :=
    { carrier := {x | p x = 1}
      zero_mem' := expUnit_zero
      add_mem' := fun {a b} ha hb => (expUnit_add a b).trans (by rw [show expUnit a = 1 from ha,
        show expUnit b = 1 from hb, one_mul])
      neg_mem' := fun {a} ha => (expUnit_neg a).trans (by rw [show expUnit a = 1 from ha, inv_one]) }
  have disc : IsDiscrete (H : Set A) := by
    refine IsDiscrete.of_openPartialHomeomorph exp (x := (1 : A)) ?_ fun x _ =>
      ⟨(derivative x).toOpenPartialHomeomorph exp, (derivative x).mem_toOpenPartialHomeomorph_source, rfl⟩
    exact fun x hx => congrArg Units.val (show p x = 1 from hx)
  have q : IsQuotientMap (rangeFactorization p) :=
    (op.codRestrict fun x => mem_range_self (f := p) x).isQuotientMap
      (cont.subtype_mk _) rangeFactorization_surjective
  have cov : IsCoveringMap (rangeFactorization p) := by
    refine (q.isAddQuotientCoveringMap_of_addSubgroup H disc ?_).isCoveringMap
    intro x y
    rw [Subtype.ext_iff]
    change expUnit x = expUnit y ↔ expUnit (y + -x) = 1
    rw [expUnit_add, expUnit_neg, mul_inv_eq_one, eq_comm]
  have onRange : IsCoveringMapOn p (range p) :=
    .of_isCoveringMap_subtype op.isOpen_range (fun x => mem_range_self x) cov
  let S : Subgroup Aˣ :=
    { carrier := range p
      one_mem' := ⟨0, expUnit_zero⟩
      mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨_, expUnit_add x y⟩
      inv_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨_, expUnit_neg x⟩ }
  have cl : IsClosed (range p) := S.isClosed_of_isOpen op.isOpen_range
  intro u
  by_cases hu : u ∈ range p
  · exact onRange u hu
  · have : IsEmpty (p ⁻¹' {u}) := ⟨fun x => hu ⟨x.val, x.property⟩⟩
    exact IsEvenlyCovered.of_preimage_eq_empty (p ⁻¹' {u}) (cl.isOpen_compl.mem_nhds hu)
      (Set.eq_empty_of_forall_notMem fun x hx => hx ⟨x, rfl⟩)

private lemma integrate {U : Set A} (hu : ∀ x ∈ U, IsUnit x)
    (L : A → A) (h1 : L 1 = 0)
    (hd : ∀ u : Aˣ, (u : A) ∈ U → HasFDerivAt L ((↑u⁻¹ : A) • (1 : A →L[ℝ] A)) (u : A)) :
    ByIntegration U L := by
  intro γ hγ h0 hU
  have mem (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : γ t ∈ U :=
    hU t (by simpa only [uIcc_of_le zero_le_one] using ht)
  have c : ContinuousOn (fun t => Ring.inverse (γ t)) (uIcc (0 : ℝ) 1) := by
    intro t ht
    exact ((NormedRing.inverse_continuousAt (hu _ (mem t ht)).unit).comp
      (f := γ) hγ.continuous.continuousAt).continuousWithinAt
  have d (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (L ∘ γ) (Ring.inverse (γ t) * deriv γ t) t := by
    let u := (hu _ (mem t ht)).unit
    have hi : Ring.inverse (γ t) = (↑u⁻¹ : A) := Ring.inverse_unit u
    rw [hi]
    exact (hd u (mem t ht)).comp_hasDerivAt t (f := γ)
      ((hγ.differentiable one_ne_zero t).hasDerivAt)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d
    (c.mul hγ.continuous_deriv_one.continuousOn).intervalIntegrable]
  simp only [Function.comp_apply, h0, h1, sub_zero]

/-- 以 1 为基点提升包含映射，再将指数映射的微分求逆，得到 Witt 的微分方程。 -/
theorem branch (U : Set A) (ho : IsOpen U) (hs : IsSimplyConnected U)
    (h1 : 1 ∈ U) (hu : ∀ x ∈ U, IsUnit x) :
    ∃ L : A → A, L 1 = 0 ∧ ByIntegration U L ∧ (∀ x ∈ U, exp (L x) = x) ∧
      ∀ u : Aˣ, (u : A) ∈ U → HasFDerivAt L ((↑u⁻¹ : A) • (1 : A →L[ℝ] A)) (u : A) := by
  classical
  have := ho.locallyPathConnectedSpace
  have := hs.simplyConnectedSpace
  let i : C(U, Aˣ) :=
    ⟨fun x => (hu x x.property).unit,
      Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr continuous_subtype_val⟩
  obtain ⟨F, ⟨hF, hf⟩, _⟩ := covering.existsUnique_continuousMap_lifts i ⟨1, h1⟩ 0
    (Units.ext exp_zero)
  let L : A → A := fun x => if h : x ∈ U then F ⟨x, h⟩ else 0
  have hL (x : U) : L x = F x := dif_pos x.property
  have inv (x : A) (hx : x ∈ U) : exp (L x) = x := by
    rw [hL ⟨x, hx⟩]
    exact congrArg Units.val (congrFun hf ⟨x, hx⟩)
  have h1L : L 1 = 0 := (hL ⟨1, h1⟩).trans hF
  have hd : ∀ u : Aˣ, (u : A) ∈ U →
      HasFDerivAt L ((↑u⁻¹ : A) • (1 : A →L[ℝ] A)) (u : A) := by
    intro u hu'
    have c : ContinuousOn L U := continuousOn_iff_continuous_domRestrict.mpr
      (show Continuous (U.domRestrict L) from (funext hL : U.domRestrict L = ⇑F).symm ▸ F.continuous)
    have d := (derivative (L u)).of_local_left_inverse (c.continuousAt (ho.mem_nhds hu'))
      (Filter.eventually_of_mem (ho.mem_nhds hu') (fun x hx => inv x hx))
    have he : expUnit (L u) = u := Units.ext (inv u hu')
    unfold tangent at d
    rw [he] at d
    exact d.hasFDerivAt
  exact ⟨L, h1L, integrate hu L h1L hd, inv, hd⟩

/-- L ∘ exp 和恒等映射是取相同初值的两个提升，因此相等。指数的加法公式随即给出群同构。 -/
theorem globalLog (hs : SimplyConnectedSpace Aˣ) :
    ∃ L : A → A,
      L 1 = 0 ∧ ByIntegration {x | IsUnit x} L ∧
      (∀ u v : Aˣ, L (↑u * ↑v) = L u + L v) ∧
      Function.Bijective (fun u : Aˣ => L u) ∧
      (∀ x : A, L (exp x) = x) ∧
      (∀ u : Aˣ, exp (L u) = (u : A)) ∧
      ∀ u : Aˣ, HasFDerivAt L ((↑u⁻¹ : A) • (1 : A →L[ℝ] A)) (u : A) := by
  have sc : IsSimplyConnected {x : A | IsUnit x} :=
    Units.isOpenEmbedding_val.isEmbedding.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace_iff.mp hs
  obtain ⟨L, hL, path, hE, hd⟩ := branch _ Units.isOpen sc isUnit_one fun _ h => h
  have right (u : Aˣ) : expUnit (L u) = u := Units.ext (hE _ u.isUnit)
  have left : ∀ x : A, L (exp x) = x := by
    have cont : Continuous (fun x : A => L (exp x)) :=
      continuous_iff_continuousAt.mpr fun x =>
        (hd (expUnit x) (expUnit x).isUnit).continuousAt.comp (f := exp) (derivative x).continuousAt
    exact congrFun (covering.eq_of_comp_eq cont continuous_id
      (funext fun x => right (expUnit x)) 0 (by simp [exp_zero, hL]))
  have bij : Function.Bijective (fun u : Aˣ => L u) :=
    ⟨Function.LeftInverse.injective (g := expUnit) right,
      Function.RightInverse.surjective (g := expUnit) left⟩
  refine ⟨L, hL, path, ?_, bij, left, fun u => hE _ u.isUnit, fun u => hd _ u.isUnit⟩
  intro u v
  apply Function.LeftInverse.injective (f := expUnit) (g := fun u : Aˣ => L u) left
  rw [expUnit_add, right u, right v]
  exact right (u * v)

end RealAlgebra

/-- 若 b 不是标量，则 z ↦ z + (1 - ‖z‖) b 在单位群中填充标量单位圆。
取以 F(1) = 0 归一化的提升。圆周上 F(-z) 和 F(-1) + F(z) 是同一映射的提升，
在 1 处相等。代入 -1 得 2 F(-1) = 0，与 exp(F(-1)) = -1 矛盾。 -/
theorem scalar (B : Type) [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    [Nontrivial B] (hdiv : ∀ x : B, x ≠ 0 → IsUnit x) :
    Function.Surjective (algebraMap ℂ B) := by
  intro b
  by_contra hb
  let t : ℂ → ℂ := fun z => 1 - (‖z‖ : ℂ)
  let f : ℂ → B := fun z => algebraMap ℂ B z + algebraMap ℂ B (t z) * b
  have inj := (algebraMap ℂ B).injective
  have nz (z : ℂ) : f z ≠ 0 := by
    intro h
    change algebraMap ℂ B z + algebraMap ℂ B (t z) * b = 0 at h
    by_cases ht : t z = 0
    · rw [ht, map_zero, zero_mul, add_zero] at h
      have hz : z = 0 := inj (h.trans (map_zero _).symm)
      simp [t, hz] at ht
    · apply hb
      refine ⟨(t z)⁻¹ * -z, ?_⟩
      rw [map_mul, map_neg, ← eq_neg_of_add_eq_zero_right h, ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ ht, map_one, one_mul]
  have cf : Continuous f := by unfold f t; fun_prop
  let g : C(ℂ, Bˣ) := ⟨fun z => (hdiv _ (nz z)).unit,
    Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr cf⟩
  have boundary (z : ℂ) (hz : ‖z‖ = 1) : (g z : B) = algebraMap ℂ B z := by
    change f z = _
    simp [f, t, hz]
  have base : expUnit (0 : B) = g 1 := by
    apply Units.ext
    rw [boundary 1 norm_one, map_one]
    exact exp_zero
  obtain ⟨F, ⟨hF, hf⟩, _⟩ := covering.existsUnique_continuousMap_lifts g 1 0 base
  have valF (z : ℂ) (hz : ‖z‖ = 1) : exp (F z) = algebraMap ℂ B z :=
    (congrArg Units.val (congrFun hf z)).trans (boundary z hz)
  have same : (fun z : Circle => F (-(z : ℂ))) = fun z : Circle => F (-1) + F z := by
    apply covering.eq_of_comp_eq (by fun_prop) (by fun_prop) _ 1
    · simp [hF]
    · funext z
      simp only [Function.comp_apply, expUnit_add]
      apply Units.ext
      change exp (F (-(z : ℂ))) = exp (F (-1)) * exp (F z)
      rw [valF _ (by rw [norm_neg, Circle.norm_coe]), valF _ (by simp), valF _ (Circle.norm_coe z),
        map_neg, map_neg, map_one, neg_one_mul]
  have twice := congrFun same (-1)
  simp only [Circle.coe_neg, Circle.coe_one, neg_neg, hF] at twice
  have hz : F (-1) = 0 := by
    apply smul_right_injective B (two_ne_zero : (2 : ℂ) ≠ 0)
    simp only [two_smul, smul_zero]
    exact twice.symm
  have absurd := valF (-1) (by simp)
  rw [hz, exp_zero, ← map_one (algebraMap ℂ B)] at absurd
  exact (by norm_num : (1 : ℂ) ≠ -1) (inj absurd)

/-- 每个元素都属于它的双中心化子。该子代数闭、交换且对非零元取逆封闭，
因此可以逐元素应用交换情形的结论。 -/
theorem division (K : Type) [NormedRing K] [NormedAlgebra ℂ K] [CompleteSpace K]
    [Nontrivial K] (hdiv : ∀ x : K, x ≠ 0 → IsUnit x) :
    Function.Surjective (algebraMap ℂ K) := by
  intro a
  let S := Set.centralizer ({a} : Set K)
  let B := Subalgebra.centralizer ℂ S
  have ha : a ∈ B := Set.subset_centralizer_centralizer (mem_singleton a)
  have comm (x y : B) : x * y = y * x := by
    apply Subtype.ext
    exact Set.centralizer_centralizer_comm_of_comm (S := {a})
      (by intro p hp q hq; simp only [mem_singleton_iff] at hp hq; rw [hp, hq])
      x x.property y y.property
  let : NormedCommRing B := { (inferInstance : NormedRing B) with mul_comm := comm }
  have closed : IsClosed (B : Set K) := Set.isClosed_centralizer S
  have complete : CompleteSpace B := closed.completeSpace_coe
  have divB (x : B) (hx : x ≠ 0) : IsUnit x := by
    have ux := hdiv x (fun h => hx (Subtype.ext h))
    have hi : (↑ux.unit⁻¹ : K) ∈ B := by
      intro y hy
      exact Commute.units_inv_right (u := ux.unit) (show Commute y (x : K) from x.property y hy)
    refine ⟨⟨x, ⟨_, hi⟩, ?_, ?_⟩, rfl⟩
    · exact Subtype.ext ux.unit.mul_inv
    · exact Subtype.ext ux.unit.inv_mul
  obtain ⟨z, hz⟩ := scalar B divB ⟨a, ha⟩
  exact ⟨z, congrArg Subtype.val hz⟩

end Witt

theorem OMA.solution : type_of% @OMA.S_mo_303140_c2.main := by
  refine ⟨?_, Witt.division⟩
  intro A _ _ _
  exact ⟨Witt.covering, Witt.branch, Witt.globalLog⟩
