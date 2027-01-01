import OMAStatements.S_mo_37968_c2
import Mathlib

/-
Idea. By Mazur-Ulam every isometry of E is affine, with a linear isometry L as linear part. The quadratic form
Q(v) = ∫ f(v)^2 df over the unit ball of the dual space is positive definite and invariant under every such L, because
f ↦ f ∘ L preserves the unit ball of the dual and hence Lebesgue measure. So the isometries of E are isometries for
the Euclidean norm √Q. Both norms define the same topology, so a proper cocompact action stays proper and cocompact.
-/

namespace P37968
open OMA.S_mo_37968_c2 MeasureTheory

private lemma eucl {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (B : V → V → ℝ)
    (hs : ∀ x y, B y x = B x y) (ha : ∀ x y z, B (x + y) z = B x z + B y z)
    (hm : ∀ x y (r : ℝ), B (r • x) y = r * B x y) (hp : ∀ x, x ≠ 0 → 0 < B x x) :
    ∃ n : ℕ, ∃ T : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n), ∀ x, ‖T x‖ ^ 2 = B x x := by
  let cd : InnerProductSpace.Core ℝ V :=
    { inner := B
      conj_inner_symm := fun x y => by simpa using hs x y
      re_inner_nonneg := fun x => by
        by_cases h : x = 0
        · subst h
          have := hm 0 0 0
          simp only [zero_smul, zero_mul] at this
          simp [this]
        · simpa using (hp x h).le
      add_left := ha
      smul_left := fun x y r => by simpa using hm x y r
      definite := fun x h => by
        by_contra h0
        exact (hp x h0).ne' h }
  letI : NormedAddCommGroup V := cd.toNormedAddCommGroup
  letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore cd.toCore
  refine ⟨_, (stdOrthonormalBasis ℝ V).repr.toLinearEquiv, fun x => ?_⟩
  have : ‖(stdOrthonormalBasis ℝ V).repr x‖ ^ 2 = inner ℝ x x := by
    rw [LinearIsometryEquiv.norm_map, real_inner_self_eq_norm_sq]
  exact this

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private def dualE (L : E ≃ₗᵢ[ℝ] E) : StrongDual ℝ E ≃ₗ[ℝ] StrongDual ℝ E where
  toFun f := f.comp (L.toContinuousLinearEquiv : E →L[ℝ] E)
  invFun f := f.comp (L.symm.toContinuousLinearEquiv : E →L[ℝ] E)
  map_add' f g := by ext; simp
  map_smul' c f := by ext; simp
  left_inv f := by ext; simp
  right_inv f := by ext; simp

private lemma dualE_apply (L : E ≃ₗᵢ[ℝ] E) (f : StrongDual ℝ E) (v : E) : dualE L f v = f (L v) := rfl

private lemma dual_norm_le (L : E ≃ₗᵢ[ℝ] E) (f : StrongDual ℝ E) : ‖dualE L f‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => by
    rw [dualE_apply]; simpa using f.le_opNorm (L v)

private lemma dual_norm (L : E ≃ₗᵢ[ℝ] E) (f : StrongDual ℝ E) : ‖dualE L f‖ = ‖f‖ := by
  refine le_antisymm (dual_norm_le L f) ?_
  have h := dual_norm_le L.symm (dualE L f)
  have e : dualE L.symm (dualE L f) = f := by ext v; simp [dualE_apply]
  rwa [e] at h

private lemma exT (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ n : ℕ, ∃ T : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ (L : E ≃ₗᵢ[ℝ] E) (x : E), ‖T (L x)‖ = ‖T x‖ := by
  letI : MeasurableSpace (StrongDual ℝ E) := borel _
  haveI : BorelSpace (StrongDual ℝ E) := ⟨rfl⟩
  let μ : Measure (StrongDual ℝ E) := Measure.addHaar
  let D : Set (StrongDual ℝ E) := Metric.ball 0 1
  haveI : ProperSpace (StrongDual ℝ E) := FiniteDimensional.proper ℝ _
  have hint : ∀ x y : E, IntegrableOn (fun f : StrongDual ℝ E => f x * f y) D μ := fun x y =>
    (ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : StrongDual ℝ E) 1)
      (by fun_prop)).mono_set Metric.ball_subset_closedBall
  obtain ⟨n, T, hT⟩ := eucl (V := E) (fun x y => ∫ f in D, f x * f y ∂μ)
    (fun x y => by simp only [mul_comm])
    (fun x y z => by
      simp only [map_add, add_mul]
      exact integral_add (hint x z) (hint y z))
    (fun x y r => by
      simp only [map_smul, smul_eq_mul, mul_assoc]
      exact integral_const_mul _ _)
    (fun x hx => by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall fun f => mul_self_nonneg _) (hint x x)]
      have ho : IsOpen (Function.support (fun f : StrongDual ℝ E => f x * f x) ∩ D) :=
        ((by fun_prop : Continuous fun f : StrongDual ℝ E => f x * f x).isOpen_support).inter
          Metric.isOpen_ball
      refine ho.measure_pos μ ?_
      obtain ⟨g, hg, hgx⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.2 hx)
      refine ⟨(1 / 2 : ℝ) • g, ?_, ?_⟩
      · have : g x ≠ 0 := by rw [hgx]; simpa using hx
        simpa using this
      · simp only [D, Metric.mem_ball, dist_zero_right, norm_smul, hg]; norm_num)
  refine ⟨n, T, fun L x => ?_⟩
  have hdet : LinearMap.det (dualE L : StrongDual ℝ E →ₗ[ℝ] StrongDual ℝ E) ≠ 0 :=
    (LinearEquiv.isUnit_det' _).ne_zero
  have hpre : (dualE L) ⁻¹' D = D := by
    ext f; simp [D, dual_norm]
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet
  have hc : Continuous (dualE L : StrongDual ℝ E →ₗ[ℝ] StrongDual ℝ E) :=
    LinearMap.continuous_of_finiteDimensional _
  have hmap2 : Measure.map (dualE L) μ = μ := by
    have h1 := congrArg (fun ν => ν D) hmap
    simp only [Measure.smul_apply, smul_eq_mul] at h1
    rw [Measure.map_apply hc.measurable Metric.isOpen_ball.measurableSet] at h1
    have h2 : μ D = _ * μ D := (congrArg μ hpre).symm.trans h1
    have h3 : μ D ≠ 0 := (Metric.measure_ball_pos μ 0 one_pos).ne'
    have h4 : μ D ≠ ⊤ := measure_ball_lt_top.ne
    have h5 := (ENNReal.mul_eq_right h3 h4).1 h2.symm
    rw [h5, one_smul] at hmap
    exact hmap
  have hemb : MeasurableEmbedding (dualE L) :=
    (dualE L).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have hmp : MeasurePreserving (dualE L) μ μ := ⟨hc.measurable, hmap2⟩
  have h := hmp.setIntegral_preimage_emb hemb (fun f => f x * f x) D
  rw [hpre] at h
  have h6 : ‖T (L x)‖ ^ 2 = ‖T x‖ ^ 2 := by rw [hT, hT]; exact h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h6

end

private lemma geod (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] : IsGeodesic F := by
  intro x y
  by_cases h : x = y
  · subst h
    refine ⟨fun _ => x, rfl, rfl, ?_⟩
    intro s hs t ht
    simp only [dist_self, Set.Icc_self, Set.mem_singleton_iff] at hs ht
    simp [hs, ht]
  · have hd : 0 < dist x y := dist_pos.2 h
    refine ⟨fun t => x + (t / dist x y) • (y - x), by simp, by simp [div_self hd.ne'], ?_⟩
    intro s _ t _
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm y x, dist_comm y x, ← sub_div,
      Real.norm_eq_abs, abs_div, abs_of_pos hd, div_mul_cancel₀ _ hd.ne']

private lemma mid (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (x y z : F) :
    dist ((1 / 2 : ℝ) • (x + y)) ((1 / 2 : ℝ) • (x + z)) = dist y z / 2 := by
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, add_sub_add_left_eq_sub, norm_smul]
  norm_num
  ring

private lemma half (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (x : F) :
    x = (1 / 2 : ℝ) • (x + x) := by module

private lemma ms (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    IsMSpace F (fun x y => (1 / 2 : ℝ) • (x + y)) := by
  refine ⟨geod F, fun x y => ⟨?_, ?_⟩, fun x y z => (mid F x y z).le⟩
  · have := mid F x y x
    rw [← half, dist_comm y x] at this; exact this
  · have := mid F y x y
    rw [← half, add_comm] at this; exact this

private lemma cat (n : ℕ) : IsCAT0 (EuclideanSpace ℝ (Fin n)) := by
  refine ⟨geod _, fun q r => ⟨(1 / 2 : ℝ) • (q + r), ?_, ?_, ?_⟩⟩
  · rw [dist_comm]; exact ((ms (EuclideanSpace ℝ (Fin n))).2.1 q r).1
  · rw [dist_comm]; exact ((ms (EuclideanSpace ℝ (Fin n))).2.1 q r).2
  · intro p
    have h := parallelogram_law_with_norm ℝ (q - p) (r - p)
    have e1 : q - p + (r - p) = (2 : ℝ) • ((1 / 2 : ℝ) • (q + r) - p) := by module
    have e2 : q - p - (r - p) = q - r := by abel
    rw [e1, e2, norm_smul] at h
    rw [dist_comm p q, dist_comm p r]
    simp only [dist_eq_norm]
    norm_num at h ⊢
    nlinarith

end P37968

open OMA.S_mo_37968_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_37968_c2.main := by
  intro E _ _ _
  obtain ⟨n, T0, hT⟩ := P37968.exT E
  let T : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) := T0.toContinuousLinearEquiv
  have hiso : ∀ φ : E ≃ᵢ E, ∀ x y, dist (T (φ x)) (T (φ y)) = dist (T x) (T y) := by
    intro φ x y
    have h1 : φ x - φ y = φ.toRealAffineIsometryEquiv.linearIsometryEquiv (x - y) := by
      have := φ.toRealAffineIsometryEquiv.map_vsub x y
      simpa using this.symm
    rw [dist_eq_norm, dist_eq_norm, ← map_sub T, ← map_sub T, h1]
    exact hT _ _
  refine ⟨P37968.ms E, ⟨n, T, fun φ => Isometry.of_dist_eq fun x y => ?_⟩, ?_⟩
  · simpa using hiso φ (T.symm x) (T.symm y)
  · intro G _ ρ ⟨hp, K, hK, hKc⟩
    let c : (E ≃ᵢ E) → (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) := fun φ =>
      { toEquiv := (T.symm.toEquiv.trans φ.toEquiv).trans T.toEquiv
        isometry_toFun := Isometry.of_dist_eq fun x y => by
          simpa using hiso φ (T.symm x) (T.symm y) }
    have hc : ∀ φ x, c φ x = T (φ (T.symm x)) := fun _ _ => rfl
    let ρ' : G →* (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) :=
      { toFun := fun g => c (ρ g)
        map_one' := by ext1 x; rw [hc, map_one]; simp
        map_mul' := fun a b => by
          ext1 x
          rw [hc, map_mul, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, hc, hc]; simp }
    have hρ : ∀ g x, ρ' g x = T (ρ g (T.symm x)) := fun _ _ => rfl
    refine ⟨_, _, ρ', P37968.cat n, ?_, T '' K, hK.image T.continuous, ?_⟩
    · intro x
      obtain ⟨r, hr, hf⟩ := hp (T.symm x)
      obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.1
        (T.symm.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (T.symm x) hr))
      refine ⟨s, hs, hf.subset ?_⟩
      rintro g ⟨_, ⟨y, hy, rfl⟩, hy2⟩
      refine ⟨ρ g (T.symm y), ⟨_, hsub hy, rfl⟩, ?_⟩
      have := hsub hy2
      rw [hρ] at this
      simpa using this
    · intro x
      obtain ⟨g, k, hk, e⟩ := hKc (T.symm x)
      refine ⟨g, T k, ⟨k, hk, rfl⟩, ?_⟩
      rw [hρ]; simp [e]
