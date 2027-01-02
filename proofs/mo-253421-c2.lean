import OMAStatements.S_mo_253421_c2
open AlgebraicGeometry CategoryTheory.Limits Matrix Polynomial
open CategoryTheory hiding Mat
open OMA.S_mo_253421_c2

namespace PairOrbitProof

/- 非分离目标上的特化。只在两个特殊值所在的同一仿射开集内使用分离性。 -/
private lemma specialize {D Y K : Scheme.{0}} [AlgebraicGeometry.IsReduced D]
    [Subsingleton K] (k : K) (e : K ⟶ D) (f g : D ⟶ Y)
    (common : (e ≫ f) k = (e ≫ g) k)
    (dense : Dense {x : D | ∃ i : K ⟶ D, i k = x ∧ i ≫ f = i ≫ g}) :
    e ≫ f = e ≫ g := by
  obtain ⟨U, hU, hmem, _⟩ := exists_isAffineOpen_mem_and_subset
    (show (e ≫ f) k ∈ (⊤ : Y.Opens) from trivial)
  let : IsAffine U := hU
  let V := (f ⁻¹ᵁ U) ⊓ (g ⁻¹ᵁ U)
  have hV : e k ∈ V := ⟨hmem, show (e ≫ g) k ∈ U by rw [← common]; exact hmem⟩
  have liftable (i : K ⟶ D) (hi : i k ∈ V) : Set.range i ⊆ Set.range V.ι := by
    rw [V.range_ι]
    rintro _ ⟨z, rfl⟩
    rwa [Subsingleton.elim z k]
  have hf : Set.range (V.ι ≫ f) ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨x, rfl⟩
    exact x.property.1
  have hg : Set.range (V.ι ≫ g) ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨x, rfl⟩
    exact x.property.2
  let F := IsOpenImmersion.lift U.ι (V.ι ≫ f) hf
  let G := IsOpenImmersion.lift U.ι (V.ι ≫ g) hg
  have hF : F ≫ U.ι = V.ι ≫ f := IsOpenImmersion.lift_fac _ _ _
  have hG : G ≫ U.ι = V.ι ≫ g := IsOpenImmersion.lift_fac _ _ _
  have : IsDominant (equalizer.ι F G) := by
    refine ⟨Dense.mono ?_ (dense.preimage V.ι.isOpenEmbedding.isOpenMap)⟩
    rintro x ⟨i, hi, he⟩
    let j := IsOpenImmersion.lift V.ι i (liftable i (hi.symm ▸ x.property))
    have hj : j ≫ V.ι = i := IsOpenImmersion.lift_fac _ _ _
    have heq : j ≫ F = j ≫ G := by
      rw [← cancel_mono U.ι, Category.assoc, Category.assoc, hF, hG,
        ← Category.assoc, ← Category.assoc, hj, he]
    refine ⟨(equalizer.lift j heq) k, ?_⟩
    apply V.ι.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply (equalizer.lift j heq), equalizer.lift_ι, ← Scheme.Hom.comp_apply, hj, hi]
  have heq := ext_of_isDominant_of_isSeparated (terminal.from U.toScheme)
    (terminal.hom_ext (F ≫ terminal.from U.toScheme) (G ≫ terminal.from U.toScheme))
    (equalizer.ι F G) (equalizer.condition _ _)
  rw [← IsOpenImmersion.lift_fac V.ι e (liftable e hV), Category.assoc, Category.assoc,
    ← hF, ← hG, heq]

private noncomputable abbrev Pt := Spec (CommRingCat.of ℂ)
private noncomputable abbrev Line := Spec (CommRingCat.of ℂ[X])
private noncomputable def ev (z : ℂ) : Pt ⟶ Line :=
  Spec.map (CommRingCat.ofHom (evalRingHom z))

private def origin : Pt := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℂ)

private lemma dense_real {Y : Scheme.{0}} (f g : Line ⟶ Y)
    (h : ∀ t : ℝ, t ≠ 0 → ev t ≫ f = ev t ≫ g) :
    Dense {x : Line | ∃ i : Pt ⟶ Line, i origin = x ∧ i ≫ f = i ≫ g} := by
  let S : Set (PrimeSpectrum ℂ[X]) := Set.range fun t : ℝˣ => ev (t : ℝ) origin
  suffices hd : Dense S by
    refine hd.mono ?_
    rintro _ ⟨t, rfl⟩
    exact ⟨_, rfl, h _ t.ne_zero⟩
  rw [dense_iff_closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
  suffices hz : PrimeSpectrum.vanishingIdeal S = ⊥ by
    rw [hz, PrimeSpectrum.zeroLocus_bot]
  apply bot_unique
  intro p hp
  apply Ideal.mem_bot.mpr
  apply Polynomial.eq_zero_of_infinite_isRoot
  have hinj : Function.Injective (fun t : ℝˣ => ((t : ℝ) : ℂ)) :=
    fun _ _ e => Units.ext (Complex.ofReal_injective e)
  have : Infinite ℝˣ := by
    let u : ℕ → ℝˣ := fun n => Units.mk0 ((n : ℝ) + 1) (by positivity)
    apply Infinite.of_injective u
    intro n m he
    have hn : (n : ℝ) + 1 = (m : ℝ) + 1 := congrArg Units.val he
    exact_mod_cast add_right_cancel hn
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨t, rfl⟩
  have hzero := (PrimeSpectrum.mem_vanishingIdeal S p).mp hp _ ⟨t, rfl⟩
  exact Ideal.mem_bot.mp (show evalRingHom ((t : ℝ) : ℂ) p ∈ (⊥ : Ideal ℂ) from hzero)

private def matrices {R : Type} [CommRing R] (a b u c : R) : Pair R :=
  (!![a, 0; 0, -a], !![b, 1; u, c])

private lemma change_matrices {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (a b u c : R) :
    change f (matrices a b u c) = matrices (f a) (f b) (f u) (f c) := by
  apply Prod.ext <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [change, matrices]

private lemma matrices_free {R : Type} [CommRing R] (free : Bool) (a b u c : R)
    (ha : a * a = -1) (hu : IsUnit (a - -a)) (hb : b * c - u = 1) :
    inDomain free (matrices a b u c) := by
  refine ⟨by simp [matrices, det_fin_two, ha], by simpa [matrices, det_fin_two] using hb, ?_⟩
  intro _ S _ f g hA hB
  have hunit := hu.map f
  rw [map_sub, map_neg] at hunit
  have h01 := congrArg (fun m : Mat S => m 0 1) hA
  have h10 := congrArg (fun m : Mat S => m 1 0) hA
  simp [matrices, mul_apply, Fin.sum_univ_two] at h01 h10
  have e01 : g 0 1 = 0 := by
    apply hunit.mul_right_inj.mp
    rw [mul_zero, sub_mul, sub_eq_zero, neg_mul]
    simpa only [mul_comm] using h01.symm
  have e10 : g 1 0 = 0 := by
    apply hunit.mul_right_inj.mp
    rw [mul_zero, sub_mul, sub_eq_zero, neg_mul, ← h10, mul_comm]
  have hd := congrArg (fun m : Mat S => m 0 1) hB
  simp [matrices, mul_apply, Fin.sum_univ_two, e01] at hd
  refine ⟨g 1 1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scalar_apply, diagonal, e01, e10, hd]

private def left {R : Type} [CommRing R] (a x : R) := matrices a 1 (-x^2) (1 - x^2)
private def right {R : Type} [CommRing R] (a x : R) := matrices (-a) (1 - x^2) (-x^2) 1

private lemma orbit_nonzero (a : Action) (t : ℝ) (ht : t ≠ 0) :
    sameOrbit a (left Complex.I (t : ℂ)) (right Complex.I (t : ℂ)) := by
  let H : Mat ℝ := !![0, t⁻¹; -t, 0]
  refine ⟨H.map Complex.ofRealHom, ?_, fun _ => ⟨H, rfl, fun _ => ?_⟩, ?_, ?_⟩
  · simp [H, det_fin_two, ht]
  · simp [H, det_fin_two, ht]
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, left, right, matrices, mul_apply, Fin.sum_univ_two] <;>
      field_simp

private lemma orbit_zero (a : Action) :
    ¬ sameOrbit a (left Complex.I 0) (right Complex.I 0) := by
  rintro ⟨g, hdet, _, hA, hB⟩
  have h00 := congrArg (fun m : Mat ℂ => m 0 0) hA
  have h10 := congrArg (fun m : Mat ℂ => m 0 0) hB
  simp [left, right, matrices, mul_apply, Fin.sum_univ_two] at h00 h10
  have h : g 0 0 = 0 := by
    apply (mul_eq_zero.mp (show g 0 0 * Complex.I = 0 by linear_combination h00 / 2)).resolve_right
    exact Complex.I_ne_zero
  exact hdet (by simp [det_fin_two, h, h10])

private lemma families {R : Type} [CommRing R] (free : Bool) (i : ℂ →+* R) (x : R) :
    inDomain free (left (i Complex.I) x) ∧ inDomain free (right (i Complex.I) x) := by
  have h : i Complex.I * i Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  have hunit : IsUnit (Complex.I - -Complex.I) := by
    rw [isUnit_iff_ne_zero, sub_neg_eq_add, ← two_mul]
    exact mul_ne_zero two_ne_zero Complex.I_ne_zero
  constructor
  · apply matrices_free _ _ _ _ _ h _ (by ring)
    simpa only [map_sub, map_neg] using hunit.map i
  · apply matrices_free
    · simpa only [neg_mul_neg] using h
    · simpa only [map_sub, map_neg, neg_neg, neg_sub] using (hunit.map i).neg
    · ring

private lemma change_left {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (a x : R) :
    change f (left a x) = left (f a) (f x) := by
  simp only [left, change_matrices, map_one, map_neg, map_sub, map_pow]

private lemma change_right {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (a x : R) :
    change f (right a x) = right (f a) (f x) := by
  simp only [right, change_matrices, map_one, map_neg, map_sub, map_pow]

/- 两条曲线在非零实参数上由行列式为一的实矩阵联系。在零点，
复共轭交换两个矩阵对，但同时共轭不能把一个变成另一个。 -/
private theorem obstruction (free : Bool) (a : Action) : ¬ hasOrbitMap free a := by
  rintro ⟨Y, q, natural, fibers⟩
  have nat' {R S : Type} [CommRing R] [CommRing S] (r : ℝ →+* R) (s : ℝ →+* S)
      (f : R →+* S) (hf : f.comp r = s)
      {p : Pair R} {p' : Pair S} (hp : inDomain free p) (hp' : inDomain free p')
      (h : change f p = p') :
      Spec.map (CommRingCat.ofHom f) ≫ q R r p hp = q S s p' hp' := by
    subst p'
    exact natural R S r s f hf p hp hp'
  let r := (C : ℂ →+* ℂ[X]).comp Complex.ofRealHom
  have hp := families free (C : ℂ →+* ℂ[X]) X
  have hc (z : ℂ) := families free (RingHom.id ℂ) z
  let F : Line ⟶ Y := q ℂ[X] r _ hp.1
  let G : Line ⟶ Y := q ℂ[X] r _ hp.2
  let L (z : ℂ) : Pt ⟶ Y := q ℂ Complex.ofRealHom _ (hc z).1
  let M (z : ℂ) : Pt ⟶ Y := q ℂ Complex.ofRealHom _ (hc z).2
  have hev (z : ℂ) : (evalRingHom z).comp r = Complex.ofRealHom := by
    ext x
    simp [r]
  have eF (z : ℂ) : ev z ≫ F = L z := by
    apply nat' r Complex.ofRealHom (evalRingHom z) (hev z) hp.1 (hc z).1
    simp [change_left]
  have eG (z : ℂ) : ev z ≫ G = M z := by
    apply nat' r Complex.ofRealHom (evalRingHom z) (hev z) hp.2 (hc z).2
    simp [change_right]
  have dens := dense_real F G (by
    intro t ht
    rw [eF, eG]
    exact (fibers _ _ (hc t).1 (hc t).2).mpr (orbit_nonzero a t ht))
  have hconj : Spec.map (CommRingCat.ofHom (starRingEnd ℂ)) ≫ L 0 = M 0 := by
    refine nat' _ _ _ ?_ (hc 0).1 (hc 0).2 ?_
    · ext x
      simp
    · rw [change_left]
      simp [left, right]
  have common : (ev 0 ≫ F) origin = (ev 0 ≫ G) origin := by
    rw [eF, eG, ← hconj, Scheme.Hom.comp_apply]
    exact congrArg (L 0) (Subsingleton.elim _ _)
  have eq0 := specialize origin (ev 0) F G common dens
  rw [eF, eG] at eq0
  exact orbit_zero a ((fibers _ _ (hc 0).1 (hc 0).2).mp eq0)

end PairOrbitProof

theorem OMA.solution : type_of% @OMA.S_mo_253421_c2.main :=
  PairOrbitProof.obstruction
