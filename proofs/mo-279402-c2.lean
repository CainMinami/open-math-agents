import OMAStatements.S_mo_279402_c2

open OMA.S_mo_279402_c2 AlgebraicGeometry CategoryTheory

private theorem polynomialChart (k : Type) [Field k] {I : Type} (i : I) :
    Fine k i (MvPolynomial {j : I // j ≠ i} k) := by
  classical
  let x : I → MvPolynomial {j : I // j ≠ i} k :=
    fun j => if h : j ≠ i then MvPolynomial.X ⟨j, h⟩ else 1
  refine ⟨x, x, ⟨fun a b => mul_comm _ _, by simp [x], by simp [x]⟩, ?_⟩
  intro A _ _ u v h
  have huv : u = v := by
    funext j
    simpa [h.2.1, h.2.2] using h.1 j i
  subst v
  let a : {j : I // j ≠ i} → A := fun j => u j
  refine ⟨MvPolynomial.aeval a, ?_, ?_⟩
  · intro j
    by_cases hj : j = i
    · subst j
      simp [x, h.2.1]
    · simp [x, hj, a]
  · intro g hg
    apply MvPolynomial.algHom_ext
    intro j
    rw [MvPolynomial.aeval_X]
    simpa [x, j.property, a] using (hg j.val).1

private theorem uniqueChart {k I : Type} [Field k] {i : I}
    {B C : Type} [CommRing B] [CommRing C] [Algebra k B] [Algebra k C]
    (hb : Fine k i B) (hc : Fine k i C) : Nonempty (B ≃ₐ[k] C) := by
  obtain ⟨x, y, h, b⟩ := hb
  obtain ⟨u, v, t, c⟩ := hc
  obtain ⟨f, hf, _⟩ := b C u v t
  obtain ⟨g, hg, _⟩ := c B x y h
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_⟩
  · apply (c C u v t).unique
    · intro j
      simp only [AlgHom.comp_apply, (hg j).1, (hg j).2, (hf j).1, (hf j).2, and_self]
    · exact fun j => ⟨rfl, rfl⟩
  · apply (b B x y h).unique
    · intro j
      simp only [AlgHom.comp_apply, (hf j).1, (hf j).2, (hg j).1, (hg j).2, and_self]
    · exact fun j => ⟨rfl, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_279402_c2.main := by
  classical
  intro k I _ _ _
  refine ⟨?_, ?_, polynomialChart k, ?_, ?_⟩
  · intro K _ x y h
    constructor
    · intro hs
      have hx : ∃ i, x i ≠ 0 := by
        by_contra hn
        have := hs 1 0 0 le_rfl (by decide) (by decide) (by decide) (by decide)
          (fun j hj => (hn ⟨j, hj⟩).elim) (fun _ _ => le_rfl)
        omega
      have hy : ∃ j, y j ≠ 0 := by
        by_contra hn
        have := hs 1 1 0 le_rfl le_rfl (by decide) (by decide) (by decide)
          (fun _ _ => le_rfl) (fun j hj => (hn ⟨j, hj⟩).elim)
        omega
      obtain ⟨i, hi⟩ := hx
      obtain ⟨j, hj⟩ := hy
      refine ⟨i, hi, fun hz => mul_ne_zero hi hj ?_⟩
      rw [h i j, hz, mul_zero]
    · rintro ⟨i, hi, hj⟩ a b c ha hb hc hp ht hx hy
      have := hx i hi
      have := hy i hj
      omega
  · rintro A _ i x y h ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨(a⁻¹, b⁻¹), ⟨?_, ?_, ?_⟩, ?_⟩
    · intro j l
      dsimp
      rw [mul_mul_mul_comm, h j l, mul_mul_mul_comm]
    · dsimp; rw [← ha, Units.inv_mul]
    · dsimp; rw [← hb, Units.inv_mul]
    · intro q hq
      have invUnique (r s : Aˣ) (hr : (r : A) * s = 1) : r = s⁻¹ := by
        apply Units.ext
        calc
          (r : A) = r * ((s : A) * ↑s⁻¹) := by simp
          _ = ↑s⁻¹ := by rw [← mul_assoc, hr, one_mul]
      exact Prod.ext (invUnique q.1 a (by rw [ha]; exact hq.2.1))
        (invUnique q.2 b (by rw [hb]; exact hq.2.2))
  · intro i B _ _ h
    exact uniqueChart (polynomialChart k i) h
  · intro M π 𝒰 h
    have : IsZariskiLocalAtSource @AlgebraicGeometry.Smooth.{0} :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
    apply (IsZariskiLocalAtSource.iff_of_openCover (P := @AlgebraicGeometry.Smooth.{0}) (f := π) 𝒰).mpr
    intro j
    obtain ⟨i, B, _, _, e, hb, he⟩ := h j
    obtain ⟨g⟩ := uniqueChart (polynomialChart k i) hb
    have : MorphismProperty.RespectsIso @AlgebraicGeometry.Smooth.{0} := by
      rw [HasRingHomProperty.eq_affineLocally (Q := RingHom.Smooth) @AlgebraicGeometry.Smooth.{0}]
      exact affineLocally_respectsIso _ RingHom.Smooth.propertyIsLocal.respectsIso
    rw [he, MorphismProperty.cancel_left_of_respectsIso (P := @AlgebraicGeometry.Smooth.{0}),
      HasRingHomProperty.Spec_iff (Q := RingHom.Smooth) (P := @AlgebraicGeometry.Smooth.{0})]
    change (algebraMap k B).Smooth
    have : Algebra.Smooth k (MvPolynomial {j : I // j ≠ i} k) :=
      ⟨inferInstance, inferInstance⟩
    exact RingHom.smooth_algebraMap.mpr (Algebra.Smooth.of_equiv g)
