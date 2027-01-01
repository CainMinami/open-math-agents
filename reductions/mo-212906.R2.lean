import OMAStatements.S_mo_212906

-- Reduction mo-212906.R2 of Is the compositum of all quadratic extensions of the rationals an ample field?
-- Credit: @kumagi

/-!
Only bound NEW points upon adjoining i = √(-1), uniformly over finite
multiquadratic fields not containing i. A nonrational point is moved by
at least half the automorphisms flipping i. Indeed, either some element
fixing i moves a coordinate (pair the coset by translation), or every
automorphism flipping i moves that coordinate. Thus the bound B on new
points gives a bound 2B on the entire nonrational locus.
-/

namespace OMA.R_mo_212906_R2

open AlgebraicGeometry CategoryTheory Finset
open OMA.S_mo_212906 (quadraticCompositum compositumToBase compositumPoints)

/-- Even the intermediate fields are Galois of exponent dividing two. -/
def H1 : Prop :=
  ∀ E : IntermediateField ℚ (AlgebraicClosure ℚ), E ≤ quadraticCompositum →
    IsGalois ℚ E ∧ ∀ σ : Gal(E/ℚ), σ ^ 2 = 1

/-- Finite-level estimate. Count only points outside the rational locus. -/
def H2 : Prop :=
  ∀ (E : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ E] [IsGalois ℚ E]
    (A : Type) [CommRing A] [Algebra ℚ A] (z : E) (n B : ℕ) (f : Fin n → A →ₐ[ℚ] E),
    z ^ 2 = -1 → (∀ i, ∃ a, f i a ∉ (⊥ : IntermediateField ℚ E)) →
    (∀ σ : Gal(E/ℚ), σ z ≠ z → ∀ t : Finset (Fin n),
      (∀ i ∈ t, ∃ a, σ (f i a) ≠ f i a) → t.card ≤ B) →
    n ≤ 2 * B

/-- Open arithmetic input. No height bound or uniform bound on old points is requested. -/
def H3 : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℚ A) (s : Finset A) (B : ℕ),
    let v := Spec.map (CommRingCat.ofHom (algebraMap ℚ A))
    Algebra.adjoin ℚ (s : Set A) = ⊤ ∧ Smooth v ∧ GeometricallyIrreducible v ∧
    0 < topologicalKrullDim (Spec (CommRingCat.of A)) ∧
    Nonempty (A →ₐ[ℚ] ℚ) ∧ Finite (A →ₐ[ℚ] ℚ) ∧
    ∀ E : IntermediateField ℚ (AlgebraicClosure ℚ), E ≤ quadraticCompositum →
      ∀ [FiniteDimensional ℚ E] (z : E) (σ : Gal(E/ℚ)), z ^ 2 = -1 → σ z ≠ z → σ ^ 2 = 1 →
      ∀ t : Finset (A →ₐ[ℚ] E), (∀ f ∈ t, ∃ a, σ (f a) ≠ f a) → t.card ≤ B

lemma signs (σ : Gal(AlgebraicClosure ℚ/ℚ)) (x : AlgebraicClosure ℚ)
    (hx : ∃ d : ℚ, x^2 = algebraMap ℚ (AlgebraicClosure ℚ) d) :
    σ x = x ∨ σ x = -x := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  obtain ⟨d, hd⟩ := hx
  rw [← map_pow, hd, σ.commutes]

lemma commute (σ τ : Gal(AlgebraicClosure ℚ/ℚ)) (x : AlgebraicClosure ℚ)
    (hx : x ∈ quadraticCompositum) : σ (τ x) = τ (σ x) := by
  unfold quadraticCompositum at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy =>
    rcases signs σ y hy with a | a <;> rcases signs τ y hy with b | b <;> simp [a,b]
  | algebraMap => simp
  | add _ _ _ _ a b => simp only [map_add, a, b]
  | inv _ _ a => simp only [map_inv₀, a]
  | mul _ _ _ _ a b => simp only [map_mul, a, b]

lemma square (σ : Gal(AlgebraicClosure ℚ/ℚ)) (x : AlgebraicClosure ℚ)
    (hx : x ∈ quadraticCompositum) : σ (σ x) = x := by
  unfold quadraticCompositum at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy =>
    rcases signs σ y hy with a | a <;> simp [a]
  | algebraMap => simp
  | add _ _ _ _ a b => simp only [map_add, a, b]
  | inv _ _ a => simp only [map_inv₀, a]
  | mul _ _ _ _ a b => simp only [map_mul, a, b]

lemma closure_galois (F : Type) [Field F] [CharZero F] :
    IsGalois F (AlgebraicClosure F) := IsAlgClosure.isGalois F _

theorem elementary : H1 := by
  intro E hE
  have hgal : IsGalois ℚ (AlgebraicClosure ℚ) := closure_galois ℚ
  have g : IsGalois ℚ E := by
    apply (InfiniteGalois.normal_iff_isGalois E).mp
    constructor
    intro τ ht σ
    rw [E.mem_fixingSubgroup_iff] at ht ⊢
    intro x hx
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, commute τ σ⁻¹ x (hE hx), ht x hx]
    simp
  refine ⟨g, fun σ => ?_⟩
  obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := E)
    (AlgebraicClosure ℚ) σ
  ext x
  rw [pow_two, AlgEquiv.mul_apply]
  exact (τ.restrictNormal_commutes E ((AlgEquiv.restrictNormalHom E τ) x)).trans
    ((congrArg τ (τ.restrictNormal_commutes E x)).trans (square τ x (hE x.property)))

theorem incidence : H2 := by
  classical
  intro E _ _ A _ _ z n B f hz irrational bound
  let G := Gal(E/ℚ)
  let : Fintype G := Fintype.ofFinite _
  let M (σ : G) (i : Fin n) : Prop := ∃ a, σ (f i a) ≠ f i a
  have nz : z ∉ (⊥ : IntermediateField ℚ E) := by
    rw [IntermediateField.mem_bot]
    rintro ⟨q,rfl⟩
    have hq : q ^ 2 = -1 := by
      apply (algebraMap ℚ E).injective
      rw [map_pow, hz, map_neg, map_one]
    nlinarith [sq_nonneg q]
  rw [InfiniteGalois.mem_bot_iff_fixed] at nz
  push Not at nz
  obtain ⟨τ,ht⟩ := nz
  let r (σ : G) : G := if σ z = z then τ * σ else σ
  have flips (σ : G) : r σ z ≠ z := by
    unfold r
    split
    next h => rw [AlgEquiv.mul_apply,h]; exact ht
    next h => exact h
  have neg (σ : G) (h : σ z ≠ z) : σ z = -z := by
    apply (sq_eq_sq_iff_eq_or_eq_neg.mp (show (σ z)^2 = z^2 by
      rw [← map_pow,hz,map_neg,map_one])).resolve_left h
  have pair (i : Fin n) : ∃ δ : G, ∀ σ : G, M (r σ) i ∨ M (r (σ * δ)) i := by
    obtain ⟨a,ha⟩ := irrational i
    by_cases h : ∃ δ : G, δ z = z ∧ δ (f i a) ≠ f i a
    · obtain ⟨δ,dz,dx⟩ := h
      refine ⟨δ,fun σ => ?_⟩
      have e : r (σ * δ) = r σ * δ := by
        unfold r
        rw [AlgEquiv.mul_apply, dz]
        split <;> simp [mul_assoc]
      rw [e]
      by_cases hx : r σ (f i a) = f i a
      · exact Or.inr ⟨a, fun eq => dx ((r σ).injective (eq.trans hx.symm))⟩
      · exact Or.inl ⟨a,hx⟩
    push Not at h
    rw [InfiniteGalois.mem_bot_iff_fixed] at ha
    push Not at ha
    obtain ⟨γ,hg⟩ := ha
    have gz : γ z ≠ z := fun he => hg (h γ he)
    refine ⟨1,fun σ => Or.inl ⟨a,fun he => hg ?_⟩⟩
    have same : γ z = r σ z := (neg γ gz).trans (neg _ (flips σ)).symm
    have fixed := h ((r σ)⁻¹ * γ) (by rw [AlgEquiv.mul_apply,same,← AlgEquiv.mul_apply,inv_mul_cancel]; rfl)
    have step := congrArg (r σ) fixed
    rw [AlgEquiv.mul_apply] at step
    rw [← AlgEquiv.mul_apply, mul_inv_cancel,he] at step
    exact step
  let c (σ : G) (i : Fin n) : ℕ := if M (r σ) i then 1 else 0
  have upper (σ : G) : ∑ i, c σ i ≤ B := by
    have h' := bound (r σ) (flips σ) (univ.filter (M (r σ))) (fun _ hi => (mem_filter.mp hi).2)
    rw [card_filter] at h'
    exact h'
  have lower (i : Fin n) : Fintype.card G ≤ 2 * ∑ σ, c σ i := by
    obtain ⟨δ, hd⟩ := pair i
    have shift : (∑ σ : G, c (σ * δ) i) = ∑ σ : G, c σ i :=
      Fintype.sum_equiv (Equiv.mulRight δ) _ _ (fun _ => rfl)
    calc
      _ = ∑ _σ : G, (1 : ℕ) := by simp
      _ ≤ ∑ σ : G, (c σ i + c (σ * δ) i) := by
        apply sum_le_sum
        intro σ _
        rcases hd σ with hs | hs <;> simp [c,hs]
      _ = _ := by rw [sum_add_distrib,shift,two_mul]
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := G))
  calc
    _ = ∑ _i : Fin n, Fintype.card G := by simp [mul_comm]
    _ ≤ ∑ i : Fin n, 2 * ∑ σ : G, c σ i := sum_le_sum (fun i _ => lower i)
    _ = 2 * ∑ σ : G, ∑ i, c σ i := by rw [← mul_sum, sum_comm]
    _ ≤ 2 * ∑ _σ : G, B := Nat.mul_le_mul_left _ (sum_le_sum (fun σ _ => upper σ))
    _ = _ := by simp [mul_left_comm]

/-- Any finite sample descends to a single finite field of definition. -/
lemma descend {A : Type} [CommRing A] [Algebra ℚ A] (s : Finset A)
    (hs : Algebra.adjoin ℚ (s : Set A) = ⊤) {n : ℕ}
    (f : Fin n → A →ₐ[ℚ] ↥quadraticCompositum) :
    ∃ E : IntermediateField ℚ (AlgebraicClosure ℚ), E ≤ quadraticCompositum ∧
      FiniteDimensional ℚ E ∧ ∃ z : E, z ^ 2 = -1 ∧ ∃ g : Fin n → A →ₐ[ℚ] E,
        ∀ i a, (g i a : AlgebraicClosure ℚ) = (f i a : AlgebraicClosure ℚ) := by
  let u : Fin n × ↥s → AlgebraicClosure ℚ := fun z => f z.1 z.2
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ) (n := 2) (by decide)
  let S := insert w (Set.range u)
  let E := IntermediateField.adjoin ℚ S
  have hwE : w ∈ E := IntermediateField.subset_adjoin ℚ S (Set.mem_insert w _)
  have hz : (⟨w, hwE⟩ : E) ^ 2 = -1 := by
    apply E.val.injective
    rw [map_pow,map_neg,map_one]
    exact hw
  have le : E ≤ quadraticCompositum := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (rfl | ⟨z,rfl⟩)
    · unfold quadraticCompositum
      apply IntermediateField.subset_adjoin
      exact ⟨-1,by rw [hw,map_neg,map_one]⟩
    · exact (f z.1 z.2).property
  have fd : FiniteDimensional ℚ E := by
    have hgal : IsGalois ℚ (AlgebraicClosure ℚ) := closure_galois ℚ
    have : Finite S := ((Set.finite_range u).insert w).to_subtype
    apply IntermediateField.finiteDimensional_adjoin
    exact fun x _ => Algebra.IsIntegral.isIntegral x
  let F i := quadraticCompositum.val.comp (f i)
  have inside (i : Fin n) (a : A) : F i a ∈ E.toSubalgebra := by
    have h : Algebra.adjoin ℚ (s : Set A) ≤ E.toSubalgebra.comap (F i) := by
      apply Algebra.adjoin_le
      intro x hx
      exact IntermediateField.subset_adjoin ℚ S (show F i x ∈ S from
        Or.inr ⟨(i,⟨x,hx⟩),rfl⟩)
    exact h (hs.symm ▸ (show a ∈ (⊤ : Subalgebra ℚ A) from trivial))
  exact ⟨E,le,fd,⟨w,hwE⟩,hz,fun i => (F i).codRestrict E.toSubalgebra (inside i),fun _ _ => rfl⟩

lemma outside {A : Type} [CommRing A] [Algebra ℚ A]
    (E : IntermediateField ℚ (AlgebraicClosure ℚ))
    (φ : A →ₐ[ℚ] ↥quadraticCompositum) (ψ : A →ₐ[ℚ] E)
    (agree : ∀ a, (ψ a : AlgebraicClosure ℚ) = (φ a : AlgebraicClosure ℚ))
    (h : φ ∉ Set.range (fun r : A →ₐ[ℚ] ℚ =>
      (Algebra.ofId ℚ ↥quadraticCompositum).comp r)) :
    ∃ a, ψ a ∉ (⊥ : IntermediateField ℚ E) := by
  by_contra! all
  let b := (⊥ : IntermediateField ℚ E)
  let r := (IntermediateField.botEquiv ℚ E).toAlgHom.comp
    (ψ.codRestrict b.toSubalgebra all)
  apply h
  refine ⟨r, AlgHom.ext fun a => ?_⟩
  apply Subtype.ext
  rw [← agree]
  have he : algebraMap ℚ E (r a) = ψ a := by
    have h' := (IntermediateField.botEquiv ℚ E).symm_apply_apply (⟨ψ a,all a⟩ : b)
    rw [IntermediateField.botEquiv_symm] at h'
    exact congrArg Subtype.val h'
  exact (quadraticCompositum.val.commutes (r a)).trans
    ((E.val.commutes (r a)).symm.trans (congrArg E.val he))

/-- Affine bridge, as in @para1lel's #257667. Only injectivity is needed here. -/
lemma affine {A : Type} [CommRing A] [Algebra ℚ A]
    (p : A →ₐ[ℚ] ℚ) (h : Finite (A →ₐ[ℚ] ↥quadraticCompositum)) :
    let v := Spec.map (CommRingCat.ofHom (algebraMap ℚ A))
    Nonempty (compositumPoints (Spec (CommRingCat.of A)) v) ∧
    Finite (compositumPoints (Spec (CommRingCat.of A)) v) := by
  intro v
  constructor
  · let r := (Algebra.ofId ℚ ↥quadraticCompositum).comp p
    refine ⟨⟨Spec.map (CommRingCat.ofHom r.toRingHom), ?_⟩⟩
    unfold v compositumToBase
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext r.commutes))
  · let F (x : compositumPoints (Spec (CommRingCat.of A)) v) :
        A →ₐ[ℚ] ↥quadraticCompositum :=
      { (Spec.preimage x.val).hom with
        commutes' := fun q => by
          have eq := x.property
          unfold v compositumToBase at eq
          rw [← Spec.map_preimage x.val, ← Spec.map_comp] at eq
          exact congrArg (fun f : CommRingCat.of ℚ ⟶ CommRingCat.of ↥quadraticCompositum =>
            f q) (Spec.map_injective eq) }
    apply Finite.of_injective F
    intro x y eq
    have e : Spec.preimage x.val = Spec.preimage y.val :=
      CommRingCat.hom_ext (RingHom.ext fun a => DFunLike.congr_fun eq a)
    exact Subtype.ext ((Spec.map_preimage x.val).symm.trans
      ((congrArg Spec.map e).trans (Spec.map_preimage y.val)))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_212906.main := by
  classical
  intro fields count witness
  obtain ⟨A, _, _, s, B, hs, sm, irr, dim, ⟨p⟩, rat, step⟩ := witness
  let R := Set.range fun r : A →ₐ[ℚ] ℚ => (Algebra.ofId ℚ ↥quadraticCompositum).comp r
  have hr : R.Finite := Set.finite_range _
  have hc : Rᶜ.Finite := by
    by_contra inf
    have : Infinite ↥(Rᶜ) := (show (Rᶜ : Set _).Infinite from inf).to_subtype
    let n := 2*B+1
    let e := Infinite.natEmbedding ↥(Rᶜ)
    let f (i : Fin n) := (e i).val
    obtain ⟨E, le, fd, z, hz, g, agree⟩ := descend s hs f
    obtain ⟨gal, sq⟩ := fields E le
    have inj : Function.Injective g := by
      intro i j hij
      apply Fin.ext
      apply e.injective
      apply Subtype.ext
      apply AlgHom.ext
      intro a
      apply Subtype.ext
      exact (agree i a).symm.trans ((congrArg
        (fun ψ : A →ₐ[ℚ] E => (ψ a : AlgebraicClosure ℚ)) hij).trans (agree j a))
    have size : n ≤ 2*B := by
      apply count E A z n B g hz (fun i => outside E (f i) (g i) (agree i) (e i).property)
      intro σ hσ t ht
      rw [← card_image_of_injective t inj]
      apply step E le z σ hz hσ (sq σ)
      intro ψ hψ
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hψ
      exact ht i hi
    exact Nat.not_succ_le_self _ size
  have finite : Finite (A →ₐ[ℚ] ↥quadraticCompositum) := by
    apply Set.finite_univ_iff.mp
    rw [← Set.union_compl_self R]
    exact hr.union hc
  obtain ⟨nonempty, fin⟩ := affine p finite
  let v := Spec.map (CommRingCat.ofHom (algebraMap ℚ A))
  have smooth : Smooth v := sm
  exact ⟨Spec (CommRingCat.of A), v, inferInstance, inferInstance, inferInstance,
    sm, irr, dim, nonempty, fin⟩

end OMA.R_mo_212906_R2

