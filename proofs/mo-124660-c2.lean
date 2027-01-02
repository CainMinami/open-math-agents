import OMAStatements.S_mo_124660_c2
import Mathlib

open OMA.S_mo_124660_c2
open scoped TensorProduct

section
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [FiniteDimensional k L]
    [IsGalois k L] [CommRing A] [Algebra k A]

variable (k L A) in
/-- The Galois group acting on `A ⊗ L` by `A`-algebra automorphisms. -/
private noncomputable def act : (L ≃ₐ[k] L) →* (A ⊗[k] L ≃ₐ[A] A ⊗[k] L) where
  toFun g := Algebra.TensorProduct.congr AlgEquiv.refl g
  map_one' := by
    ext x
    induction x with
    | zero => simp
    | tmul a l => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  map_mul' g h := by
    ext x
    induction x with
    | zero => simp
    | tmul a l => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]

private lemma act_apply (g : L ≃ₐ[k] L) (x : A ⊗[k] L) : act k L A g x = gal k L A g x := by
  induction x with
  | zero => simp
  | tmul a l => simp [act, gal]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The invariants of `A ⊗ L` are `A` (expand in a basis of `A` over `k`). -/
private lemma inv (x : A ⊗[k] L) (h : ∀ g, act k L A g x = x) :
    ∃ a : A, algebraMap A (A ⊗[k] L) a = x := by
  let b := Module.Basis.ofVectorSpace k A
  let B := b.baseChange L
  let y := Algebra.TensorProduct.comm k A L x
  have hg : ∀ g : L ≃ₐ[k] L, ∀ z : A ⊗[k] L, ∀ i,
      B.repr (Algebra.TensorProduct.comm k A L (act k L A g z)) i =
        g (B.repr (Algebra.TensorProduct.comm k A L z) i) := by
    intro g z i
    induction z with
    | zero => simp
    | tmul a l =>
      simp [act, B, Module.Basis.baseChange_repr_tmul]
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  have hk : ∀ i, ∃ c : k, algebraMap k L c = B.repr y i := by
    intro i
    refine (IsGalois.mem_range_algebraMap_iff_fixed (F := k) (E := L) _).mpr fun g => ?_
    rw [← hg g x i, h g]
  choose c hc using hk
  refine ⟨∑ i ∈ (B.repr y).support, c i • b i, ?_⟩
  apply (Algebra.TensorProduct.comm k A L).injective
  change _ = y
  conv_rhs => rw [← B.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hc i]
  have e : (1 : L) ⊗ₜ[k] (c i • b i) = algebraMap k L (c i) ⊗ₜ[k] b i := by
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.algebraMap_eq_smul_one]
  simpa [B, Algebra.TensorProduct.algebraMap_apply, TensorProduct.smul_tmul'] using e

private lemma below_max (M : MaximalSpectrum (A ⊗[k] L)) :
    (M.asIdeal.comap (algebraMap A (A ⊗[k] L))).IsMaximal := by
  have := M.isMaximal
  exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M.asIdeal

private noncomputable def below (M : MaximalSpectrum (A ⊗[k] L)) : MaximalSpectrum A :=
  ⟨_, below_max M⟩

private lemma below_surj : Function.Surjective (below : MaximalSpectrum (A ⊗[k] L) → _) := by
  intro m
  have := m.isMaximal
  have inj : Function.Injective (algebraMap A (A ⊗[k] L)) :=
    Algebra.TensorProduct.includeLeft_injective (S := A) (algebraMap k L).injective
  obtain ⟨Q, hQ, h⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := A ⊗[k] L) m.asIdeal
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp inj]; exact bot_le)
  exact ⟨⟨Q, hQ⟩, MaximalSpectrum.ext h⟩

private lemma conj_of_below (M N : MaximalSpectrum (A ⊗[k] L)) (h : below M = below N) :
    ∃ g : L ≃ₐ[k] L, N.asIdeal = M.asIdeal.comap (gal k L A g) := by
  let G := (act k L A).range
  have : Finite G := Finite.of_surjective _ (act k L A).rangeRestrict_surjective
  have : Algebra.IsInvariant A (A ⊗[k] L) G := ⟨fun x hx => inv x fun g =>
    hx ⟨act k L A g, g, rfl⟩⟩
  have hM := M.isMaximal.isPrime
  have hN := N.isMaximal.isPrime
  obtain ⟨⟨_, g, rfl⟩, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A (A ⊗[k] L) G
    N.asIdeal M.asIdeal (congrArg MaximalSpectrum.asIdeal h).symm
  refine ⟨g, ?_⟩
  ext x
  rw [hg, Ideal.mem_comap, ← act_apply]
  exact (Ideal.smul_mem_pointwise_smul_iff (a := (⟨act k L A g, g, rfl⟩ : G))).symm

private lemma below_gal (g : L ≃ₐ[k] L) (M N : MaximalSpectrum (A ⊗[k] L))
    (h : N.asIdeal = M.asIdeal.comap (gal k L A g)) : below N = below M := by
  apply MaximalSpectrum.ext
  change N.asIdeal.comap _ = M.asIdeal.comap _
  ext a
  rw [h, Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap, ← act_apply, AlgEquiv.commutes]

private lemma fib (m : MaximalSpectrum A) :
    {M : MaximalSpectrum (A ⊗[k] L) | below M = m}.Finite := by
  obtain ⟨M, rfl⟩ := below_surj (k := k) (L := L) m
  have : (Set.range fun g : L ≃ₐ[k] L => M.asIdeal.comap (gal k L A g)).Finite :=
    Set.finite_range _
  refine Set.Finite.of_finite_image (f := MaximalSpectrum.asIdeal) (this.subset ?_)
    (fun _ _ _ _ h => MaximalSpectrum.ext h)
  rintro _ ⟨N, hN, rfl⟩
  obtain ⟨g, hg⟩ := conj_of_below M N (Eq.symm hN)
  exact ⟨g, hg.symm⟩

private lemma finsupp (c : MaximalSpectrum A →₀ ℤ) :
    (Function.support fun M : MaximalSpectrum (A ⊗[k] L) => c (below M)).Finite := by
  have : (⋃ m ∈ c.support, {M : MaximalSpectrum (A ⊗[k] L) | below M = m}).Finite :=
    c.support.finite_toSet.biUnion fun m _ => fib m
  refine this.subset fun M hM => ?_
  simp only [Set.mem_iUnion]
  exact ⟨below M, Finsupp.mem_support_iff.mpr hM, rfl⟩

private noncomputable def pull : (MaximalSpectrum A →₀ ℤ) →+ invariants k L A where
  toFun c := ⟨Finsupp.ofSupportFinite _ (finsupp c), fun g M N h =>
    congrArg c (below_gal g M N h)⟩
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl

private lemma pull_bij : Function.Bijective (pull : (MaximalSpectrum A →₀ ℤ) →+
    invariants k L A) := by
  constructor
  · intro c d h
    ext m
    obtain ⟨M, rfl⟩ := below_surj (k := k) (L := L) m
    exact congrArg (fun t : invariants k L A => t.1 M) h
  · rintro ⟨c, hc⟩
    let s := Function.surjInv (below_surj (k := k) (L := L) (A := A))
    have hs : ∀ m, below (s m) = m := Function.surjInv_eq _
    refine ⟨c.comapDomain s (Function.LeftInverse.injective hs).injOn, ?_⟩
    ext M
    change c (s (below M)) = c M
    obtain ⟨g, hg⟩ := conj_of_below M (s (below M)) (hs _).symm
    exact hc g M _ hg

private lemma red (m : MaximalSpectrum A) : IsReduced ((A ⧸ m.asIdeal) ⊗[k] L) := by
  have := m.isMaximal
  let _ := Ideal.Quotient.field m.asIdeal
  have := Algebra.FormallyUnramified.of_isSeparable k L
  exact Algebra.FormallyUnramified.isReduced_of_field (A ⧸ m.asIdeal) _
end

theorem OMA.solution : type_of% @OMA.S_mo_124660_c2.main := by
  intro k L A _ _ _ _ _ _ _ _
  refine ⟨⟨AddEquiv.ofBijective pull pull_bij, fun c M m h => ?_⟩, below_max, red⟩
  have : m = below M := MaximalSpectrum.ext h
  rw [this]
  rfl
