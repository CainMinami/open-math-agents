import OMAStatements.S_mo_370196_c2

open TensorProduct AlgebraTensorModule

private theorem descendFlat {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    {f : A →+* B} {g : B →+* C} (hg : g.FaithfullyFlat) (hc : (g.comp f).Flat) :
    f.Flat := by
  algebraize [f, g, (g.comp f)]
  change Module.Flat A B
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro N P _ _ _ _ i hi
  have h := Module.Flat.lTensor_preserves_injective_linearMap (M := C) i hi
  rw [← coe_lTensor (A := B), ← EquivLike.injective_comp (cancelBaseChange A B B _ _),
    ← LinearEquiv.coe_coe, ← LinearMap.coe_comp, lTensor_comp_cancelBaseChange,
    LinearMap.coe_comp, LinearEquiv.coe_coe, EquivLike.comp_injective] at h
  rw [← coe_lTensor (A := B)]
  exact (Module.FaithfullyFlat.lTensor_injective_iff_injective B C _).mp h

private theorem flatRelations {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    f.Flat ↔ ∀ {n : ℕ} (a : Fin n → A) (x : Fin n → B),
    ∑ i, f (a i) * x i = 0 →
    ∃ (k : ℕ) (b : Fin n → Fin k → A) (y : Fin k → B),
      (∀ i, x i = ∑ j, f (b i j) * y j) ∧ ∀ j, ∑ i, a i * b i j = 0 := by
  let _ := f.toAlgebra
  exact Module.Flat.iff_forall_isTrivialRelation

open PerfectClosure

variable {R : Type} [CommRing R] {p : ℕ} [hp : Fact p.Prime] [CharP R p]

private theorem injOfFlat (h : (frobenius R p).Flat) :
    Function.Injective (of R p) := by
  have hf : (frobenius R p).FaithfullyFlat := by
    refine RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr ⟨h, fun P => ⟨P, ?_⟩⟩
    ext x
    change x ^ p ∈ P.asIdeal ↔ x ∈ P.asIdeal
    exact ⟨P.isPrime.mem_of_pow_mem p, fun hx => P.asIdeal.pow_mem_of_mem hx p hp.out.pos⟩
  intro x y e
  obtain ⟨n, hn⟩ := (mk_eq_iff R p (0,x) (0,y)).mp e
  exact (hf.injective.iterate (0 + n)) hn

private theorem powerInBase (x : PerfectClosure R p) :
    ∃ n : ℕ, ∃ r : R, x ^ p ^ n = of R p r := by
  obtain ⟨⟨n,r⟩, rfl⟩ := mk_surjective R p x
  exact ⟨n, r, by rw [← iterate_frobenius, iterate_frobenius_mk]⟩

private theorem closureIntegral (R : Type) [CommRing R] (p : ℕ) [hp : Fact p.Prime]
    [CharP R p] : (of R p).IsIntegral := by
  let _ := (of R p).toAlgebra
  intro x
  obtain ⟨n,r,e⟩ := powerInBase x
  change IsIntegral R x
  apply IsIntegral.of_pow (pow_pos hp.out.pos n)
  rw [e]
  exact isIntegral_algebraMap

private theorem flatIter (h : (frobenius R p).Flat) (n : ℕ) :
    (iterateFrobenius R p n).Flat := by
  induction n with
  | zero => rw [iterateFrobenius_zero]; exact RingHom.Flat.id R
  | succ n ih => rw [iterateFrobenius_add, iterateFrobenius_one]; exact h.comp ih

private theorem commonPower {l : ℕ} (x : Fin l → PerfectClosure R p) :
    ∃ n : ℕ, ∃ r : Fin l → R, ∀ i, x i ^ p ^ n = of R p (r i) := by
  choose m a ha using fun i => powerInBase (x i)
  let n := Finset.univ.sup m
  refine ⟨n, fun i => a i ^ p ^ (n - m i), fun i => ?_⟩
  have hi : m i ≤ n := Finset.le_sup (Finset.mem_univ i)
  rw [map_pow, ← ha, ← pow_mul, ← pow_add, Nat.add_sub_of_le hi]

private theorem closureFlat (h : (frobenius R p).Flat) : (of R p).Flat := by
  apply (flatRelations _).mpr
  intro l a x hx
  obtain ⟨n,r,hr⟩ := commonPower x
  let F := iterateFrobenius (PerfectClosure R p) p n
  have hF : Function.Bijective F := by
    unfold F
    rw [coe_iterateFrobenius]
    exact (frobeniusEquiv (PerfectClosure R p) p).bijective.iterate n
  have he : ∑ i, iterateFrobenius R p n (a i) * r i = 0 := by
    apply injOfFlat h
    have e := congrArg F hx
    simp only [F, map_sum, map_mul, map_zero, iterateFrobenius_def, hr, ← map_pow] at e
    simpa only [map_sum, map_mul, map_zero, iterateFrobenius_def] using e
  obtain ⟨k,b,y,hb,hy⟩ := (flatRelations _).mp (flatIter h n) a r he
  choose z hz using fun j => hF.surjective (of R p (y j))
  refine ⟨k,b,z,fun i => ?_,hy⟩
  apply hF.injective
  rw [map_sum]
  simp only [map_mul, hz]
  simp only [F, iterateFrobenius_def, hr, hb, map_sum, map_mul, map_pow]

theorem OMA.solution : type_of% @OMA.S_mo_370196_c2.main := by
  intro R _ p _ _
  constructor
  · intro h
    refine ⟨PerfectClosure R p, inferInstance, inferInstance, inferInstance, of R p, ?_⟩
    exact RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr
      ⟨closureFlat h, (closureIntegral R p).comap_surjective (injOfFlat h)⟩
  · rintro ⟨S, _, _, _, f, hf⟩
    apply descendFlat hf
    have e : f.comp (frobenius R p) = (frobenius S p).comp f := by
      ext x
      exact map_pow f x p
    rw [e]
    exact hf.flat.comp (RingHom.Flat.of_bijective (frobeniusEquiv S p).bijective)
