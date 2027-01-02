import OMAStatements.S_mo_453356_c2

namespace OMA.S_mo_453356_c2
open Topology PrimeSpectrum
noncomputable section

private def pt (z : ℂ) : PrimeSpectrum (Polynomial ℂ) :=
  ⟨RingHom.ker (Polynomial.evalRingHom z), RingHom.ker_isPrime _⟩

private lemma dichotomy {S : Set (PrimeSpectrum (Polynomial ℂ))}
    (h : IsConstructible S) : (pt ⁻¹' S).Finite ∨ (pt ⁻¹' S)ᶜ.Finite := by
  induction h using IsConstructible.empty_union_induction with
  | open_retrocompact U ho _ =>
    by_cases he : (pt ⁻¹' U).Nonempty
    · obtain ⟨T, hT⟩ := (isClosed_iff_zeroLocus _).mp ho.isClosed_compl
      obtain ⟨z, hz⟩ := he
      have hn : pt z ∉ PrimeSpectrum.zeroLocus T := by rw [← hT]; exact fun h => h hz
      rw [PrimeSpectrum.mem_zeroLocus] at hn
      obtain ⟨p, hp, hn⟩ := Set.not_subset.mp hn
      right
      apply (Polynomial.finite_setOfPred_isRoot (show p ≠ 0 from
        fun e => hn (e ▸ (pt z).asIdeal.zero_mem))).subset
      intro x hx
      have hx' : pt x ∈ PrimeSpectrum.zeroLocus T := hT ▸ (show pt x ∈ Uᶜ from hx)
      exact (PrimeSpectrum.mem_zeroLocus _ _).mp hx' hp
    · left
      rw [Set.not_nonempty_iff_eq_empty.mp he]
      exact Set.finite_empty
  | union s _ t _ hs ht =>
    rw [Set.preimage_union]
    rcases hs with hs | hs
    · rcases ht with ht | ht
      · exact .inl (hs.union ht)
      · exact .inr (ht.subset (Set.compl_subset_compl.mpr Set.subset_union_right))
    · exact .inr (hs.subset (Set.compl_subset_compl.mpr Set.subset_union_left))
  | compl s _ hs =>
    rw [Set.preimage_compl, compl_compl]
    exact hs.symm

open MvPolynomial

private lemma projection {σ : Type} [Finite σ] (J : Ideal (MvPolynomial σ ℂ))
    (p : MvPolynomial σ ℂ) :
    let S := (fun x : σ → ℂ => aeval x p) '' MvPolynomial.zeroLocus ℂ J
    S.Finite ∨ Sᶜ.Finite := by
  classical
  let f := (Polynomial.aeval p : Polynomial ℂ →ₐ[ℂ] MvPolynomial σ ℂ).toRingHom
  have hf : f.FinitePresentation := by
    apply RingHom.FinitePresentation.of_finiteType.mp
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℂ (Polynomial ℂ))
    have he : f.comp (algebraMap ℂ (Polynomial ℂ)) = algebraMap ℂ (MvPolynomial σ ℂ) :=
      RingHom.ext fun r => (Polynomial.aeval p).commutes r
    rw [he, RingHom.finiteType_algebraMap]
    infer_instance
  have hc : IsConstructible (PrimeSpectrum.zeroLocus (↑J : Set (MvPolynomial σ ℂ))) :=
    ((isRetrocompact_zeroLocus_compl_of_fg (isNoetherian_def.mp inferInstance J)).isConstructible
      (isClosed_zeroLocus _).isOpen_compl).of_compl
  have he : (fun x : σ → ℂ => aeval x p) '' MvPolynomial.zeroLocus ℂ J =
      pt ⁻¹' (comap f '' PrimeSpectrum.zeroLocus (↑J : Set (MvPolynomial σ ℂ))) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨MvPolynomial.vanishingIdeal ℂ {x}, inferInstance⟩, ?_, ?_⟩
      · exact fun q hq => (mem_vanishingIdeal_singleton_iff x q).mpr (hx q hq)
      · have eq : (aeval x).toRingHom.comp f = Polynomial.evalRingHom (aeval x p) := by
          ext <;> simp [f]
        apply PrimeSpectrum.ext
        apply Ideal.ext
        intro q
        change f q ∈ MvPolynomial.vanishingIdeal ℂ {x} ↔ Polynomial.evalRingHom _ q = 0
        rw [mem_vanishingIdeal_singleton_iff, ← eq]
        rfl
    · rintro ⟨P, hP, e⟩
      obtain ⟨M, hm, hle⟩ := Ideal.exists_le_maximal P.asIdeal P.isPrime.ne_top
      obtain ⟨x, rfl⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hm
      have hx : ∀ q ∈ P.asIdeal, aeval x q = 0 :=
        fun q hq => (mem_vanishingIdeal_singleton_iff x q).mp (hle hq)
      refine ⟨x, fun q hq => hx q (hP hq), ?_⟩
      have hz : Polynomial.X - Polynomial.C z ∈ (comap f P).asIdeal := by
        rw [e]
        change Polynomial.eval z _ = 0
        simp
      have hh := hx (f (Polynomial.X - Polynomial.C z)) hz
      simpa [f, sub_eq_zero] using hh
  dsimp only
  rw [he]
  exact dichotomy (isConstructible_comap_image hf hc)

private lemma pick {S : Set ℂ} (h : S.Nonempty) (hs : S.Finite ∨ Sᶜ.Finite) :
    ∃! z, preferred S z := by
  classical
  have ex : ¬ (S.Finite ∧ Sᶜ.Finite) := by
    rintro ⟨a,b⟩
    exact Set.infinite_univ (by simpa using a.union b)
  rcases hs with hs | hs
  · obtain ⟨z,hz,hl⟩ := hs.toFinset.exists_min_image (fun w => toLex (w.re,w.im))
      (by simpa using h)
    simp only [Set.Finite.mem_toFinset] at hz hl
    refine ⟨z, ⟨hz, .inl ⟨hs,hl⟩⟩, ?_⟩
    rintro y ⟨hy, ⟨_,hm⟩ | ⟨hc,_⟩⟩
    · have he := ofLex.injective (congrArg ofLex (le_antisymm (hm z hz) (hl y hy)))
      have he' : (y.re,y.im) = (z.re,z.im) := congrArg ofLex he
      exact Complex.ext (congrArg Prod.fst he') (congrArg Prod.snd he')
    · exact (ex ⟨hs,hc⟩).elim
  · have hn : ∃ n : ℕ, (n : ℂ) ∈ S := by
      by_contra! hn
      exact (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ)))
        (hs.subset (by rintro _ ⟨n,rfl⟩; exact hn n))
    refine ⟨_, ⟨Nat.find_spec hn, .inr ⟨hs, Nat.find hn, rfl, fun m hm => Nat.find_min' hn hm⟩⟩, ?_⟩
    rintro y ⟨hy, ⟨hf,_⟩ | ⟨_,m,rfl,hm⟩⟩
    · exact (ex ⟨hf,hs⟩).elim
    · exact congrArg (Nat.cast : ℕ → ℂ) (le_antisymm (hm _ (Nat.find_spec hn)) (Nat.find_min' hn hy))

private def locus {σ : Type} (T : Set (MvPolynomial σ ℂ)) : Set (σ → ℂ) :=
  {x | ∀ p ∈ T, aeval x p = 0}

private lemma steps {σ : Type} [Finite σ] (F : (σ → ℂ) → Pair)
    (pol : ∀ k, ∃ p : MvPolynomial σ ℂ, ∀ x, coord k (F x) = aeval x p)
    (L : List Index) (S : Set Pair) (T : Set (MvPolynomial σ ℂ))
    (eq : S = F '' locus T) (ne : S.Nonempty) :
    (reduce L S).Nonempty ∧ reduce L S ⊆ S ∧
    ∀ u ∈ reduce L S, ∀ v ∈ reduce L S, ∀ k ∈ L, coord k u = coord k v := by
  induction L generalizing S T with
  | nil => exact ⟨ne, Set.Subset.rfl, by simp⟩
  | cons k ks ih =>
    obtain ⟨p,hp⟩ := pol k
    have e : coord k '' S = (fun x : σ → ℂ => aeval x p) '' MvPolynomial.zeroLocus ℂ (Ideal.span T) := by
      rw [eq, Set.image_image, MvPolynomial.zeroLocus_span]
      simp only [hp, locus]
    obtain ⟨z,hz,hu⟩ := pick (ne.image (coord k)) (by rw [e]; exact projection _ _)
    let R := {v ∈ S | preferred (coord k '' S) (coord k v)}
    have hr : R.Nonempty := by
      obtain ⟨v,hv,he⟩ := hz.1
      exact ⟨v,hv,he.symm ▸ hz⟩
    have er : R = F '' locus (insert (p - C z) T) := by
      ext v
      change (v ∈ S ∧ preferred _ _) ↔ _
      rw [show preferred (coord k '' S) (coord k v) ↔ coord k v = z from
        ⟨hu _,fun e => e.symm ▸ hz⟩, eq]
      simp only [locus, Set.mem_image, Set.mem_ofPred_eq, Set.forall_mem_insert,
        map_sub, aeval_C, Algebra.algebraMap_self_apply, sub_eq_zero]
      constructor
      · rintro ⟨⟨x,hx,rfl⟩,h⟩
        exact ⟨x,⟨(hp x).symm.trans h,hx⟩,rfl⟩
      · rintro ⟨x,⟨h,hx⟩,rfl⟩
        exact ⟨⟨x,hx,rfl⟩,(hp x).trans h⟩
    obtain ⟨hn,hs,ha⟩ := ih R _ er hr
    refine ⟨hn,fun _ h => (hs h).1,?_⟩
    intro u h v g i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact (hu _ (hs h).2).trans (hu _ (hs g).2).symm
    · exact ha u h v g i hi

private abbrev Var := Bool × I × I
private abbrev R := MvPolynomial Var ℂ
private def mat (x : Var → ℂ) (b : Bool) : Mat := Matrix.of fun i j => x (b,i,j)
private def param (v : Pair) (x : Var → ℂ) := change (mat x false) (mat x true) v
private def detEq (b : Bool) : R :=
  X (b,0,0) * X (b,1,1) - X (b,0,1) * X (b,1,0) - 1

private lemma description (v : Pair) :
    orbit v = param v '' locus {detEq false, detEq true} := by
  have eq (x : Var → ℂ) (b : Bool) :
      aeval x (detEq b) = 0 ↔ (mat x b).det = 1 := by
    simp [detEq, mat, Matrix.det_fin_two, sub_eq_zero]
  ext w
  simp only [orbit, Set.mem_ofPred_eq, Set.mem_image, locus, Set.forall_mem_insert,
    Set.mem_singleton_iff, forall_eq, eq]
  constructor
  · rintro ⟨A,B,hA,hB,rfl⟩
    exact ⟨fun ⟨b,i,j⟩ => if b then B i j else A i j, ⟨hA,hB⟩, rfl⟩
  · rintro ⟨x,⟨ha,hb⟩,rfl⟩
    exact ⟨_,_,ha,hb,rfl⟩

private lemma polynomial_coords (v : Pair) (k : Index) :
    ∃ p : R, ∀ x, coord k (param v x) = aeval x p := by
  let g : I → MvPolynomial I R := fun i => ∑ j : I, C (X (true,i,j)) * X j
  let P : MvPolynomial I R := ∑ j : I, C (X (false,k.1,j)) * aeval g (v j)
  refine ⟨coeff k.2 P, fun x => ?_⟩
  let φ : R →ₐ[ℂ] ℂ := aeval x
  have h : mapAlgHom (σ := I) φ P = param v x k.1 := by
    unfold P param change
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, comp_aeval_apply]
    simp [g, mapAlgHom_apply, φ, mat]
  rw [coord, ← h, mapAlgHom_apply, coeff_map]
  rfl

private def mix (A : Mat) (v : Pair) : Pair := fun i => ∑ j, C (A i j) * v j

private lemma mix_mul (A B : Mat) (v : Pair) : mix A (mix B v) = mix (A*B) v := by
  funext i
  simp only [mix, Matrix.mul_apply, map_sum, Finset.sum_mul, Finset.mul_sum, map_mul, mul_assoc]
  rw [Finset.sum_comm]

private lemma mix_one (v : Pair) : mix 1 v = v := by
  funext i
  simp [mix, Matrix.one_apply, ite_mul]

private lemma subst_mix (B A : Mat) (v : Pair) (i : I) :
    aeval (mix B X) (mix A v i) = mix A (fun j => aeval (mix B X) (v j)) i := by
  simp [mix, algebraMap_eq]

private lemma change_mul (A B D E : Mat) (v : Pair) :
    change A B (change D E v) = change (A*D) (E*B) v := by
  change mix A (fun i => aeval (mix B X) (mix D (fun j => aeval (mix E X) (v j)) i)) =
    mix (A*D) (fun j => aeval (mix (E*B) X) (v j))
  rw [← mix_mul, ← mix_mul E B]
  apply congrArg (mix A)
  funext i
  rw [subst_mix]
  apply congrArg (fun u => mix D u i)
  funext j
  rw [comp_aeval_apply]
  have e : (fun k => aeval (mix B X) (mix E X k)) = mix E (mix B X) := by
    funext k
    rw [subst_mix]
    simp
  rw [e]

private lemma refl_orbit (v : Pair) : v ∈ orbit v := by
  refine ⟨1,1,Matrix.det_one,Matrix.det_one,?_⟩
  change mix 1 (fun i => aeval (mix 1 X) (v i)) = v
  rw [mix_one, mix_one]
  simp

private lemma trans_orbit {v w : Pair} (h : w ∈ orbit v) : orbit w ⊆ orbit v := by
  obtain ⟨D,E,hd,he,rfl⟩ := h
  rintro _ ⟨A,B,ha,hb,rfl⟩
  exact ⟨A*D,E*B, by simp [ha,hd], by simp [he,hb], (change_mul _ _ _ _ _).symm⟩

private lemma same {v w : Pair} (h : w ∈ orbit v) : orbit w = orbit v := by
  refine Set.Subset.antisymm (trans_orbit h) (trans_orbit ?_)
  obtain ⟨A,B,ha,hb,rfl⟩ := h
  refine ⟨A⁻¹,B⁻¹,by simp [Matrix.det_nonsing_inv,ha],by simp [Matrix.det_nonsing_inv,hb],?_⟩
  rw [change_mul, Matrix.nonsing_inv_mul A (by simp [ha]), Matrix.mul_nonsing_inv B (by simp [hb])]
  change mix 1 (fun i => aeval (mix 1 X) (v i)) = v
  rw [mix_one, mix_one]
  simp

private lemma preserved {v w : Pair} {d : ℕ} (hv : ∀ i, (v i).IsHomogeneous d)
    (h : w ∈ orbit v) : ∀ i, (w i).IsHomogeneous d := by
  obtain ⟨A,B,_,_,rfl⟩ := h
  intro i
  apply IsHomogeneous.sum
  intro j _
  apply IsHomogeneous.C_mul
  have hh := (hv j).aeval (fun k => ∑ l : I, C (B k l) * (X l : MvPolynomial I ℂ))
    (fun k => IsHomogeneous.sum _ _ 1 (fun l _ => isHomogeneous_C_mul_X _ _))
  rw [one_mul] at hh
  exact hh

end
end OMA.S_mo_453356_c2

open OMA.S_mo_453356_c2 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_453356_c2.main := by
  intro d L cover v hv
  obtain ⟨⟨w,hw⟩,sub,agree⟩ := steps (param v) (polynomial_coords v) L _ _
    (description v) ⟨v,refl_orbit v⟩
  have wo := sub hw
  have wh := preserved hv wo
  refine ⟨w, ⟨wo,wh,by rw [same wo]; exact hw⟩, ?_⟩
  rintro u ⟨uo,uh,hu⟩
  rw [same uo] at hu
  funext i
  apply MvPolynomial.ext
  intro m
  by_cases h : m.degree = d
  · exact agree u hu w hw (i,m) (cover i m h)
  · rw [Finsupp.degree_eq_weight_one] at h
    have a : coeff m (u i) = 0 := by
      by_contra e
      exact h (uh i e)
    have b : coeff m (w i) = 0 := by
      by_contra e
      exact h (wh i e)
    exact a.trans b.symm
