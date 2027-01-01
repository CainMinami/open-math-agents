import OMAStatements.S_mo_145576_c2

namespace Scaling
open Polynomial PrimeSpectrum Topology
noncomputable section

def pt (z : ℂ) : PrimeSpectrum ℂ[X] :=
  ⟨RingHom.ker (aeval z : ℂ[X] →ₐ[ℂ] ℂ).toRingHom, RingHom.ker_isPrime _⟩

lemma atPt (z : ℂ) (p : ℂ[X]) : p ∈ (pt z).asIdeal ↔ p.eval z = 0 := by
  change aeval z p = 0 ↔ _
  rw [coe_aeval_eq_eval]

/-- On the affine line, any constructible set has finite or cofinite complex points. -/
lemma dichotomy {s : Set (PrimeSpectrum ℂ[X])} (hs : IsConstructible s) :
    (pt ⁻¹' s).Finite ∨ (pt ⁻¹' s)ᶜ.Finite := by
  induction hs using IsConstructible.empty_union_induction with
  | open_retrocompact U hu _ =>
    obtain ⟨t, ht⟩ := (PrimeSpectrum.isOpen_iff U).mp hu
    by_cases h : ∃ p ∈ t, p ≠ 0
    · obtain ⟨p,hp,hne⟩ := h
      right
      rw [← Set.preimage_compl, ht]
      exact (finite_setOfPred_isRoot hne).subset fun z hz =>
        (atPt z p).mp ((mem_zeroLocus _ _).mp hz hp)
    · push Not at h
      left
      apply Set.finite_empty.subset
      intro z hz
      have hn : pt z ∈ Uᶜ := by
        rw [ht, mem_zeroLocus]
        intro p hp
        rw [h p hp]
        exact Ideal.zero_mem _
      exact (hn hz).elim
  | union s _ t _ ih jh =>
    rw [Set.preimage_union]
    rcases ih with a|a
    · rcases jh with b|b
      · exact .inl (a.union b)
      · exact .inr (b.subset (Set.compl_subset_compl.mpr Set.subset_union_right))
    · exact .inr (a.subset (Set.compl_subset_compl.mpr Set.subset_union_left))
  | compl s _ ih =>
    rw [Set.preimage_compl, compl_compl]
    exact ih.symm

variable {n : ℕ}

/-- Chevalley gives constructibility on spectra. Passing to a maximal ideal above
a point in the fibre gives a complex witness by the Nullstellensatz. -/
lemma polyImage (I : Ideal (MvPolynomial (Fin n) ℂ)) (p : (MvPolynomial (Fin n) ℂ)) :
    let T := (fun x : Fin n → ℂ => MvPolynomial.aeval x p) '' MvPolynomial.zeroLocus ℂ I
    T.Finite ∨ Tᶜ.Finite := by
  let f := (aeval p : ℂ[X] →ₐ[ℂ] (MvPolynomial (Fin n) ℂ)).toRingHom
  have hf : f.FinitePresentation := by
    apply RingHom.FinitePresentation.of_finiteType.mp
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℂ ℂ[X])
    have he : f.comp (algebraMap ℂ ℂ[X]) = algebraMap ℂ (MvPolynomial (Fin n) ℂ) :=
      RingHom.ext fun c => (aeval p : ℂ[X] →ₐ[ℂ] (MvPolynomial (Fin n) ℂ)).commutes c
    rw [he, RingHom.finiteType_algebraMap]
    infer_instance
  let Z := PrimeSpectrum.zeroLocus (I : Set (MvPolynomial (Fin n) ℂ))
  have hc : IsConstructible Z := by
    apply isConstructible_compl.mp
    exact (TopologicalSpace.NoetherianSpace.isCompact _).isConstructible
      (isClosed_zeroLocus _).isOpen_compl
  have he : (fun x : Fin n → ℂ => MvPolynomial.aeval x p) '' MvPolynomial.zeroLocus ℂ I =
      pt ⁻¹' (comap f '' Z) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      let q : PrimeSpectrum (MvPolynomial (Fin n) ℂ) := ⟨MvPolynomial.vanishingIdeal ℂ {x}, inferInstance⟩
      refine ⟨q, (mem_zeroLocus _ _).mpr (fun a ha =>
        (MvPolynomial.mem_vanishingIdeal_singleton_iff x a).mpr (hx a ha)), ?_⟩
      apply PrimeSpectrum.ext
      ext a
      change aeval p a ∈ MvPolynomial.vanishingIdeal ℂ {x} ↔
        aeval (MvPolynomial.aeval x p) a = 0
      rw [MvPolynomial.mem_vanishingIdeal_singleton_iff, aeval_algHom_apply]
    · rintro ⟨q,hq,hz⟩
      obtain ⟨M, hm, hle⟩ := Ideal.exists_le_maximal q.asIdeal q.isPrime.ne_top
      obtain ⟨x,rfl⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hm
      refine ⟨x, fun a ha => (MvPolynomial.mem_vanishingIdeal_singleton_iff x a).mp
        (hle ((mem_zeroLocus _ _).mp hq ha)), ?_⟩
      have hx : X - C z ∈ (comap f q).asIdeal := by
        rw [hz, atPt]
        simp
      have hx' := (MvPolynomial.mem_vanishingIdeal_singleton_iff x (f (X - C z))).mp
        (hle hx)
      change MvPolynomial.aeval x (aeval p (X - C z)) = 0 at hx'
      simpa [← aeval_algHom_apply, sub_eq_zero] using hx'
  dsimp only
  rw [he]
  exact dichotomy (isConstructible_comap_image hf hc)

end
end Scaling

open OMA.S_mo_145576_c2
namespace Scaling
variable {G V : Type} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
    {n : ℕ} {A : AffineGroup G n} {ρ : Representation ℂ G V}

/-- On the closed locus where the vector stays on its line, a dual form
normalized at the vector reads off the scalar as a regular function. -/
lemma scalars (hr : RegularRep A ρ) {v : V} (hv : v ≠ 0) :
    let T := {z : ℂ | ∃ g, ρ g v = z • v}
    T.Finite ∨ Tᶜ.Finite := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  obtain ⟨p,hp⟩ := hr v l
  let S := A.coord '' {g | ρ g v = l (ρ g v) • v}
  let I := MvPolynomial.vanishingIdeal ℂ S
  have hS : MvPolynomial.zeroLocus ℂ I = S := by
    apply Set.Subset.antisymm _ (MvPolynomial.zeroLocus_vanishingIdeal_le _)
    intro x hx
    obtain ⟨J,hJ⟩ := A.closedRange
    have hxG : x ∈ Set.range A.coord := by
      rw [hJ]
      refine MvPolynomial.zeroLocus_anti_mono ?_ hx
      intro a ha
      apply MvPolynomial.mem_vanishingIdeal_iff.mpr
      rintro _ ⟨g,_,rfl⟩
      have hg : A.coord g ∈ MvPolynomial.zeroLocus ℂ J := by rw [← hJ]; exact ⟨g,rfl⟩
      exact hg a ha
    obtain ⟨g,rfl⟩ := hxG
    refine ⟨g, ?_, rfl⟩
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro k
    obtain ⟨q,hq⟩ := hr v k
    have hmem : q - p * MvPolynomial.C (k v) ∈ I := by
      apply MvPolynomial.mem_vanishingIdeal_iff.mpr
      rintro _ ⟨a,ha,rfl⟩
      change ρ a v = l (ρ a v) • v at ha
      simpa only [map_sub, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply, hp, hq, map_smul,
        smul_eq_mul, sub_eq_zero] using congrArg k ha
    simpa only [map_sub, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply, hp, hq, map_smul, smul_eq_mul] using hx _ hmem
  have ht : {z : ℂ | ∃ g, ρ g v = z • v} =
      (fun x => MvPolynomial.aeval x p) '' MvPolynomial.zeroLocus ℂ I := by
    rw [hS]
    ext z
    constructor
    · rintro ⟨g,hg⟩
      have he : l (ρ g v) = z := by rw [hg, map_smul, hl, smul_eq_mul, mul_one]
      exact ⟨_, ⟨g, show ρ g v = l (ρ g v) • v by rw [he, hg], rfl⟩, (hp g).trans he⟩
    · rintro ⟨_,⟨g,hg,rfl⟩,rfl⟩
      dsimp only
      rw [hp]
      exact ⟨g,hg⟩
  dsimp only
  rw [ht]
  exact polyImage I p
end Scaling

theorem OMA.solution : type_of% @OMA.S_mo_145576_c2.main := by
  intro G V _ _ _ _ _ _ _ n A _ ρ hr v
  constructor
  · intro h
    exact h (Units.mk0 2 (by norm_num)) v ⟨1, by simp⟩
  rintro ⟨g,hg⟩ c _ ⟨a,rfl⟩
  by_cases hv : v = 0
  · exact ⟨1, by simp [hv]⟩
  have hp (m : ℕ) : ρ (g ^ m) v = (2 : ℂ) ^ m • v := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, map_mul, Module.End.mul_apply, hg, map_smul, ih, smul_smul,
        pow_succ' (2 : ℂ)]
  have hi : Function.Injective (fun m : ℕ => (2 : ℂ) ^ m) := by
    intro i j hij
    apply (pow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective
    apply Complex.ofReal_injective
    simpa using hij
  let T := {z : ℂ | ∃ b, ρ b v = z • v}
  have ht : Tᶜ.Finite := by
    rcases Scaling.scalars hr hv with h|h
    · exfalso
      apply Set.infinite_range_of_injective hi
      apply h.subset
      rintro _ ⟨m,rfl⟩
      exact ⟨g ^ m, hp m⟩
    · exact h
  -- Some c * 2^m occurs, so composing with the inverse of g^m realizes c.
  obtain ⟨m,b,hb⟩ : ∃ m : ℕ, ∃ b, ρ b v = ((c : ℂ) * 2 ^ m) • v := by
    by_contra h
    apply Set.infinite_range_of_injective
      (show Function.Injective (fun m : ℕ => (c : ℂ) * 2 ^ m) from
        fun _ _ he => hi (mul_left_cancel₀ c.ne_zero he))
    apply ht.subset
    rintro _ ⟨m,rfl⟩ hm
    exact h ⟨m,hm⟩
  refine ⟨a * ((g ^ m)⁻¹ * b), ?_⟩
  dsimp only
  rw [map_mul, Module.End.mul_apply, map_mul, Module.End.mul_apply, hb,
    mul_smul, ← hp, map_smul, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel,
    map_one, Module.End.one_apply, map_smul]
