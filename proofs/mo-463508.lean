import OMAStatements.S_mo_463508
import Mathlib

namespace MO463508Proof

open LinearMap

variable {R : Type} [CommRing R] [Finite R] [IsPrincipalIdealRing R]

-- Baer's criterion: a finite principal ideal ring is self-injective.
private lemma self_injective : Module.Injective R R := by
  refine Module.Baer.injective fun I g ↦ ?_
  obtain ⟨a, rfl⟩ := (IsPrincipalIdealRing.principal I).principal
  have ha := Submodule.mem_span_singleton_self (R := R) a
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (Ideal.span {a, g ⟨a, ha⟩})).principal
  have had : a ∈ R ∙ d := hd.le (Ideal.subset_span (Set.mem_insert _ _))
  have h : ker (toSpanSingleton R R a) = ker (toSpanSingleton R R d) := by
    ext r
    simp only [mem_ker, toSpanSingleton_apply, smul_eq_mul]
    refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
    · have hb : r * g ⟨a, ha⟩ = 0 := by
        rw [← smul_eq_mul, ← map_smul, show r • (⟨a, ha⟩ : R ∙ a) = 0 from Subtype.ext hr, map_zero]
      obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.1 (hd.ge (Submodule.mem_span_singleton_self d))
      rw [← huv]; linear_combination u * hr + v * hb
    · obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 had
      rw [smul_eq_mul, mul_left_comm, hr, mul_zero]
  have e := (quotKerEquivRange _).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ h ≪≫ₗ quotKerEquivRange _
  rw [range_toSpanSingleton, range_toSpanSingleton] at e
  obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective_of_equiv e.toEquiv).1
    (Submodule.inclusion_injective ((Submodule.span_singleton_le_iff_mem _ _).2 had))
    ⟨g ⟨a, ha⟩, hd.le (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))⟩
  obtain ⟨c, hc⟩ : ∃ c : R, c • a = g ⟨a, ha⟩ :=
    Submodule.mem_span_singleton.1 ((show x.1 = g ⟨a, ha⟩ from congrArg Subtype.val hx) ▸ x.2)
  refine ⟨toSpanSingleton R R c, fun y hy ↦ ?_⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
  rw [show (⟨r • a, hy⟩ : R ∙ a) = r • ⟨a, ha⟩ from rfl, map_smul, map_smul g, ← hc]
  simp [mul_comm]

-- Length of the dual is additive, because R is self-injective.
private lemma dual_add {M : Type} [AddCommGroup M] [Module R M] (N : Submodule R M) :
    Module.length R (Module.Dual R M) =
      Module.length R (Module.Dual R (M ⧸ N)) + Module.length R (Module.Dual R N) := by
  have := self_injective (R := R)
  refine Module.length_eq_add_of_exact N.mkQ.dualMap N.subtype.dualMap
    (dualMap_injective_of_surjective N.mkQ_surjective) (fun f ↦ ?_)
    (exact_iff.2 N.range_dualMap_mkQ_eq.symm)
  obtain ⟨g, hg⟩ := Module.Injective.out N.subtype N.injective_subtype f
  exact ⟨g, LinearMap.ext hg⟩

-- A simple module has a nonzero dual, so dualising never decreases the length.
private lemma le_dual {M : Type} [AddCommGroup M] [Module R M] (h : IsFiniteLength R M) :
    Module.length R M ≤ Module.length R (Module.Dual R M) := by
  induction h with
  | of_subsingleton => simp
  | @of_simple_quotient M _ _ N _ _ ih =>
    obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 ‹IsSimpleModule R (M ⧸ N)›
    obtain ⟨p, rfl⟩ := (IsPrincipalIdealRing.principal m).principal
    obtain ⟨k, hk, hpk⟩ : ∃ k : R, k ≠ 0 ∧ p * k = 0 := by
      by_contra! h
      exact hm.ne_top (Ideal.span_singleton_eq_top.2 (IsArtinianRing.isUnit_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_iff_right.2 fun k hk ↦
          by_contra fun h0 ↦ h k h0 (by rwa [mul_comm]))))
    have : Nontrivial (Module.Dual R (R ⧸ R ∙ p)) :=
      ⟨Submodule.liftQ _ (toSpanSingleton R R k) ((Submodule.span_singleton_le_iff_mem _ _).2 hpk),
        0, fun h0 ↦ hk ((one_smul R k).symm.trans
          (DFunLike.congr_fun h0 (Submodule.Quotient.mk 1)))⟩
    have : Nontrivial (Module.Dual R (M ⧸ N)) := e.dualMap.symm.toEquiv.nontrivial
    rw [Module.length_eq_add_of_exact N.subtype N.mkQ N.injective_subtype N.mkQ_surjective
      (exact_subtype_mkQ N), dual_add N, add_comm (Module.length R (Module.Dual R _)),
      Module.length_eq_one R (M ⧸ N)]
    exact add_le_add ih (Order.one_le_iff_pos.2 Module.length_pos)

end MO463508Proof

-- Compare a presentation 0 → K → Rⁿ → M → 0 with its dual.
theorem OMA.solution : type_of% @OMA.S_mo_463508.main := by
  intro R _ _ _ M _ _ _
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  have := Module.finite_of_finite R (M := M)
  have h1 := Module.length_eq_add_of_exact _ f (Submodule.injective_subtype _) hf
    (LinearMap.exact_subtype_ker_map f)
  have h2 := MO463508Proof.dual_add (LinearMap.ker f)
  rw [← (Pi.basisFun R (Fin n)).toDualEquiv.length_eq,
    ← (f.quotKerEquivOfSurjective hf).dualMap.length_eq] at h2
  have h3 {X : Type} [AddCommGroup X] [Module R X] [Finite X] :=
    MO463508Proof.le_dual (R := R) (M := X) (Module.length_ne_top_iff.1 Module.length_ne_top)
  refine le_antisymm ((ENat.add_le_add_iff_left
    (Module.length_ne_top (R := R) (M := LinearMap.ker f))).1 ?_) h3
  rw [← h1, h2, add_comm]
  exact add_le_add le_rfl h3
