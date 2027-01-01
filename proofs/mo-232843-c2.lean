import OMAStatements.S_mo_232843_c2

open IsLocalRing Module exteriorPower

namespace OMA.S_mo_232843_c2

variable {A : Type} [CommRing A] [IsDomain A] [IsRegularLocalRing A]

private lemma rank_two (p : maximalIdeal A) (hp : (p : A) ≠ 0) :
    finrank A (maximalIdeal A × A) = 2 := by
  have e : finrank A (A × A) = 2 := by simp
  rw [← e]
  apply le_antisymm
  · apply LinearMap.finrank_le_finrank_of_injective
      (f := (maximalIdeal A).subtype.prodMap (LinearMap.id : A →ₗ[A] A))
    intro x y h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun z : A × A => z.2) h)
  · apply LinearMap.finrank_le_finrank_of_injective
      (f := (LinearMap.toSpanSingleton A _ p).prodMap (LinearMap.id : A →ₗ[A] A))
    intro x y h
    refine Prod.ext ?_ (congrArg (fun z : maximalIdeal A × A => z.2) h)
    apply mul_right_cancel₀ hp
    exact congrArg (fun z : maximalIdeal A × A => (z.1 : A)) h

omit [IsDomain A] in
private lemma nonzero_wedge (h : 1 < finrank (ResidueField A) (CotangentSpace A)) :
    ∃ v : Fin 2 → maximalIdeal A,
      ιMulti A 2 (fun i => (v i, (0 : A))) ≠ 0 := by
  let k := ResidueField A
  let V := CotangentSpace A
  let b := finBasis k V
  let j : Fin 2 ↪ Fin (finrank k V) := Fin.castLEEmb h
  choose v hv using fun i : Fin 2 => (maximalIdeal A).toCotangent_surjective (b (j i))
  let c : V →ₗ[k] (Fin 2 → k) := LinearMap.pi fun i => b.coord (j i)
  let q := (c.restrictScalars A).comp
    ((maximalIdeal A).toCotangent.comp (LinearMap.fst A (maximalIdeal A) A))
  let d : (Fin 2 → k) [⋀^Fin 2]→ₗ[k] k := Matrix.detRowAlternating
  let D : (Fin 2 → k) [⋀^Fin 2]→ₗ[A] k :=
    { d.toMultilinearMap.restrictScalars A with
      map_eq_zero_of_eq' := fun w i l => d.map_eq_zero_of_eq w (i := i) (j := l) }
  refine ⟨v, fun hz => ?_⟩
  have he := congrArg (alternatingMapLinearEquiv (D.compLinearMap q)) hz
  rw [map_zero, alternatingMapLinearEquiv_apply_ιMulti, AlternatingMap.compLinearMap_apply] at he
  have eq : (fun i => q (v i, 0)) = (1 : Matrix (Fin 2) (Fin 2) k) := by
    funext i l
    change b.repr ((maximalIdeal A).toCotangent (v i)) (j l) = _
    rw [hv, b.repr_self, Finsupp.single_apply, Matrix.one_apply]
    simp [j.injective.eq_iff]
  rw [eq] at he
  change (1 : Matrix (Fin 2) (Fin 2) k).det = 0 at he
  exact one_ne_zero (Matrix.det_one.symm.trans he)

omit [IsDomain A] in
private lemma killed (v : Fin 2 → maximalIdeal A) (p : maximalIdeal A) :
    (p : A) ^ 2 • ιMulti A 2 (fun i => (v i, (0 : A))) = 0 := by
  let f : (maximalIdeal A × A) [⋀^Fin 2]→ₗ[A] (⋀[A]^2 (maximalIdeal A × A)) := ιMulti A 2
  have e : (fun i => (p : A) • (v i, (0 : A))) =
      (fun i => (v i : A) • (p, (0 : A))) := by
    funext i
    apply Prod.ext
    · exact Subtype.ext (mul_comm _ _)
    · simp
  have z : f (fun _ => (p, (0 : A))) = 0 :=
    f.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  have a := f.map_smul_univ (fun _ => (p : A)) (fun i => (v i, (0 : A)))
  rw [e, f.map_smul_univ (fun i => (v i : A)) (fun _ => (p, (0 : A))), z, smul_zero] at a
  simpa using a.symm

private lemma base_flat (R A N : Type) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing A] [IsDomain A] [Algebra R A]
    [Module.Flat R A] [AddCommGroup N] [Module A N] [Module.IsTorsionFree A N] :
    letI := Module.compHom N (algebraMap R A)
    Module.Flat R N := by
  letI : Module R N := Module.compHom N (algebraMap R A)
  have : IsScalarTower R A N := IsScalarTower.of_compHom R A N
  have : Module.IsTorsionFree R N := Module.IsTorsionFree.trans A
  infer_instance

private lemma cancel_base {R : Type} [CommRing R] [IsDomain R]
    {B : Type} [CommRing B] [Algebra R B]
    {N : Type} [AddCommGroup N] [Module B N]
    (hf : letI := Module.compHom N (algebraMap R B)
          Module.Flat R N) (r : R) (hr : r ≠ 0) (x : N)
    (hx : algebraMap R B r • x = 0) : x = 0 := by
  letI : Module R N := Module.compHom N (algebraMap R B)
  have : Module.Flat R N := hf
  exact (smul_eq_zero_iff_right hr).mp (show r • x = 0 from hx)

end OMA.S_mo_232843_c2

open OMA.S_mo_232843_c2

theorem OMA.solution : type_of% @OMA.S_mo_232843_c2.main := by
  intro R A _ _ _ _ _ _ _ _
  have dim := (IsRegularLocalRing.iff_finrank_cotangentSpace A).mp inferInstance
  rw [← dim, Nat.cast_le_one]
  constructor
  · intro hall
    rintro ⟨r, hr, hm⟩
    by_contra! h
    let p : maximalIdeal A := ⟨algebraMap R A r, hm⟩
    have hp : (p : A) ≠ 0 := by
      change algebraMap R A r ≠ 0
      simpa [Algebra.smul_def] using smul_ne_zero hr (one_ne_zero : (1 : A) ≠ 0)
    let M := maximalIdeal A × A
    have hf := hall M 2 (rank_two p hp) (base_flat R A M)
    obtain ⟨v, hv⟩ := nonzero_wedge h
    apply hv
    refine cancel_base (B := A) hf (r ^ 2) (pow_ne_zero _ hr) _ ?_
    rw [map_pow]
    exact killed v p
  · intro cond M _ _ _ _ n _
    letI : Module R (⋀[A]^n M) := Module.compHom (⋀[A]^n M) (algebraMap R A)
    intro _
    by_cases hs : ∃ r : R, r ≠ 0 ∧ algebraMap R A r ∈ maximalIdeal A
    · have : IsPrincipalIdealRing A :=
        ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain A).out 0 5).mpr (cond hs)
      have : IsScalarTower R A (⋀[A]^n M) := IsScalarTower.of_compHom R A _
      exact Module.Flat.trans R A _
    · have : Module.IsTorsionFree R (⋀[A]^n M) := by
        apply Module.IsTorsionFree.of_smul_eq_zero
        intro r x hx
        by_cases hr : r = 0
        · exact Or.inl hr
        have hu : IsUnit (algebraMap R A r) := by
          by_contra hn
          exact hs ⟨r, hr, hn⟩
        exact Or.inr (hu.smul_eq_zero.mp hx)
      infer_instance
