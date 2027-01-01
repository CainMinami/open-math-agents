import OMAStatements.S_mo_342659_c2

open CategoryTheory WittVector OMA.S_mo_342659_c2

namespace WittExample
variable (p : ℕ) [Fact p.Prime]

theorem charZeroW (R : Type) [CommRing R] [Nontrivial R] [CharP R p] :
    CharZero (WittVector p R) := by
  let i := ZMod.castHom (dvd_refl p) R
  let j : ℤ_[p] →+* WittVector p R :=
    (WittVector.map i).comp (WittVector.equiv p).symm.toRingHom
  have hj : Function.Injective j :=
    (WittVector.map_injective i i.injective).comp (WittVector.equiv p).symm.injective
  constructor
  intro m n h
  apply Nat.cast_injective (R := ℤ_[p])
  apply hj
  simpa only [map_natCast] using h

variable {R S : Type} [CommRing R] [CommRing S]
  [CharP R p] [PerfectRing R p] [CharP S p] [PerfectRing S p]

/-- Lift agreement modulo p to all precisions using arbitrarily deep
Frobenius roots of the residue of x. -/
theorem rigid (f g : WittVector p R →+* WittVector p S)
    (h : ∀ x, constantCoeff (f x) = constantCoeff (g x)) : f = g := by
  have approx (n : ℕ) (x : WittVector p R) : (p : WittVector p S) ^ n ∣ f x - g x := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      obtain ⟨a, ha⟩ := (iterateFrobeniusEquiv R p n).surjective (constantCoeff x)
      change a ^ p ^ n = constantCoeff x at ha
      obtain ⟨y, hy⟩ := constantCoeff_surjective p a
      have hd : (p : WittVector p R) ∣ x - y ^ p ^ n := by
        rw [← Ideal.mem_span_singleton, mem_span_p_iff_coeff_zero_eq_zero,
          ← constantCoeff_apply, map_sub, map_pow, hy, ha, sub_self]
      obtain ⟨z, hz⟩ := hd
      have hy' : (p : WittVector p S) ∣ f y - g y := by
        rw [← Ideal.mem_span_singleton, mem_span_p_iff_coeff_zero_eq_zero,
          ← constantCoeff_apply, map_sub, h, sub_self]
      rw [sub_eq_iff_eq_add.mp hz, map_add, map_mul, map_natCast, map_pow,
        map_add, map_mul, map_natCast, map_pow, add_sub_add_comm, ← mul_sub]
      apply dvd_add
      · rw [pow_succ']
        exact mul_dvd_mul_left _ (ih z)
      · exact dvd_sub_pow_of_dvd_sub hy' n
  apply RingHom.ext
  intro x
  apply WittVector.ext
  intro n
  exact (le_coeff_eq_iff_le_sub_coeff_eq_zero.mpr
    ((mem_span_p_pow_iff_le_coeff_eq_zero _ (n + 1)).mp
      (Ideal.mem_span_singleton.mpr (approx (n + 1) x)))) n (Nat.lt_succ_self n)

theorem bij : Function.Bijective
    (WittVector.map (p := p) : (R →+* S) → (WittVector p R →+* WittVector p S)) := by
  constructor
  · intro f g e
    apply RingHom.ext
    intro a
    obtain ⟨x, rfl⟩ := constantCoeff_surjective p a
    exact congrArg (fun j : WittVector p R →+* WittVector p S => constantCoeff (j x)) e
  · intro f
    let q : WittVector p R →+* R := constantCoeff
    let t : WittVector p R →+* S := constantCoeff.comp f
    have hk : RingHom.ker q ≤ RingHom.ker t := by
      unfold q
      rw [ker_constantCoeff, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker,
        map_natCast, CharP.cast_eq_zero S p]
    let u := RingHom.liftOfSurjective q (constantCoeff_surjective p) ⟨t, hk⟩
    refine ⟨u, rigid p _ _ ?_⟩
    intro x
    exact DFunLike.congr_fun
      (RingHom.liftOfSurjective_comp q (constantCoeff_surjective p) ⟨t, hk⟩) x

noncomputable def liftFunctor : PerfectRings p ⥤ WittRings p where
  obj X := X
  map f := InducedCategory.homMk (CommRingCat.ofHom (WittVector.map f.hom.hom))
  map_id X := by
    apply InducedCategory.hom_ext
    apply CommRingCat.hom_ext
    exact WittVector.map_id _
  map_comp f g := by
    apply InducedCategory.hom_ext
    apply CommRingCat.hom_ext
    rfl

end WittExample

theorem OMA.solution : type_of% @OMA.S_mo_342659_c2.main := by
  intro p hp
  constructor
  · intro R
    have := R.property.1
    have := R.property.2.1
    exact WittExample.charZeroW p R.val
  have hb (R S : Bases p) : Function.Bijective
      (WittVector.map (p := p) : (R.val →+* S.val) →
        (WittVector p R.val →+* WittVector p S.val)) := by
    have := R.property.2.1
    have := R.property.2.2
    have := S.property.2.1
    have := S.property.2.2
    exact WittExample.bij p
  refine ⟨hb, ?_⟩
  let F := WittExample.liftFunctor p
  have : F.Faithful := by
    constructor
    intro X Y f g h
    apply InducedCategory.hom_ext
    apply CommRingCat.hom_ext
    exact (hb X Y).1 (congrArg (fun k : F.obj X ⟶ F.obj Y => k.hom.hom) h)
  have : F.Full := by
    constructor
    intro X Y f
    obtain ⟨g, hg⟩ := (hb X Y).2 f.hom.hom
    exact ⟨InducedCategory.homMk (CommRingCat.ofHom g),
      InducedCategory.hom_ext (CommRingCat.hom_ext hg)⟩
  have : F.EssSurj := ⟨fun Y => ⟨Y, ⟨Iso.refl Y⟩⟩⟩
  have : F.IsEquivalence := {}
  exact ⟨F.asEquivalence⟩
