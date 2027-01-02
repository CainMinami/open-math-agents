import OMAStatements.S_mo_285156_c2

open Polynomial OMA.S_mo_285156_c2
open scoped TensorProduct

namespace ArtinSchreierFamily

private noncomputable def cover {R : Type} [CommRing R] (a : R) : R[X] :=
  X ^ 2 + (X - C a)

private lemma shape {R : Type} [CommRing R] [Nontrivial R] (a : R) :
    (cover a).Monic ∧ 0 < (cover a).natDegree := by
  unfold cover
  constructor
  · apply monic_X_pow_add
    rw [degree_X_sub_C]
    norm_num
  · rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
    · decide
    · rw [degree_X_sub_C, degree_X_pow]
      norm_num

private lemma etale {R : Type} [CommRing R] (a : R) (h : (2 : R) = 0) :
    (cover a).Separable := by
  have hd : derivative (cover a) = 1 := by
    rw [cover, derivative_add, derivative_X_pow, derivative_sub, derivative_X, derivative_C]
    simp only [Nat.cast_ofNat, h, map_zero, zero_mul, sub_zero, zero_add]
  rw [separable_def, hd]
  exact ⟨0, 1, by simp⟩

-- At infinity a pole of z gives a pole of even order in z² + z.
private lemma noRoot (k : Type) [Field k] (z : RatFunc k) :
    z ^ 2 + z ≠ RatFunc.X := by
  intro e
  have hx : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  have hz : z ≠ 0 := by
    intro hz
    apply hx
    rw [← e, hz]
    simp
  have a := RatFunc.intDegree_add_le hz (show z ^ 2 + z ≠ 0 by rwa [e])
  rw [e, RatFunc.intDegree_X, sq, RatFunc.intDegree_mul hz hz] at a
  have eq : RatFunc.X + -z = z * z := by rw [← e]; ring
  have b := RatFunc.intDegree_add_le (neg_ne_zero.mpr hz)
    (show RatFunc.X + -z ≠ 0 by rw [eq]; exact mul_ne_zero hz hz)
  rw [eq, RatFunc.intDegree_mul hz hz, RatFunc.intDegree_X, RatFunc.intDegree_neg] at b
  omega

private lemma different (k : Type) [Field k] [CharP k 2] :
    ¬ Nonempty ((cover (0 : RatFunc k)).Gal ≃* (cover (RatFunc.X : RatFunc k)).Gal) := by
  rintro ⟨e⟩
  have hs : (cover (0 : RatFunc k)).Splits := by
    rw [show cover (0 : RatFunc k) = X * (X + C 1) by simp [cover]; ring]
    exact Splits.X.mul (Splits.X_add_C _)
  let _ := Gal.uniqueGalOfSplits _ hs
  let p := cover (RatFunc.X : RatFunc k)
  have hc : Nat.card p.Gal = 1 := (Nat.card_congr e.toEquiv).symm.trans Nat.card_unique
  have sep : p.Separable := etale _ (by simpa using CharP.cast_eq_zero (RatFunc k) 2)
  rw [Gal.card_of_separable sep, Algebra.finrank_eq_one_iff_bijective_algebraMap] at hc
  have sp : p.Splits := Splits.of_splits_map _ (SplittingField.splits p) (fun x _ => hc.2 x)
  obtain ⟨z, hz⟩ := sp.exists_eval_eq_zero (by
    rw [degree_eq_natDegree (shape _).1.ne_zero]
    exact_mod_cast (shape (RatFunc.X : RatFunc k)).2.ne')
  apply noRoot k z
  simpa [p, cover, ← add_sub_assoc, sub_eq_zero] using hz

private lemma mapCover {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a : R) :
    (cover a).map f = cover (f a) := by
  unfold cover
  rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C]

private lemma specialise (k : Type) [Field k] (u : k) :
    fibre (RatFunc k) (cover (X ⊗ₜ[k] X : k[X] ⊗[k] k[X])) (aeval u) =
      cover (algebraMap k[X] (RatFunc k) (X * C u)) := by
  unfold fibre
  rw [mapCover, mapCover]
  apply congrArg cover
  apply congrArg (algebraMap k[X] (RatFunc k))
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Algebra.TensorProduct.lift_tmul,
    AlgHom.comp_apply, aeval_X]
  rfl

private lemma exampleFamily (k : Type) [Field k] [IsAlgClosed k] [CharP k 2]
    (H : type_of% @OMA.S_mo_285156_c2.main) : False := by
  let a : k[X] ⊗[k] k[X] := X ⊗ₜ[k] X
  have h2 : (2 : k[X] ⊗[k] k[X]) = 0 := by
    simpa only [map_ofNat, map_natCast, map_zero, Nat.cast_ofNat] using
      congrArg (algebraMap k (k[X] ⊗[k] k[X])) (CharP.cast_eq_zero k 2)
  have h := H k k[X] k[X] (RatFunc k) inferInstance (cover a)
    (shape a).1 (shape a).2 (etale a h2) (aeval 0) (aeval 1)
  apply different k
  unfold a at h
  rw [specialise, specialise, map_zero, mul_zero, map_zero, map_one, mul_one,
    RatFunc.algebraMap_X] at h
  exact h

end ArtinSchreierFamily

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_285156_c2.main) :=
  ArtinSchreierFamily.exampleFamily (AlgebraicClosure (ZMod 2))
