import OMAStatements.S_mo_369263_c2

open OMA.S_mo_369263_c2 Polynomial
open scoped TensorProduct

namespace ChowCounterexample

lemma reduced_of_surj (k E : Type) [Field k] [Field E] [Algebra k E]
    [FiniteDimensional k E] (h : Function.Surjective (flatPullback k E E)) :
    IsReduced (E ⊗[k] E) := by
  obtain ⟨z, hz⟩ := h (fun _ => 1)
  have : IsArtinianRing (E ⊗[k] E) := isArtinian_of_tower E inferInstance
  apply isReduced_ofLocalizationMaximal
  intro J hJ
  let q : ↥(minimalPrimes (E ⊗[k] E)) := ⟨J, J.mem_minimalPrimes_of_krullDimLE_zero⟩
  have hd : (multiplicity q : ℤ) ∣ 1 := by
    rw [← show flatPullback k E E z q = 1 from congrFun hz q]
    exact dvd_mul_left _ _
  have hm : multiplicity q = 1 := by
    exact_mod_cast Int.eq_one_of_dvd_one (by positivity) hd
  let B := Localization.AtPrime J
  have hl : (Module.length B B).toNat = 1 := hm
  have hs : IsSimpleModule B B :=
    Module.length_eq_one_iff.mp (by simpa using (ENat.toNat_eq_iff one_ne_zero).mp hl)
  have hf : IsField B := Ring.isField_iff_isSimpleOrder_ideal.mpr hs.toIsSimpleOrder
  have : IsDomain B := hf.isDomain
  exact inferInstanceAs (IsReduced B)

lemma square_descends (k E : Type) [Field k] [Field E] [Algebra k E] [CharP k 2]
    [IsReduced (E ⊗[k] E)] (r : E) (t : k) (hr : r ^ 2 = algebraMap k E t) :
    ∃ b : k, b ^ 2 = t := by
  have : CharP (E ⊗[k] E) 2 :=
    charP_of_injective_ringHom (algebraMap k (E ⊗[k] E)).injective 2
  have hn : IsNilpotent (Algebra.TensorProduct.includeLeftSubRight k E r) := by
    use 2
    rw [Algebra.TensorProduct.includeLeftSubRight_apply, sub_pow_char,
      Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow, hr,
      Algebra.TensorProduct.tmul_one_eq_one_tmul, sub_self]
  obtain ⟨b, hb⟩ := (Algebra.IsEffective.of_faithfullyFlat k E r).mp hn.eq_zero
  change algebraMap k E b = r at hb
  exact ⟨b, (algebraMap k E).injective (by rw [map_pow, hb, hr])⟩

end ChowCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369263_c2.main) := by
  intro h
  let k := RatFunc (ZMod 2)
  let t : k := RatFunc.X
  have ht : ∀ b : k, b ^ 2 ≠ t := by
    intro b hb
    have hb0 : b ≠ 0 := by
      intro he
      apply RatFunc.X_ne_zero (K := ZMod 2)
      simpa [he, t] using hb.symm
    have hd := congrArg RatFunc.intDegree hb
    rw [pow_two, RatFunc.intDegree_mul hb0 hb0, show RatFunc.intDegree t = 1 from
      RatFunc.intDegree_X] at hd
    omega
  let f : k[X] := X ^ 2 - C t
  have : Fact (Irreducible f) := ⟨X_pow_sub_C_irreducible_of_prime Nat.prime_two ht⟩
  let E := AdjoinRoot f
  have : Module.Finite k E := (monic_X_pow_sub_C t (by decide : 2 ≠ 0)).finite_adjoinRoot
  have := ChowCounterexample.reduced_of_surj k E (h k E E)
  have hr : AdjoinRoot.root f ^ 2 = algebraMap k E t := by
    have ha : aeval (AdjoinRoot.root f) f = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    exact sub_eq_zero.mp (by simpa only [f, map_sub, map_pow, aeval_X, aeval_C] using ha)
  obtain ⟨b, hb⟩ := ChowCounterexample.square_descends k E _ t hr
  exact ht b hb
