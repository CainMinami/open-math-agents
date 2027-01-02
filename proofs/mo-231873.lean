import OMAStatements.S_mo_231873
import Mathlib

namespace OMA.P_mo_231873

open Polynomial OMA.S_mo_231873 UniqueFactorizationMonoid

theorem solution' : ∀ (F : Type) [Field F] [Fintype F] (f a : F[X]), f ≠ 0 →
    f ∣ ∑ d ∈ monicDivisors f,
      (mu (f / d) : F[X]) * a ^ Nat.card (F[X] ⧸ Ideal.span {d}) := by
  intro F _ _ f a hf
  classical
  have hmem : ∀ d, d ∈ monicDivisors f ↔ d.Monic ∧ d ∣ f := fun d => by
    simp only [monicDivisors, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      and_iff_right_iff_imp]
    refine fun h => ⟨fun i => d.coeff i, ?_⟩
    rw [Fin.sum_univ_eq_sum_range fun i => C (d.coeff i) * X ^ i]
    exact (as_sum_range_C_mul_X_pow' d (Nat.lt_succ_of_le (natDegree_le_of_dvd h.2 hf))).symm
  set q := Fintype.card F with hq
  have hc : ∀ g : F[X], g ≠ 0 → Nat.card (F[X] ⧸ Ideal.span {g}) = q ^ g.natDegree := fun g hg => by
    have : Module.Finite F (F[X] ⧸ Ideal.span {g}) := (AdjoinRoot.powerBasis hg).finite
    rw [Module.natCard_eq_pow_finrank (K := F), finrank_quotient_span_eq_natDegree,
      Nat.card_eq_fintype_card]
  rw [Finset.sum_congr rfl fun d hd => by rw [hc d ((hmem d).1 hd).1.ne_zero]]
  refine (prod_normalizedFactors hf).symm.dvd.trans ?_
  rw [Finset.prod_multiset_count]
  have hN : ∀ x ∈ (normalizedFactors f).toFinset, Irreducible x ∧ x.Monic := fun x hx => by
    rw [Multiset.mem_toFinset] at hx
    have h := irreducible_of_normalized_factor x hx
    exact ⟨h, normalize_normalized_factor x hx ▸ monic_normalize h.ne_zero⟩
  refine Finset.prod_dvd_of_coprime (fun P hP Q hQ hPQ => ?_) fun P hP => ?_
  · exact ((hN P hP).1.coprime_iff_not_dvd.2 fun h => hPQ <|
      eq_of_monic_of_associated (hN P hP).2 (hN Q hQ).2 <|
      (hN P hP).1.associated_of_dvd (hN Q hQ).1 h).pow
  obtain ⟨hPi, hPm⟩ := hN P hP
  rw [Multiset.mem_toFinset] at hP
  have hP0 := hPi.ne_zero
  have hm := emultiplicity_eq_count_normalizedFactors hPi hf
  rw [normalize_normalized_factor P hP] at hm
  obtain ⟨hE, hE1⟩ := emultiplicity_eq_coe.1 hm
  have hE0 := Multiset.count_pos.2 hP
  generalize Multiset.count P (normalizedFactors f) = E at hE hE1 hE0 ⊢
  have hfd : ∀ d, d ∣ f → d * (f / d) = f := fun d hd =>
    EuclideanDomain.mul_div_cancel' (ne_zero_of_dvd_ne_zero hf hd) hd
  have F4 : ∀ d, d ∣ f → ¬ P ^ E ∣ d → P ∣ f / d := fun d hd h => by
    by_contra hc
    exact h (hPi.prime.pow_dvd_of_dvd_mul_right E hc ((hfd d hd).symm ▸ hE))
  have hmul : ∀ d, d ∣ f → ¬ P ^ E ∣ d → P * d ∣ f := fun d hd h => by
    rw [mul_comm, ← hfd d hd]
    exact mul_dvd_mul_left d (F4 d hd h)
  set B := (monicDivisors f).filter fun d => ¬ P ^ E ∣ d ∧ P ^ E ∣ P * d
  rw [← Finset.sum_subset (s₁ := B.image (P * ·) ∪ B), Finset.sum_union,
    Finset.sum_image (mul_right_injective₀ hP0).injOn, ← Finset.sum_add_distrib]
  · refine Finset.dvd_sum fun d hd => ?_
    obtain ⟨hdS, hnd, hdP⟩ := Finset.mem_filter.1 hd
    obtain ⟨hdm, hdf⟩ := (hmem d).1 hdS
    have hd0 := hdm.ne_zero
    obtain ⟨h, hh⟩ := F4 d hdf hnd
    have hf' : P * d * h = f := by rw [mul_comm P, mul_assoc, ← hh, hfd d hdf]
    have h2 : f / (P * d) = h := by rw [← hf', mul_div_cancel_left₀ _ (mul_ne_zero hP0 hd0)]
    have hh0 : h ≠ 0 := right_ne_zero_of_mul (hf' ▸ hf)
    have hPh : ¬ P ∣ h := fun hc => hE1 (hf' ▸ pow_succ P E ▸ mul_dvd_mul hdP hc)
    have hmu : mu (P * h) = -mu h := by
      simp only [mu, squarefree_mul_iff, (hPi.coprime_iff_not_dvd.2 hPh).isRelPrime, hPi.squarefree, true_and,
        normalizedFactors_mul hP0 hh0, normalizedFactors_irreducible hPi,
        Multiset.card_add, Multiset.card_singleton, pow_add]
      split_ifs <;> ring
    have hPa : P ∣ a ^ q ^ P.natDegree - a := by
      have := Fact.mk hPi
      have := (AdjoinRoot.powerBasis hP0).finite
      have := Module.finite_of_finite F (M := AdjoinRoot P)
      let := Fintype.ofFinite (AdjoinRoot P)
      rw [← AdjoinRoot.mk_eq_mk, map_pow, ← show Fintype.card (AdjoinRoot P) = q ^ P.natDegree from
        Fintype.card_eq_nat_card.trans (hc P hP0), FiniteField.pow_card]
    have h3 := natDegree_le_of_dvd hdP (mul_ne_zero hP0 hd0)
    rw [natDegree_pow, natDegree_mul hP0 hd0] at h3
    have h4 : d.natDegree < q ^ d.natDegree := Nat.lt_pow_self Fintype.one_lt_card
    have h5 : E ≤ q ^ d.natDegree := by nlinarith [hPi.natDegree_pos]
    have h1 := map_sub (FiniteField.frobeniusAlgHom F F[X] ^ d.natDegree) (a ^ q ^ P.natDegree) a
    simp only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, ← hq, ← pow_mul,
      ← pow_add] at h1
    rw [h2, hh, natDegree_mul hP0 hd0, hmu, Int.cast_neg, neg_mul, ← sub_eq_add_neg, ← mul_sub, ← h1]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow P h5).trans (pow_dvd_pow_of_dvd hPa _)) _
  · exact Finset.disjoint_left.2 fun x hx h => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      exact (Finset.mem_filter.1 h).2.1 (Finset.mem_filter.1 hy).2.2
  · refine Finset.union_subset (Finset.image_subset_iff.2 fun d hd => ?_) (Finset.filter_subset _ _)
    obtain ⟨hdS, hnd, -⟩ := Finset.mem_filter.1 hd
    obtain ⟨hdm, hdf⟩ := (hmem d).1 hdS
    exact (hmem _).2 ⟨hPm.mul hdm, hmul d hdf hnd⟩
  · intro x hx hxB
    obtain ⟨hxm, hxf⟩ := (hmem x).1 hx
    have hxP : ¬ P ^ E ∣ P * x := fun h => hxB <| by
      rw [Finset.mem_union, Finset.mem_image]
      by_cases h1 : P ^ E ∣ x
      · obtain ⟨y, rfl⟩ := (dvd_pow_self P hE0.ne').trans h1
        exact .inl ⟨y, Finset.mem_filter.2 ⟨(hmem y).2 ⟨hPm.of_mul_monic_left hxm,
          (dvd_mul_left y P).trans hxf⟩,
          fun h2 => hE1 (pow_succ' P E ▸ (mul_dvd_mul_left P h2).trans hxf), h1⟩, rfl⟩
      · exact .inr (Finset.mem_filter.2 ⟨hx, h1, h⟩)
    obtain ⟨h, hh⟩ := F4 x hxf fun h => hxP (h.mul_left P)
    have : P ∣ h := by_contra fun hc => hxP <| hPi.prime.pow_dvd_of_dvd_mul_right E hc <| by
      rwa [mul_comm P, mul_assoc, ← hh, hfd x hxf]
    simp [show mu (f / x) = 0 from if_neg fun hs => hPi.not_isUnit (hs P (hh ▸ mul_dvd_mul_left P this))]

end OMA.P_mo_231873

theorem OMA.solution : type_of% @OMA.S_mo_231873.main := OMA.P_mo_231873.solution'
