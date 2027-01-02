import OMAStatements.S_mo_81219_c2

open MvPolynomial
open scoped TensorProduct

namespace OMA.S_mo_81219_c2

variable {A B σ : Type} [CommRing A] [CommRing B] [Algebra A B]

private theorem lift_iff (π : MvPolynomial σ A →ₐ[A] B) (hs : Function.Surjective π)
    (f : B) :
    KaehlerDifferential.D A B f = 0 ↔
      ∃ F : MvPolynomial σ A, π F = f ∧ ∀ i : σ, π (pderiv i F) = 0 := by
  let : Algebra (MvPolynomial σ A) B := π.toRingHom.toAlgebra
  let : IsScalarTower A (MvPolynomial σ A) B :=
    IsScalarTower.of_algebraMap_eq fun a => (π.commutes a).symm
  have coords (F : MvPolynomial σ A) :
      (1 : B) ⊗ₜ[MvPolynomial σ A] KaehlerDifferential.D A (MvPolynomial σ A) F = 0 ↔
        ∀ i : σ, π (pderiv i F) = 0 := by
    let e := ((KaehlerDifferential.mvPolynomialBasis A σ).baseChange B).repr
    rw [← e.map_eq_zero_iff, Finsupp.ext_iff]
    apply forall_congr'
    intro i
    unfold e
    rw [Module.Basis.baseChange_repr_tmul, KaehlerDifferential.mvPolynomialBasis_repr_apply,
      Algebra.smul_def, mul_one, Finsupp.zero_apply]
    rfl
  constructor
  · obtain ⟨F, rfl⟩ := hs f
    intro h
    have hz : KaehlerDifferential.mapBaseChange A (MvPolynomial σ A) B
        ((1 : B) ⊗ₜ[MvPolynomial σ A] KaehlerDifferential.D A (MvPolynomial σ A) F) = 0 := by
      rw [KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
      exact h
    -- Exactness gives a relation g whose differential agrees with dF after base change.
    -- Subtracting g changes the lift while keeping its image in B.
    obtain ⟨z, hz'⟩ :=
      (KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange A (MvPolynomial σ A) B hs _).mp hz
    obtain ⟨g, rfl⟩ := Ideal.toCotangent_surjective _ z
    rw [KaehlerDifferential.kerCotangentToTensor_toCotangent] at hz'
    have hg : π g.val = 0 := RingHom.mem_ker.mp g.property
    refine ⟨F - g.val, by rw [map_sub, hg, sub_zero], (coords _).mp ?_⟩
    rw [map_sub, TensorProduct.tmul_sub, hz', sub_self]
  · rintro ⟨F, rfl, h⟩
    have hz := congrArg (KaehlerDifferential.mapBaseChange A (MvPolynomial σ A) B) ((coords F).mpr h)
    rw [KaehlerDifferential.mapBaseChange_tmul, one_smul,
      KaehlerDifferential.map_D, map_zero] at hz
    exact hz

private theorem power_of_divisible {p : ℕ} [Fact p.Prime] [CharP A p]
    (hA : ∀ a : A, ∃ b : A, b ^ p = a) (F : MvPolynomial σ A)
    (h : ∀ d ∈ F.support, ∀ i : σ, p ∣ d i) :
    ∃ G : MvPolynomial σ A, G ^ p = F := by
  choose b hb using hA
  let q (d : σ →₀ ℕ) := d.mapRange (· / p) (Nat.zero_div p)
  refine ⟨∑ d ∈ F.support, monomial (q d) (b (coeff d F)), ?_⟩
  rw [sum_pow_char]
  refine Eq.trans ?_ F.as_sum.symm
  apply Finset.sum_congr rfl
  intro d hd
  have he : p • q d = d := by
    ext i
    simpa only [q, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul] using
      Nat.mul_div_cancel' (h d hd i)
  rw [monomial_pow, he, hb]

private theorem coeff_euler (i : σ) (F : MvPolynomial σ A) (d : σ →₀ ℕ) :
    coeff d (X i * pderiv i F) = (d i : A) * coeff d F := by
  classical
  induction F using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [X_mul_pderiv_monomial, coeff_smul, nsmul_eq_mul]
    by_cases h : m = d
    · rw [h]
    · simp [coeff_monomial, h]
  | add F G hF hG => rw [map_add, mul_add, coeff_add, hF, hG, coeff_add, mul_add]

private theorem euler_suffices {p : ℕ} (hp : p.Prime) [CharP A p]
    (hA : ∀ a : A, ∃ b : A, b ^ p = a) (π : MvPolynomial σ A →ₐ[A] B)
    (stable : ∀ F : MvPolynomial σ A, π F = 0 → ∀ i : σ, π (X i * pderiv i F) = 0)
    (F : MvPolynomial σ A) (hF : ∀ i : σ, π (X i * pderiv i F) = 0) :
    ∃ G : MvPolynomial σ A, π (F - G ^ p) = 0 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  induction hs : F.support using Finset.strongInductionOn generalizing F with
  | _ s ih =>
    subst s
    by_cases hall : ∀ d ∈ F.support, ∀ i : σ, p ∣ d i
    · obtain ⟨G, hG⟩ := power_of_divisible hA F hall
      exact ⟨G, by rw [hG, sub_self, map_zero]⟩
    push Not at hall
    obtain ⟨d, hd, i, hi⟩ := hall
    obtain ⟨c, hc⟩ := IsUnit.exists_left_inv ((CharP.isUnit_natCast_iff (R := A) hp).mpr hi)
    -- Subtract a multiple of the Euler derivative to kill the term of degree d.
    -- Stability keeps all Euler derivatives of the new lift in the ideal.
    let E := X i * pderiv i F
    let H := F - C c * E
    have hcoeff (m : σ →₀ ℕ) :
        coeff m H = coeff m F - c * ((m i : A) * coeff m F) := by
      unfold H E
      rw [coeff_sub, coeff_C_mul, coeff_euler]
    have hsub : H.support ⊆ F.support := by
      intro m hm
      by_contra hn
      apply mem_support_iff.mp hm
      rw [hcoeff, notMem_support_iff.mp hn, mul_zero, mul_zero, sub_zero]
    have hlt : H.support ⊂ F.support := by
      refine (Finset.ssubset_iff_of_subset hsub).mpr ⟨d, hd, notMem_support_iff.mpr ?_⟩
      rw [hcoeff, ← mul_assoc, hc, one_mul, sub_self]
    have hH (j : σ) : π (X j * pderiv j H) = 0 := by
      unfold H
      rw [map_sub, Derivation.leibniz, pderiv_C, smul_eq_mul, smul_zero, add_zero,
        mul_sub, mul_left_comm (X j) (C c), map_sub, hF j, map_mul,
        stable E (hF i) j, mul_zero, sub_zero]
    obtain ⟨G, hG⟩ := ih _ hlt H hH rfl
    have him : π H = π F := by
      unfold H E
      rw [map_sub, map_mul, hF i, mul_zero, sub_zero]
    rw [map_sub, him] at hG
    exact ⟨G, by rw [map_sub, hG]⟩

end OMA.S_mo_81219_c2

open OMA.S_mo_81219_c2

theorem OMA.solution : type_of% @OMA.S_mo_81219_c2.main := by
  intro p hp A _ hzero hA B _ _ σ π hs
  have hB : (p : B) = 0 := by
    simpa using congrArg (algebraMap A B) hzero
  have crit :
      (∀ f : B, KaehlerDifferential.D A B f = 0 ↔ ∃ g : B, f = g ^ p) ↔
      (∀ F : MvPolynomial σ A, (∀ i : σ, π (pderiv i F) = 0) →
        ∃ G : MvPolynomial σ A, π (F - G ^ p) = 0) := by
    constructor
    · intro h F hF
      obtain ⟨g, hg⟩ := (h (π F)).mp ((lift_iff π hs _).mpr ⟨F, rfl, hF⟩)
      obtain ⟨G, rfl⟩ := hs g
      exact ⟨G, by rw [map_sub, map_pow, hg, sub_self]⟩
    · intro h f
      constructor
      · intro hf
        obtain ⟨F, rfl, hF⟩ := (lift_iff π hs f).mp hf
        obtain ⟨G, hG⟩ := h F hF
        rw [map_sub, map_pow, sub_eq_zero] at hG
        exact ⟨π G, hG⟩
      · rintro ⟨g, rfl⟩
        rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul B, hB, zero_smul]
  refine ⟨crit, fun stable => crit.mpr ?_⟩
  intro F hF
  cases subsingleton_or_nontrivial A with
  | inl h =>
    exact ⟨0, by rw [Subsingleton.elim (F - 0 ^ p) 0, map_zero]⟩
  | inr h =>
    let : CharP A p := (CharP.charP_iff_prime_eq_zero hp).mpr hzero
    exact euler_suffices hp hA π stable F fun i => by rw [map_mul, hF, mul_zero]
