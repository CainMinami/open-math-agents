import OMAStatements.S_mo_381946_c2
import Mathlib

namespace MO381946C2
open OMA.S_mo_381946_c2 MvPolynomial

variable {n : ℕ}

/-- Polynomials all of whose monomials have degree at least `k`. -/
def High (k : ℕ) (p : MvPolynomial (Fin n) ℚ) : Prop := ∀ d ∈ p.support, k ≤ d.degree

theorem high_ideal (k : ℕ) : ∃ P : Ideal (MvPolynomial (Fin n) ℚ), ∀ p, p ∈ P ↔ High k p := by
  classical
  refine ⟨{ carrier := {p | High k p}, add_mem' := ?_, zero_mem' := ?_, smul_mem' := ?_ }, fun p => Iff.rfl⟩
  · intro a b ha hb d hd
    rcases Finset.mem_union.1 (support_add hd) with h | h
    · exact ha d h
    · exact hb d h
  · intro d hd; simp at hd
  · intro c p hp d hd
    obtain ⟨a, _, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul c p hd)
    rw [map_add]
    exact (hp b hb).trans (Nat.le_add_left _ _)

/-- The exponent of `x_i^a x_j^(k-a)`. -/
noncomputable def dd (i j : Fin n) (k : ℕ) (a : Fin (k + 1)) : Fin n →₀ ℕ :=
  Finsupp.single i (a : ℕ) + Finsupp.single j (k - a)

theorem dd_degree (i j : Fin n) (k : ℕ) (a : Fin (k + 1)) : (dd i j k a).degree = k := by
  rw [dd, map_add, Finsupp.degree_single, Finsupp.degree_single]
  have := a.2; omega

theorem dd_inj (i j : Fin n) (hij : i ≠ j) (k : ℕ) : Function.Injective (dd i j k) := by
  intro a b h
  have := congrArg (fun d => d i) h
  simp [dd, hij.symm] at this
  exact Fin.ext this

theorem gen_eq (i j : Fin n) (k : ℕ) (a : Fin (k + 1)) :
    (X i ^ (a : ℕ) * X j ^ (k - a) : MvPolynomial (Fin n) ℚ) = monomial (dd i j k a) 1 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul, dd]

theorem coeff_mul_high (k : ℕ) (f p : MvPolynomial (Fin n) ℚ) (hp : High k p) (d : Fin n →₀ ℕ)
    (hd : d.degree = k) : coeff d (f * p) = constantCoeff f * coeff d p := by
  classical
  rw [coeff_mul, Finset.sum_eq_single ((0 : Fin n →₀ ℕ), d)]
  · rfl
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    by_cases hb : coeff b p = 0
    · rw [hb, mul_zero]
    · exfalso
      have h1 := hp b (mem_support_iff.2 hb)
      have h2 : a.degree + b.degree = k := by rw [← map_add, hab, hd]
      have h3 : a.degree = 0 := by omega
      rw [Finsupp.degree_eq_zero_iff] at h3
      subst h3
      simp at hab
      exact hne (by rw [hab])
  · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add d)) h

theorem not_span (i j : Fin n) (hij : i ≠ j) (k : ℕ) (S : Finset (MvPolynomial (Fin n) ℚ)) (hS : S.card ≤ k)
    (h : Ideal.span (S : Set (MvPolynomial (Fin n) ℚ)) = powIdeal i j k) : False := by
  classical
  obtain ⟨P, hP⟩ := high_ideal (n := n) k
  have hIP : powIdeal i j k ≤ P := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨a, rfl⟩
    rw [SetLike.mem_coe, hP]
    show High k (X i ^ (a : ℕ) * X j ^ (k - a))
    rw [gen_eq]
    intro d hd
    rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hd
    rw [hd, dd_degree]
  let Φ : MvPolynomial (Fin n) ℚ →ₗ[ℚ] (Fin (k + 1) → ℚ) := LinearMap.pi fun a => lcoeff ℚ (dd i j k a)
  have hΦ : ∀ p a, Φ p a = coeff (dd i j k a) p := fun p a => rfl
  let W := Submodule.span ℚ (Φ '' (S : Set (MvPolynomial (Fin n) ℚ)))
  have hW : ∀ p ∈ powIdeal i j k, Φ p ∈ W := by
    intro p hp
    rw [← h] at hp
    obtain ⟨f, -, rfl⟩ := Submodule.mem_span_finset.1 hp
    rw [map_sum]
    refine Submodule.sum_mem _ fun s hs => ?_
    have hsP : High k s := (hP s).1 (hIP (h ▸ Ideal.subset_span hs))
    have : Φ (f s • s) = constantCoeff (f s) • Φ s := by
      funext a
      rw [hΦ, smul_eq_mul, coeff_mul_high k _ _ hsP _ (dd_degree i j k a)]
      rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hs, rfl⟩)
  have htop : W = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun ℚ (Fin (k + 1))).span_eq, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    have := hW _ (Ideal.subset_span ⟨a, rfl⟩)
    show _ ∈ W
    convert this using 1
    funext b
    rw [hΦ]
    show _ = coeff (dd i j k b) (X i ^ (a : ℕ) * X j ^ (k - a))
    rw [gen_eq, coeff_monomial, Pi.basisFun_apply, Pi.single_apply]
    by_cases hab : b = a
    · simp [hab]
    · rw [if_neg hab, if_neg (fun e => hab ((dd_inj i j hij k e).symm))]
  have h1 : Module.finrank ℚ W ≤ _ := finrank_span_le_card (R := ℚ) (Φ '' (S : Set (MvPolynomial (Fin n) ℚ)))
  rw [htop, finrank_top, Module.finrank_fin_fun] at h1
  have h2 : (Φ '' (S : Set (MvPolynomial (Fin n) ℚ))).toFinset.card ≤ S.card := by
    rw [Set.toFinset_image, Finset.toFinset_coe]; exact Finset.card_image_le
  omega

theorem pid_one : IsPrincipalIdealRing (MvPolynomial (Fin 1) ℚ) :=
  IsPrincipalIdealRing.of_surjective (uniqueAlgEquiv ℚ (Fin 1)).symm.toRingHom
    (uniqueAlgEquiv ℚ (Fin 1)).symm.surjective

end MO381946C2

open MO381946C2 in
theorem OMA.solution : type_of% @OMA.S_mo_381946_c2.main := by
  refine ⟨fun I => ?_, fun n i j hij k S hS h => not_span i j hij k S hS h⟩
  have := pid_one
  exact (IsPrincipalIdealRing.principal I).principal
