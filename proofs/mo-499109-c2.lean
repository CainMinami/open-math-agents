import OMAStatements.S_mo_499109_c2
import Mathlib

namespace PPBasis
open OMA.S_mo_499109_c2

variable {M : Type} [Ring M] [StarRing M] [Algebra ℂ M] {N : Subalgebra ℂ M} {E : M → M}

omit [Algebra ℂ M] in
lemma right_exp (hst : ∀ y, E (star y) = star (E y)) {n : ℕ} {b : Fin n → M} (hb : IsBasis E b)
    (y : M) : ∑ i, E (y * b i) * star (b i) = y := by
  have h := congrArg star (hb (star y))
  rw [star_star, star_sum] at h
  conv_rhs => rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_mul, ← hst, star_mul, star_star, star_star]

omit [Algebra ℂ M] in
lemma indep (hst : ∀ y, E (star y) = star (E y)) {n m : ℕ} {b : Fin n → M} (hb : IsBasis E b)
    {c : Fin m → M} (hc : IsBasis E c) : ∑ i, c i * star (c i) = ∑ i, b i * star (b i) := by
  calc ∑ i, c i * star (c i) = ∑ j, c j * ∑ i, E (star (c j) * b i) * star (b i) := by
        refine Finset.sum_congr rfl fun j _ => ?_; rw [right_exp hst hb]
    _ = ∑ i, (∑ j, c j * E (star (c j) * b i)) * star (b i) := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
    _ = ∑ i, b i * star (b i) := by
        refine Finset.sum_congr rfl fun i _ => ?_; rw [hc]

lemma central (hN : ∀ y, E y ∈ N) (hst : ∀ y, E (star y) = star (E y)) {n : ℕ} {b : Fin n → M}
    (hb : IsBasis E b) (x : M) (hx : ∀ a ∈ N, a * x = x * a) (y : M) :
    y * ∑ i, b i * x * star (b i) = (∑ i, b i * x * star (b i)) * y := by
  calc y * ∑ i, b i * x * star (b i) = ∑ i, (y * b i) * x * star (b i) := by
        rw [Finset.mul_sum]; simp only [mul_assoc]
    _ = ∑ i, (∑ j, b j * E (star (b j) * (y * b i))) * x * star (b i) := by
        refine Finset.sum_congr rfl fun i _ => ?_; rw [hb]
    _ = ∑ j, b j * x * ∑ i, E (star (b j) * y * b i) * star (b i) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [mul_assoc (star (b j)) y, mul_assoc (b j), mul_assoc (b j), mul_assoc (b j),
          hx _ (hN _), ← mul_assoc, mul_assoc, mul_assoc]
    _ = (∑ i, b i * x * star (b i)) * y := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [right_exp hst hb]; simp only [mul_assoc]

lemma scalar (hN : ∀ y, E y ∈ N) (hst : ∀ y, E (star y) = star (E y)) (τ : M →ₗ[ℂ] ℂ)
    (h1 : τ 1 = 1) (htr : ∀ a b, τ (a * b) = τ (b * a))
    (hf : ∀ a : M, (∀ y, y * a = a * y) → ∃ c : ℂ, a = algebraMap ℂ M c) {n : ℕ} {b : Fin n → M}
    (hb : IsBasis E b) (hb' : IsBasis E (fun i => star (b i))) (x : M)
    (hx : ∀ a ∈ N, a * x = x * a) :
    ∑ i, b i * x * star (b i) = algebraMap ℂ M (τ (∑ i, b i * star (b i)) * τ x) := by
  have hτa : ∀ c : ℂ, τ (algebraMap ℂ M c) = c := fun c => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_eq_mul, mul_one]
  have hS := indep hst hb hb'
  simp only [star_star] at hS
  obtain ⟨d, hd⟩ := hf _ (central hN hst hb 1 (fun a _ => by simp))
  simp only [mul_one] at hd
  obtain ⟨c, hc⟩ := hf _ (central hN hst hb x hx)
  rw [hc, hd, hτa]
  congr 1
  have : τ (∑ i, b i * x * star (b i)) = τ ((∑ i, star (b i) * b i) * x) := by
    rw [map_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [htr, ← mul_assoc]
  rw [hc, hτa, hS, hd, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul,
    smul_eq_mul] at this
  exact this

end PPBasis

open PPBasis OMA.S_mo_499109_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_499109_c2.main := by
  intro M _ _ _ N E hN hst
  refine ⟨fun n b hb => ⟨right_exp hst hb, fun m c hc => indep hst hb hc,
    central hN hst hb, fun hb' => ?_⟩, fun τ h1 htr hf n b hb hb' x hx => ⟨?_, ?_⟩⟩
  · have := indep hst hb hb'
    simpa only [star_star] using this
  · exact scalar hN hst τ h1 htr hf hb hb' x hx
  · have hb'' : IsBasis E (fun i => star (star (b i))) := by simpa only [star_star] using hb
    have := scalar hN hst τ h1 htr hf hb' hb'' x hx
    simp only [star_star] at this
    rw [this]
    have hS := indep hst hb hb'
    simp only [star_star] at hS
    rw [hS]
