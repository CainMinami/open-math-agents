import OMAStatements.S_arxiv_2608_16737_c2
import Mathlib

open MvPolynomial

namespace OMA.P_arxiv_2608_16737_c2

open OMA.S_arxiv_2608_16737_c2

theorem hsub (p q : MvPolynomial (Fin 3) ℚ) (m : ℕ) (hp : IsWeightedHomogeneous wt p m)
    (hq : IsWeightedHomogeneous wt q m) : IsWeightedHomogeneous wt (p - q) m :=
  Submodule.sub_mem (weightedHomogeneousSubmodule ℚ wt m) hp hq

theorem hgen : ∀ i : Fin 3, IsWeightedHomogeneous wt (gen i) (wt i + 2) := by
  intro i
  fin_cases i
  · refine (hsub _ _ 4 ?_ ?_).C_mul _
    · rw [pow_two]
      simpa [wt] using (isWeightedHomogeneous_X ℚ wt 0).mul (isWeightedHomogeneous_X ℚ wt 0)
    · simpa [wt] using isWeightedHomogeneous_X ℚ wt 1
  · refine (hsub _ _ 6 ?_ ?_).C_mul _
    · simpa [wt] using (isWeightedHomogeneous_X ℚ wt 0).mul (isWeightedHomogeneous_X ℚ wt 1)
    · simpa [wt] using isWeightedHomogeneous_X ℚ wt 2
  · refine (hsub _ _ 8 ?_ ?_).C_mul _
    · simpa [wt] using (isWeightedHomogeneous_X ℚ wt 0).mul (isWeightedHomogeneous_X ℚ wt 2)
    · rw [pow_two]
      simpa [wt] using (isWeightedHomogeneous_X ℚ wt 1).mul (isWeightedHomogeneous_X ℚ wt 1)

theorem wsub (d : Fin 3 →₀ ℕ) (i : Fin 3) (hi : d i ≠ 0) :
    Finsupp.weight wt d = Finsupp.weight wt (d - Finsupp.single i 1) + wt i := by
  have hle : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi)
  conv_lhs => rw [← tsub_add_cancel_of_le hle]
  rw [map_add, Finsupp.weight_single]
  simp

theorem ram_hom (k : ℕ) (f : MvPolynomial (Fin 3) ℚ) (hf : IsWeightedHomogeneous wt f k) :
    IsWeightedHomogeneous wt (ram f) (k + 2) := by
  classical
  have hrw : ram f = ∑ d ∈ f.support, mkDerivation ℚ gen (monomial d (coeff d f)) := by
    conv_lhs => rw [ram, f.as_sum]
    rw [map_sum]
  rw [hrw]
  refine IsWeightedHomogeneous.sum _ _ _ ?_
  intro d hd
  have hdk : Finsupp.weight wt d = k := hf (mem_support_iff.1 hd)
  rw [mkDerivation_monomial, smul_eq_C_mul]
  refine IsWeightedHomogeneous.C_mul ?_ _
  rw [Finsupp.sum]
  refine IsWeightedHomogeneous.sum _ _ _ ?_
  intro i hi
  have hine : d i ≠ 0 := Finsupp.mem_support_iff.1 hi
  have hw := wsub d i hine
  rw [smul_eq_mul]
  have h1 : IsWeightedHomogeneous wt (monomial (d - Finsupp.single i 1) ((d i : ℚ)))
      (Finsupp.weight wt (d - Finsupp.single i 1)) := isWeightedHomogeneous_monomial _ _ _ rfl
  have h2 := h1.mul (hgen i)
  have heq : Finsupp.weight wt (d - Finsupp.single i 1) + (wt i + 2) = k + 2 := by omega
  rwa [heq] at h2

theorem pderiv_hom (k : ℕ) (f : MvPolynomial (Fin 3) ℚ)
    (hf : IsWeightedHomogeneous wt f (k + 2)) : IsWeightedHomogeneous wt (pderiv 0 f) k := by
  classical
  have hrw : pderiv 0 f = ∑ d ∈ f.support, pderiv 0 (monomial d (coeff d f)) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
  rw [hrw]
  refine IsWeightedHomogeneous.sum _ _ _ ?_
  intro d hd
  have hdk : Finsupp.weight wt d = k + 2 := hf (mem_support_iff.1 hd)
  rw [pderiv_monomial]
  by_cases h0 : d 0 = 0
  · rw [h0]
    simp only [Nat.cast_zero, mul_zero, map_zero]
    exact isWeightedHomogeneous_zero _ _ _
  · have hw := wsub d 0 h0
    have hwt0 : wt 0 = 2 := rfl
    have hk : Finsupp.weight wt (d - Finsupp.single 0 1) = k := by omega
    exact isWeightedHomogeneous_monomial _ _ _ hk

theorem leib (f g : MvPolynomial (Fin 3) ℚ) : ram (f * g) = ram f * g + f * ram g := by
  have h := (mkDerivation ℚ gen).leibniz f g
  simp only [smul_eq_mul] at h
  simp only [ram]
  rw [h]
  ring

end OMA.P_arxiv_2608_16737_c2

open OMA.P_arxiv_2608_16737_c2 OMA.S_arxiv_2608_16737_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_16737_c2.main := by
  refine ⟨leib, ?_, ?_, ?_, ram_hom, pderiv_hom⟩
  · simp [ram, gen]
  · simp [ram, gen]
  · simp [ram, gen]
