import OMAStatements.S_arxiv_2302_10129_c2
import Mathlib

namespace KC2_2302_10129

lemma trace_eq {A : Type} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (η : LinearMap.BilinForm ℂ A) (hη : η.Nondegenerate)
    (hfrob : ∀ x y z : A, η (x * y) z = η x (y * z))
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ A) (a : A) :
    Algebra.trace ℂ A a = η a (∑ i, η.dualBasis hη b i * b i) := by
  set d := η.dualBasis hη b
  rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace ℂ d, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.BilinForm.dualBasis_repr_apply]
  exact hfrob a (d i) (b i)

end KC2_2302_10129

open KC2_2302_10129 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_10129_c2.main := by
  intro A _ _ _ η hη hfrob ι _ _ b
  refine ⟨trace_eq η hη hfrob b, fun hE => ?_⟩
  set E := ∑ i, η.dualBasis hη b i * b i with hEdef
  have : IsReduced A := by
    refine ⟨fun a ha => ?_⟩
    apply hη.1 a
    intro y
    obtain ⟨u, hu⟩ := hE
    have hy : y = (y * ↑u⁻¹) * E := by rw [← hu, mul_assoc, Units.inv_mul, mul_one]
    rw [hy, ← hfrob, ← trace_eq η hη hfrob b]
    have hn : IsNilpotent (a * (y * ↑u⁻¹)) := (Commute.all _ _).isNilpotent_mul_right ha
    exact (Algebra.isNilpotent_trace_of_isNilpotent hn).eq_zero
  have : IsArtinianRing A := IsArtinianRing.of_finite ℂ A
  exact IsArtinianRing.isSemisimpleRing_of_isReduced A
