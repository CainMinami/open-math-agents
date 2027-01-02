import OMAReductions.R_arxiv_2012_09787_R1
import Mathlib

namespace OMA.Arxiv201209787DegreeOne

open NumberField

/-- In a number field of degree one, every algebraic integer is a rational integer. -/
theorem int_of_finrank_one (K : Type) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 1)
    (y : 𝓞 K) : ∃ z : ℤ, y = (z : 𝓞 K) := by
  obtain ⟨q, hq⟩ := (finrank_eq_one_iff_of_nonzero' (1 : K) one_ne_zero).mp hK (y : K)
  have hint : IsIntegral ℤ (q • (1 : K)) := by
    rw [hq]
    exact RingOfIntegers.isIntegral_coe y
  have hf : Function.Injective ((Algebra.ofId ℚ K).restrictScalars ℤ) :=
    (algebraMap ℚ K).injective
  have hq' : IsIntegral ℤ q := by
    rw [← isIntegral_algHom_iff _ hf]
    convert hint using 1
    simp [Algebra.smul_def]
  obtain ⟨z, hz⟩ := (IsIntegrallyClosed.isIntegral_iff (K := ℚ)).mp hq'
  refine ⟨z, ?_⟩
  ext
  rw [← hq, ← hz]
  simp [Algebra.smul_def]

end OMA.Arxiv201209787DegreeOne

theorem OMA.solution : OMA.R_arxiv_2012_09787_R1.H2 := by
  intro K _ _ hK
  refine ⟨0, 0, Fin.elim0, fun x => ?_⟩
  constructor
  · intro _
    exact ⟨Fin.elim0, fun i => i.elim0⟩
  · intro _
    exact OMA.Arxiv201209787DegreeOne.int_of_finrank_one K hK (x 0)
