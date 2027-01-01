import OMAStatements.S_mo_481452_c2
import Mathlib

open NumberField MeasureTheory OMA.S_mo_481452_c2

theorem OMA.solution : type_of% @OMA.S_mo_481452_c2.main := by
  classical
  intro K _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [integerCovolume, mixedEmbedding.covolume_integerLattice, ← mul_assoc, ← mul_pow,
      absNorm_differentIdeal K (𝓞 K)]
    simp [Real.sq_sqrt, abs_nonneg]
  · intro P hP
    exact dvd_differentIdeal_iff
  · intro p hp P e he
    have := Fact.mk hp
    have hmax : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
    refine pow_sub_one_dvd_differentIdeal ℤ (p := Ideal.span {(p : ℤ)}) P e ?_ ?_
    · simp [hp.ne_zero]
    · simpa [Ideal.map_span] using he
  · intro p hp
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have key := NumberField.not_dvd_discr_iff_forall_mem K (𝓞 K) hpz
    constructor
    · intro hd
      by_contra hne
      refine (key.mpr fun P hP hpP => ?_) hd
      by_contra hram
      exact hne ⟨P, hP, by exact_mod_cast hpP, dvd_differentIdeal_iff.mpr hram⟩
    · rintro ⟨P, hP, hpP, hPd⟩
      by_contra hd
      exact dvd_differentIdeal_iff.mp hPd (key.mp hd P hP (by exact_mod_cast hpP))
