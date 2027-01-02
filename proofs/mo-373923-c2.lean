import OMAStatements.S_mo_373923_c2
import Mathlib

/-!
In a Noetherian local ring every prime has finite height. Take a chain of primes of maximal length
`height I` ending at `I`; its `h`-th member has height exactly `h` (Mathlib's
`Order.coe_lt_height_iff`, which uses `Order.height_eq_index_of_length_eq_height_last`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_373923_c2.main := by
  intro R _ _ I hI h hh
  let x : PrimeSpectrum R := ⟨I, hI⟩
  have hx : I.height = Order.height x := PrimeSpectrum.height_eq_orderHeight x
  have fin : Order.height x < ⊤ := by
    rw [← hx]
    exact Ideal.height_lt_top hI.ne_top
  rcases eq_or_lt_of_le hh with e | lt
  · exact ⟨I, hI, e.symm, le_rfl⟩
  · rw [hx] at lt
    obtain ⟨y, hyx, hy⟩ := (Order.coe_lt_height_iff fin).mp lt
    refine ⟨y.asIdeal, y.isPrime, ?_, hyx.le⟩
    rw [PrimeSpectrum.height_eq_orderHeight, hy]
