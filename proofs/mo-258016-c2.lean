import OMAStatements.S_mo_258016_c2

open Finset OMA.S_mo_258016_c2

namespace OMA.S_mo_258016_c2

variable {k : ℕ}

private lemma support (z : Fin k → ℕ) (S : Finset (Fin k)) :
    (∏ i ∈ S, (z i + 1)).primeFactors = S.biUnion fun i => (z i + 1).primeFactors := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [prod_insert ha, Nat.primeFactors_mul (by omega)
      (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.succ_ne_zero _), ih, biUnion_insert]

private def event (N : ℕ) (f : Fin k → ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun i => (range N).filter fun x => f i ∣ x + 1

private lemma union_eq (k N : ℕ) :
    successful k N = (assignments k N).biUnion (event N) := by
  classical
  ext z
  simp only [successful, assignments, event, mem_filter, Fintype.mem_piFinset,
    mem_range, mem_biUnion, support]
  rw [all_card_le_biUnion_card_iff_exists_injective]
  constructor
  · rintro ⟨hz, f, hf, hp⟩
    refine ⟨f, ⟨fun i => ⟨?_, Nat.prime_of_mem_primeFactors (hp i)⟩, hf⟩,
      fun i => ⟨hz i, Nat.dvd_of_mem_primeFactors (hp i)⟩⟩
    have := Nat.le_of_mem_primeFactors (hp i)
    specialize hz i
    omega
  · rintro ⟨f, ⟨hp, hf⟩, hz⟩
    exact ⟨fun i => (hz i).1, f, hf, fun i =>
      (hp i).2.mem_primeFactors (hz i).2 (Nat.succ_ne_zero _)⟩

private lemma intersection_card (N : ℕ) (T : Finset (Fin k → ℕ)) (h : T.Nonempty) :
    (T.inf' h (event N)).card = ∏ i : Fin k, N / T.lcm (fun f => f i) := by
  have he : T.inf' h (event N) = Fintype.piFinset fun i =>
      (range N).filter fun x => T.lcm (fun f => f i) ∣ x + 1 := by
    ext z
    simp only [mem_inf', event, Fintype.mem_piFinset, mem_filter, Finset.lcm_dvd_iff]
    obtain ⟨g, hg⟩ := h
    exact ⟨fun hz i => ⟨(hz g hg i).1, fun f hf => (hz f hf i).2⟩,
      fun hz f hf i => ⟨(hz i).1, (hz i).2 f hf⟩⟩
  rw [he, Fintype.card_piFinset]
  exact prod_congr rfl fun i _ => Nat.card_multiples _ _

end OMA.S_mo_258016_c2

theorem OMA.solution : type_of% @OMA.S_mo_258016_c2.main := by
  intro k N _ _
  rw [union_eq]
  congr 1
  rw [← Int.cast_natCast, inclusion_exclusion_card_biUnion]
  simp_rw [intersection_card]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow]
