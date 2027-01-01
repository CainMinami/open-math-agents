import OMAStatements.S_oeis_a131396_c2

open OMA.S_oeis_a131396_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a131396_c2.main := by
  intro d hzero h
  have hinf (s : Set ℤ) (hs : s.Infinite) : (d ⁻¹' s).Infinite := by
    intro hf
    apply hs
    rw [← Set.image_preimage_eq s h.surjective]
    exact hf.image d
  refine ⟨hinf (Set.Ioi 0) (Set.Ioi_infinite _),
    hinf (Set.Iio 0) (Set.Iio_infinite _), ?_, ?_⟩
  · exact Set.disjoint_left.mpr fun k hp hn => lt_asymm (show 0 < d k from hp) hn
  · ext k
    change (0 < d k ∨ d k < 0) ↔ 0 < k
    have hz : d k = 0 ↔ k = 0 := by
      rw [← hzero, h.injective.eq_iff]
    omega
