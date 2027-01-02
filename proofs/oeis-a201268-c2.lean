import OMAStatements.S_oeis_a201268_c2

open OMA.S_oeis_a201268_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a201268_c2.main := by
  intro d _
  have up : ∀ x z : ℤ, extremal d x → onCurve d z → x < z → extremal d z := by
    rintro x z ⟨y, hy, pos, lo, hi⟩ ⟨w, hw⟩ hx
    have xn : 0 ≤ x := by
      by_contra! h
      have : x ^ 3 < 0 := by nlinarith [mul_neg_of_pos_of_neg (sq_pos_of_neg h) h]
      nlinarith [sq_nonneg (2 * (y : ℤ) - 1)]
    have cubes : x ^ 3 < z ^ 3 := by gcongr
    have yw : (y : ℤ) < w := by
      by_contra! h
      have : (w : ℤ) ^ 2 ≤ (y : ℤ) ^ 2 := by gcongr
      linarith
    refine ⟨w, hw, by omega, ?_, ?_⟩ <;> linarith
  refine ⟨up, ?_⟩
  intro e he x
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · obtain ⟨y, hy, _⟩ := hx
      exact ⟨y, hy⟩
    · intro s hs
      apply Finset.card_lt_card
      refine ⟨fun z hz => (he z).mpr (up x z hx (hs z hz).1 (hs z hz).2), ?_⟩
      intro h
      exact lt_irrefl x (hs x (h ((he x).mpr hx))).2
  · rintro ⟨hc, rank⟩
    by_contra hn
    apply lt_irrefl e.card
    apply rank e
    intro z hz
    have ez := (he z).mp hz
    obtain ⟨w, hw, _⟩ := ez
    refine ⟨⟨w, hw⟩, ?_⟩
    rcases lt_trichotomy x z with h | h | h
    · exact h
    · exact False.elim (hn (h.symm ▸ (he z).mp hz))
    · exact False.elim (hn (up z x ((he z).mp hz) hc h))
