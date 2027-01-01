import OMAStatements.S_mo_257923_c2

open OMA.S_mo_257923_c2 Filter

private theorem inversion (a b : ℕ → ℂ) (c : ℂ) :
    (∀ n ≠ 0, delta c b n = a n) ↔
    ∀ n ≠ 0, b n = partialCoeff a n + (c - a 0) := by
  have step (n : ℕ) : partialCoeff a (n+1) = partialCoeff a n + a (n+1) :=
    Finset.sum_range_succ _ _
  have init : partialCoeff a 0 = a 0 := by simp [partialCoeff]
  constructor
  · intro h n
    induction n with
    | zero => simp
    | succ n ih =>
      intro _
      have e := h (n+1) (Nat.succ_ne_zero _)
      rw [delta, sub_eq_iff_eq_add] at e
      rw [e, step]
      by_cases hn : n = 0
      · rw [if_pos hn, hn, init]
        ring
      · rw [if_neg hn, ih hn]
        ring
  · intro h n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [delta, h _ hn, step]
    by_cases hm : m = 0
    · rw [if_pos hm, hm, init]
      ring
    · rw [if_neg hm, h m hm]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_257923_c2.main := by
  constructor
  · intro a b
    simpa using (inversion a b (a 0)).symm
  · intro a ha c b
    rw [← inversion]
    constructor
    · rintro ⟨hd, he⟩ n hn
      exact LSeries.eq_of_LSeries_eventually_eq hd ha he hn
    · intro h
      have eq : ∀ {n : ℕ}, n ≠ 0 → delta c b n = a n := fun {n} => h n
      exact ⟨(LSeries.abscissaOfAbsConv_congr eq).symm ▸ ha,
        Eventually.of_forall fun x => LSeries_congr eq x⟩
