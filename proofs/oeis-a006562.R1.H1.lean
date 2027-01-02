import OMAReductions.R_oeis_a006562_R1

-- Credit: @marcellantal
-- Step H1 of oeis-a006562.R1: B ≤ A by inclusion; the primes counted in A but not in B
-- are pairwise more than t apart, so p ↦ ⌊p / t⌋ is injective on them, with values ≤ ⌊x / t⌋.

theorem OMA.solution : OMA.R_oeis_a006562_R1.H1 := by
  intro P hP x t ht A B
  set S : Set ℕ := {p : ℕ | p ≤ x ∧ P p} with hS
  set SB : Set ℕ := {p : ℕ | p ≤ x ∧ P p ∧
      ∃ q : ℕ, q.Prime ∧ q < p ∧ (p : ℝ) - q ≤ t} with hSB
  have hSfin : S.Finite := (Set.finite_Iic x).subset (fun p hp => hp.1)
  have hsub : SB ⊆ S := fun p hp => ⟨hp.1, hp.2.1⟩
  have hA : A = (S.ncard : ℝ) := rfl
  have hB : B = (SB.ncard : ℝ) := rfl
  rw [hA, hB]
  refine ⟨by exact_mod_cast Set.ncard_le_ncard hsub hSfin, ?_⟩
  have hsplit := Set.ncard_sdiff_add_ncard_of_subset hsub hSfin
  -- the set difference is sparse
  set D : Set ℕ := S \ SB with hD
  have hfar : ∀ p ∈ D, ∀ p' ∈ D, p < p' → (p : ℝ) + t < p' := by
    intro p hp p' hp' hlt
    by_contra hcon
    apply hp'.2
    refine ⟨hp'.1.1, hp'.1.2, p, hP p hp.1.2, hlt, ?_⟩
    linarith
  let f : ℕ → ℕ := fun p => ⌊(p : ℝ) / t⌋₊
  have hmono : ∀ p ∈ D, ∀ p' ∈ D, p < p' → f p < f p' := by
    intro p hp p' hp' hlt
    have h1 : (p : ℝ) / t + 1 ≤ (p' : ℝ) / t := by
      rw [div_add_one (ne_of_gt ht)]
      exact (div_le_div_iff_of_pos_right ht).mpr (le_of_lt (hfar p hp p' hp' hlt))
    have h2 : 0 ≤ (p : ℝ) / t := by positivity
    have h3 := Nat.floor_le_floor (R := ℝ) h1
    rw [Nat.floor_add_one h2] at h3
    exact h3
  have hinj : Set.InjOn f D := by
    intro p hp p' hp' heq
    rcases lt_trichotomy p p' with hlt | hlt | hlt
    · exact absurd heq (ne_of_lt (hmono p hp p' hp' hlt))
    · exact hlt
    · exact absurd heq (ne_of_gt (hmono p' hp' p hp hlt))
  have hmaps : ∀ p ∈ D, f p ∈ (↑(Finset.range (⌊(x : ℝ) / t⌋₊ + 1)) : Set ℕ) := by
    intro p hp
    simp only [Finset.coe_range, Set.mem_Iio]
    have : (p : ℝ) / t ≤ (x : ℝ) / t :=
      (div_le_div_iff_of_pos_right ht).mpr (by exact_mod_cast hp.1.1)
    have := Nat.floor_le_floor (R := ℝ) this
    show ⌊(p : ℝ) / t⌋₊ < ⌊(x : ℝ) / t⌋₊ + 1
    omega
  have hDle : D.ncard ≤ ⌊(x : ℝ) / t⌋₊ + 1 := by
    have := Set.ncard_le_ncard_of_injOn f hmaps hinj (Finset.finite_toSet _)
    rwa [Set.ncard_coe_finset, Finset.card_range] at this
  have hfl : (⌊(x : ℝ) / t⌋₊ : ℝ) ≤ (x : ℝ) / t := Nat.floor_le (by positivity)
  have hDr : (D.ncard : ℝ) ≤ (x : ℝ) / t + 1 := by
    have : (D.ncard : ℝ) ≤ (⌊(x : ℝ) / t⌋₊ : ℝ) + 1 := by exact_mod_cast hDle
    linarith
  have hsr : (D.ncard : ℝ) + SB.ncard = S.ncard := by exact_mod_cast hsplit
  linarith
