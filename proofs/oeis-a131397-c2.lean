import OMAStatements.S_oeis_a131397_c2

open OMA.S_oeis_a131397_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a131397_c2.main := by
  intro h
  have hinf (s : Set ℤ) (hs : s.Infinite) : (A131394 ⁻¹' s).Infinite := by
    intro hf
    apply hs
    exact (hf.image A131394).subset (by
      intro z hz
      obtain ⟨n, rfl⟩ := h.2 z
      exact ⟨n, hz, rfl⟩)
  have hn : (Set.ofPred fun n => A131394 n < 0).Infinite :=
    hinf (Set.Iio 0) (Set.Iio_infinite 0)
  have hp : (Set.ofPred fun n => 0 < A131394 n).Infinite :=
    hinf (Set.Ioi 0) (Set.Ioi_infinite 0)
  unfold A131397 A131396
  rw [Nat.range_nth_of_infinite hn, Nat.range_nth_of_infinite hp]
  ext n
  change A131394 n < 0 ↔ 0 < n ∧ ¬ 0 < A131394 n
  have hz : A131394 n = 0 ↔ n = 0 := by
    have h0 : A131394 0 = 0 := rfl
    exact ⟨fun he => h.1 (he.trans h0.symm), fun he => he.symm ▸ h0⟩
  omega
