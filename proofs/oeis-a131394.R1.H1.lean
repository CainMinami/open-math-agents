import OMAReductions.R_oeis_a131394_R1

/-!
Injectivity of the reconstructed A131394 displacements.

Each step inserts a displacement that the rule has just excluded from the finite
set stored so far: a downward move by the filter on `down`, an upward move
because the least allowed positive step exists (only finitely many positions
and displacements have been used). Earlier displacements remain in that set.
-/

open OMA.S_oeis_a131394 Finset

lemma deltas_step (k : ℕ) :
    (trajectory (k + 1)).deltas = insert (d (k + 1)) (trajectory k).deltas := by
  simp [trajectory, next, d]

lemma deltas_covers (k i : ℕ) (hi : i ≤ k) : d i ∈ (trajectory k).deltas := by
  induction k with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hi
    simp [d, trajectory]
  | succ k ih =>
    rw [deltas_step]
    by_cases hik : i ≤ k
    · exact mem_insert_of_mem (ih hik)
    · have : i = k + 1 := by omega
      subst this
      exact mem_insert_self _ _

/-- A positive displacement avoiding every position and every displacement already stored. -/
lemma up_escape (s : State) : ∃ h : ℕ, upOK s h := by
  let A := s.positions.sum id
  let B := (s.deltas.image Int.natAbs).sum id
  refine ⟨A + B + 1, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · omega
  · intro hz
    have hmem : A + B + 1 ∈ s.deltas.image Int.natAbs :=
      mem_image.mpr ⟨((A + B + 1 : ℕ) : ℤ), hz, Int.natAbs_natCast _⟩
    have hle := single_le_sum (f := fun n : ℕ => n) (fun _ _ => Nat.zero_le _) hmem
    simp only [id, A, B] at hle
    omega
  · intro hp
    have hle := single_le_sum (f := fun n : ℕ => n) (fun _ _ => Nat.zero_le _) hp
    simp only [id, A] at hle
    omega

lemma fresh (k : ℕ) : d (k + 1) ∉ (trajectory k).deltas := by
  let s := trajectory k
  have hd : d (k + 1) = ((target s : ℤ) - s.current) := by
    unfold d
    rw [show trajectory (k + 1) = next s from rfl]
    unfold next
    rfl
  rw [hd]
  classical
  by_cases hdown : (down s).Nonempty
  · have ht : target s = (down s).max' hdown := by
      unfold target
      rw [dif_pos hdown]
    rw [ht]
    have hy := mem_filter.mp ((down s).max'_mem hdown)
    rcases hy with ⟨_, rest⟩
    rcases rest with ⟨_, _, hnot, _⟩
    exact hnot
  · let t : ℕ := sInf {h : ℕ | upOK s h}
    have ht : target s = s.current + t := by
      unfold target
      rw [dif_neg hdown]
    rw [ht]
    obtain ⟨h0, hup⟩ := up_escape s
    have hne : ({h : ℕ | upOK s h} : Set ℕ).Nonempty := ⟨h0, hup⟩
    have hmem : upOK s t := by
      simpa [t] using Nat.sInf_mem hne
    have hsub : ((s.current + t : ℕ) : ℤ) - s.current = (t : ℤ) := by
      omega
    rw [hsub]
    rcases hmem with ⟨_, hnot, _⟩
    exact hnot

lemma distinct {i j : ℕ} (hij : i < j) : d i ≠ d j := by
  have hi : d i ∈ (trajectory (j - 1)).deltas :=
    deltas_covers (j - 1) i (by omega)
  have hj : d j ∉ (trajectory (j - 1)).deltas := by
    have eq : j = (j - 1) + 1 := by omega
    rw [eq]
    exact fresh (j - 1)
  intro h
  exact hj (h ▸ hi)

theorem OMA.solution : OMA.R_oeis_a131394_R1.H1 := by
  intro i j hij
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij (distinct h)
  · exact h
  · exact absurd hij.symm (distinct h)
