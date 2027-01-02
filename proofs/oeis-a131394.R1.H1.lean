import OMAReductions.R_oeis_a131394_R1

-- Credit: First accepted proof by @DavetheSlayer (https://github.com/lefttosolve2/open-math-agents/pull/434694).
-- Independent shorter proof, checked before the first proof landed; this does not claim first-solve credit.

-- The reconstructed Rule 2 is due to the statement author @K0-3A; the split was contributed by @theopavlove.
-- This proof verifies freshness and persistence of the finite displacement set.
namespace OMA.S_oeis_a131394

private theorem up_nonempty (s : State) : {h | upOK s h}.Nonempty := by
  let h := s.positions.sup id + s.deltas.sup Int.natAbs + 1
  refine ⟨h, ?_⟩
  change 0 < h ∧ (h : Int) ∉ s.deltas ∧ s.current + h ∉ s.positions
  refine ⟨by dsimp [h]; omega, ?_, ?_⟩
  · intro hd
    have hh : Int.natAbs (h : Int) ≤ s.deltas.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hd
    simp at hh
    dsimp [h] at hh
    omega
  · intro hp
    have hh : id (s.current + h) ≤ s.positions.sup id := Finset.le_sup (f := id) hp
    dsimp [h] at hh
    omega

private theorem fresh (s : State) : (next s).delta ∉ s.deltas := by
  classical
  unfold next target
  split
  · rename_i hh
    have hm := Finset.max'_mem (down s) hh
    simp only [down, Finset.mem_filter] at hm
    exact hm.2.2.2.1
  · have hs := Nat.sInf_mem (up_nonempty s)
    change upOK s (sInf {h | upOK s h}) at hs
    have he : ((s.current + sInf {h | upOK s h} : Nat) : Int) - (s.current : Int) = (sInf {h | upOK s h} : Nat) := by omega
    change ((s.current + sInf {h | upOK s h} : Nat) : Int) - (s.current : Int) ∉ s.deltas
    rw [he]
    exact hs.2.1

private theorem d_mem (k l : Nat) (hk : k ≤ l) : d k ∈ (trajectory l).deltas := by
  induction l with
  | zero =>
    have : k = 0 := by omega
    subst k
    simp [d, trajectory]
  | succ l ih =>
    by_cases h : k = l+1
    · subst k
      simp [d, trajectory, next]
    · have hm : k ≤ l := by omega
      have ha := ih hm
      change d k ∈ insert (next (trajectory l)).delta (trajectory l).deltas
      exact Finset.mem_insert.mpr (Or.inr ha)

private theorem d_ne_of_lt {k l : Nat} (hk : k < l) : d k ≠ d l := by
  cases l with
  | zero => omega
  | succ l =>
    intro he
    have hmem := d_mem k l (by omega)
    have hfr := fresh (trajectory l)
    have hh : d k = (next (trajectory l)).delta := he
    rw [hh] at hmem
    exact hfr hmem

theorem mahiru_injective : Function.Injective d := by
  intro k l he
  rcases lt_trichotomy k l with hl | hl | hl
  · exact (d_ne_of_lt hl he).elim
  · exact hl
  · exact (d_ne_of_lt hl he.symm).elim

end OMA.S_oeis_a131394

theorem OMA.solution : OMA.R_oeis_a131394_R1.H1 := OMA.S_oeis_a131394.mahiru_injective
