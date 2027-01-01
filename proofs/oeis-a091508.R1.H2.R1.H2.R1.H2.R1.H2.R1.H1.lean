import OMAReductions.R_oeis_a091508_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

open OMA.S_oeis_a091508

-- Carry the current value along, stopping at the first hit.
private def hit : ℕ → ℕ → ℕ → Bool
  | 0, _, x => x == 1
  | r+1, j, x =>
    let d := Nat.gcd (j+2) x
    x == 1 || hit r (j+1) (if d = 1 then x + (j+2) else x/d)

private lemma sound (n r j : ℕ) (h : hit r j (b n j) = true) :
    ∃ i ≤ j + r, b n i = 1 := by
  induction r generalizing j with
  | zero => exact ⟨j,le_rfl,by simpa [hit] using h⟩
  | succ r ih =>
    simp only [hit, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with now | later
    · exact ⟨j, by omega, now⟩
    rw [show j + (r+1) = j+1+r by omega]
    apply ih
    rw [b]
    exact later

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked : ∀ i : Fin 600, hit 135 0 (601+i.val) = true := by
  decide +kernel

private lemma allCases (n : ℕ) (lo : 600 < n) (hi : n ≤ 1200) : ∃ i ≤ 135, b n i = 1 := by
  have h := checked ⟨n-601,by omega⟩
  change hit 135 0 (601+(n-601)) = true at h
  rw [show 601+(n-601) = n by omega] at h
  exact sound n 135 0 h

theorem OMA.solution : OMA.R_oeis_a091508_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _ _
  obtain ⟨i,_,h⟩ := allCases n lo hi
  exact ⟨i,h⟩
