import OMAReductions.R_oeis_a002450_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Finite range `1204 < n ≤ 2408`. A fuel-bounded search `descend` follows the map until the
trajectory drops below its start; `descend_sound` turns a successful search into the required
number of steps, and one kernel evaluation checks every `n` in the range satisfying the
hypotheses.
-/

open OMA.S_oeis_a002450
open OMA.R_oeis_a002450_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1

namespace LeafDescent

/-- Follow `f` from `c` for at most `fuel` steps, succeeding once the value is below `s`. -/
def descend (f : ℕ → ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, s, c => if c < s then true else descend f fuel s (f c)

theorem descend_sound (f : ℕ → ℕ) :
    ∀ fuel s c, descend f fuel s c = true → ∃ t, f^[t] c < s
  | 0, s, c, h => by simp [descend] at h
  | fuel + 1, s, c, h => by
    unfold descend at h
    split at h
    · exact ⟨0, by assumption⟩
    · obtain ⟨t, ht⟩ := descend_sound f fuel s (f c) h
      exact ⟨t + 1, by rwa [Function.iterate_succ_apply]⟩

set_option maxRecDepth 100000 in
theorem check : ∀ n : ℕ, n < 2409 → 1204 < n → n % 2 = 1 → n % 262144 ∈ ([12455, 12703, 12735, 12955, 12959, 12991, 13247, 13503, 13759, 13775, 13983, 14247, 14495, 14559, 14783, 15003, 15015, 15039, 15055, 15519, 15527, 15551, 15807, 16063, 16079, 16319, 28839, 28863, 28895, 29119, 29339, 29343, 29351, 29375, 29391, 29855, 29919, 30111, 30143, 30159, 30367, 30399, 30631, 30879, 30927, 30943, 31167, 31387, 31399, 31423, 31439, 31679, 31903, 31911, 31935, 32159, 32191, 32411, 32415, 32447, 32463, 45247, 45263, 45471, 45723, 45727, 46239, 46271, 46303, 46495, 46527, 46543, 46751, 46783, 47015, 47263, 47271, 47311, 47551, 47771, 47783, 47823, 48287, 48319, 48543, 48575, 48799, 61607, 61855, 61887, 62107, 62111, 62143, 62399, 62623, 62687, 62879, 62911, 62927, 63135, 63167, 63399, 63647, 63695, 63711, 63935, 64155, 64191, 64679, 64703, 64927, 64959, 65215, 65231, 65471, 77991, 78015] : List ℕ) →
    descend (OMA.S_oeis_a002450.collatz) 1000 n n = true := by
  decide +kernel

end LeafDescent

theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi h1 h2
  exact LeafDescent.descend_sound _ _ _ _ (LeafDescent.check n (by omega) hlo h1 h2)
