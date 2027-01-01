import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1

/-! The lcm on the left must divide the lcm of the entire prefix through m if
the intervals agree. Even its first nine terms prevent this, except after 139. -/
open Finset

set_option maxRecDepth 8192 in
private theorem prefixTest : ∀ m : Fin 151,
    m.val = 139 ∨ ¬ lcmInterval m.val 9 ∣ lcmInterval 0 m.val := by decide +kernel

set_option maxRecDepth 8192 in
private theorem gap : ∀ n : Fin 131,
    lcmInterval (139 : ℕ) 9 ≠ lcmInterval n.val 9 := by decide +kernel

private lemma monoLCM {a b k l : ℕ} (h : b ≤ a) (g : a + k ≤ b + l) :
    lcmInterval a k ∣ lcmInterval b l :=
  Finset.lcm_dvd fun _ hx => Finset.dvd_lcm (f := id)
    (Ioc_subset_Ioc h g hx)

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro m n k hm hk _ _ hmn e
  have blocked (j : ℕ) (hj : j ≤ k) : lcmInterval m j ∣ lcmInterval 0 m := by
    refine (monoLCM le_rfl (Nat.add_le_add_left hj m)).trans ?_
    rw [e]
    exact monoLCM (Nat.zero_le n) (by omega)
  rcases prefixTest ⟨m, by omega⟩ with ex | out
  · change m = 139 at ex
    subst m
    by_cases h : k = 9
    · subst k
      exact gap ⟨n, by omega⟩ e
    · exact (show ¬ lcmInterval (139 : ℕ) 10 ∣ lcmInterval 0 139 by decide +kernel)
        (blocked 10 (by omega))
  · exact out (blocked 9 hk)
