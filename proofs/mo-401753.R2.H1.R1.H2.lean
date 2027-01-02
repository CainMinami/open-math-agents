import OMAReductions.R_mo_401753_R2_H1_R1
import Mathlib

-- Attribution retained from the earlier diagonal proof below.
-- Credit: @charlesbreeze with Gemini Neon (student proof draft), GPT-6 (review).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a827a2a289013ca1ec477ca2e922dd8bb007c84a/reductions/mo-401753.R2.H1.R1.lean
-- The replacement uses a different compactness argument.
-- Original problem: Sudharsan Rajendiran, https://mathoverflow.net/questions/401753
-- Reductions: @sunidhiashtekar (citing @UlteriorAI) and @qixingyiguan.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/424600
-- Earlier diagonal proof: https://github.com/lefttosolve2/open-math-agents/pull/424894
-- Replace the earlier diagonal sequence with an ultrafilter limit.
-- Every finite interval agrees with the limit on a large set of indices.

open Filter

theorem OMA.solution : OMA.R_mo_401753_R2_H1_R1.H2 := by
  classical
  intro A hA
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let S : Set ℕ := {x | ∀ᶠ n in U, x ∈ A n}
  refine ⟨S, ?_, ?_⟩
  · intro hf
    let F := hf.toFinset
    obtain ⟨b, hb⟩ := hA (F.card + 1)
    have ha : ∀ᶠ n in U, ∀ x ∈ Finset.range (b+1), x ∈ A n → x ∈ S := by
      rw [eventually_all_finset]
      intro x _
      rcases U.em (fun n => x ∈ A n) with yes | no
      · exact Eventually.of_forall (fun _ _ => yes)
      · exact no.mono fun _ hn hx => (hn hx).elim
    have large : ∀ᶠ n in U, F.card + 1 ≤ n :=
      (eventually_ge_atTop (F.card + 1)).filter_mono (Ultrafilter.of_le (atTop : Filter ℕ))
    obtain ⟨n, hn, he⟩ := (large.and ha).exists
    apply (Nat.not_succ_le_self F.card)
    refine (hb n hn).trans (Finset.card_le_card ?_)
    intro x hx
    obtain ⟨mem, le⟩ := Finset.mem_filter.mp hx
    exact hf.mem_toFinset.mpr (he x (Finset.mem_range.mpr (by omega)) mem)
  · intro T ht
    have he : ∀ᶠ n in U, ∀ x ∈ T, x ∈ A n :=
      (eventually_all_finset T).mpr fun x hx => (show x ∈ S from ht hx)
    obtain ⟨n, hn⟩ := he.exists
    exact ⟨n, fun x hx => hn x hx⟩
