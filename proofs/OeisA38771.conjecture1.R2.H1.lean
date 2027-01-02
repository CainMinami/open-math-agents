import OMAReductions.R_OeisA38771_conjecture1_R2
import Mathlib

open Filter Topology in
theorem OMA.solution : OMA.R_OeisA38771_conjecture1_R2.H1 := by
  intro ⟨hev, hf1, hf2⟩ P S
  have hq n : (0 : ℝ) < (Nat.nth Nat.Prime n : ℝ) ^ 2 :=
    pow_pos (mod_cast (Nat.prime_nth_prime n).pos) 2
  have lo c d n (hd : 0 < d) (h : c * Nat.nth Nat.Prime n ^ 2 ≤ d * OeisA38771.a n) :
      (c : ℝ) / d ≤ S n :=
    (div_le_div_iff₀ (mod_cast hd) (hq n)).2 (mod_cast h.trans_eq (mul_comm _ _))
  have hi c d n (hd : 0 < d) (h : d * OeisA38771.a n ≤ c * Nat.nth Nat.Prime n ^ 2) :
      S n ≤ (c : ℝ) / d :=
    (div_le_div_iff₀ (hq n) (mod_cast hd)).2 (mod_cast (mul_comm _ _).trans_le h)
  have hB : IsBoundedUnder (· ≥ ·) atTop S :=
    isBoundedUnder_of ⟨0, fun n => div_nonneg (Nat.cast_nonneg _) (hq n).le⟩
  have hA : IsBoundedUnder (· ≤ ·) atTop S :=
    isBoundedUnder_of_eventually_le <| (eventually_atTop.2 (hev 1 one_pos)).mono fun n h =>
      hi 3 1 n one_pos (by simpa using h.2)
  have T a b c : Tendsto (fun k : ℕ => ((a + c * k : ℕ) : ℝ) / (b + k : ℕ)) atTop (𝓝 c) := by
    simpa using tendsto_add_mul_div_add_mul_atTop_nhds (a : ℝ) b c one_ne_zero
  rw [← Nat.cast_one]
  refine ⟨le_antisymm (ge_of_tendsto (T 1 0 1) ?_) (le_of_tendsto (T 0 1 1) ?_),
    le_antisymm (ge_of_tendsto (T 1 0 2) ?_) (le_of_tendsto (T 1 1 2) ?_)⟩
  all_goals filter_upwards [eventually_gt_atTop 0] with k hk
  · exact liminf_le_of_frequently_le (frequently_atTop.2 fun N => (hf1 k hk N).imp fun n =>
      And.imp_right fun h => hi _ _ n (by omega) (by linarith)) hB
  · exact le_liminf_of_le hA.isCoboundedUnder_ge <| (eventually_atTop.2 (hev k hk)).mono fun n h =>
      lo _ _ n (by omega) (by linarith [h.1])
  · exact limsup_le_of_le hB.isCoboundedUnder_le <| (eventually_atTop.2 (hev k hk)).mono fun n h =>
      hi _ _ n (by omega) (by linarith [h.2])
  · exact le_limsup_of_frequently_le (frequently_atTop.2 fun N => (hf2 k hk N).imp fun n =>
      And.imp_right fun h => lo _ _ n (by omega) (by linarith)) hA
