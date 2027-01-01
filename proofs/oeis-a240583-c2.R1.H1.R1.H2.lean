import OMAReductions.R_oeis_a240583_c2_R1_H1_R1

/-! A uniform estimate for every finite prime set. Below 800 use
a factorial sieve. Above the cutoff sum over all integers.
Credit: @sashaMSU. Reduction by @ckpxgfnksd-max. -/
namespace PrimeTail
open Finset

private def term (n : ℕ) : ℚ := 1 / ((n : ℚ)-1)^2
private def keep (n : ℕ) : Bool :=
  if n < 11 then false else
  if n ≤ 29 then decide n.Prime else decide (n.Coprime (29).factorial)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem initial :
    (∑ i ∈ (range 800).filter (fun i => keep i = true), term i) + 1/798 ≤ 9/250 := by
  decide +kernel

private theorem estimate (n : ℕ) (hn : 800 ≤ n) :
    (∑ i ∈ (range n).filter (fun i => keep i = true), term i) + 1/((n:ℚ)-2) ≤ 9/250 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num only [Nat.cast_ofNat, show (800:ℚ)-2 = 798 by norm_num]; exact initial
  | succ n hn ih =>
    have h : (800:ℚ) ≤ n := by exact_mod_cast hn
    have h1 : 0 < (n:ℚ)-1 := by linarith
    have h2 : 0 < (n:ℚ)-2 := by linarith
    have telescoping : term n + 1/((n:ℚ)-1) ≤ 1/((n:ℚ)-2) := by
      unfold term
      field_simp
      linarith
    have ht : 0 ≤ term n := by unfold term; positivity
    rw [Nat.cast_succ, show (n:ℚ)+1-2 = n-1 by ring, sum_filter, sum_range_succ, ← sum_filter]
    split <;> linarith

theorem solve : OMA.R_oeis_a240583_c2_R1_H1_R1.H2 := by
  intro S hs
  let n := S.sup id + 800
  have hn : 800 ≤ n := by unfold n; omega
  have sub : S ⊆ (range n).filter (fun i => keep i = true) := by
    intro i hi
    have hi' : i ≤ S.sup id := le_sup (f := id) hi
    obtain ⟨hp,hl⟩ := hs i hi
    refine mem_filter.mpr ⟨mem_range.mpr (by unfold n; omega), ?_⟩
    rw [keep, if_neg (by omega)]
    split
    · exact decide_eq_true hp
    · rw [decide_eq_true_eq, hp.coprime_iff_not_dvd, hp.dvd_factorial]
      omega
  have h : (800:ℚ) ≤ n := by exact_mod_cast hn
  have p : 0 ≤ 1/((n:ℚ)-2) := one_div_nonneg.mpr (by linarith)
  exact (sum_le_sum_of_subset_of_nonneg (f := term) sub
    (fun i _ _ => by unfold term; positivity)).trans
      ((le_add_of_nonneg_right p).trans (estimate n hn))
end PrimeTail

theorem OMA.solution : OMA.R_oeis_a240583_c2_R1_H1_R1.H2 := PrimeTail.solve
