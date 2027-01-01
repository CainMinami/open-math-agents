import OMAStatements.S_oeis_a092937_c2

/-!
# Frequency of the gap containing a uniformly sampled even integer

Source: https://oeis.org/A092937
Credit: @thatoneguy006
Credit: @perturbedmuffin for the weighted-gap observation in the desk notes.
Credit: @retiredrats for the corrected statement.

A gap of width d starting at an odd prime p contributes d/2 observations,
except that the last interval stops at the even cutoff 10^n. The two
counting steps retain this boundary term. For example the last gap at
n = 3 starts at 997 and contributes only 998 and 1000.

The two asymptotic steps concern the resulting weighted sums directly.
One excludes small gaps and nonmultiples of six. The other propagates a
strict comparison across each threshold. Strictness on the upper side
of a threshold is essential because the smallest tied gap wins.
-/

namespace OMA.R_oeis_a092937_c2_R1

open Filter OMA.S_oeis_a092937_c2

/-- Group sample points by the prime at the left of their gap. -/
def H1 : Prop :=
  ∀ n d : ℕ, 0 < n →
    let P := (Finset.Icc 3 (10^n)).filter fun p : ℕ =>
      p.Prime ∧ (p+d).Prime ∧ ∀ q ∈ Finset.Ioo p (p+d), ¬ q.Prime
    gapFrequency n d =
      ∑ p ∈ P, ((Finset.Icc 2 (10^n / 2)).filter fun k => p < 2*k ∧ 2*k < p+d).card

/-- Count the even integers between two odd endpoints, up to a cutoff. -/
def H2 : Prop :=
  ∀ n p d : ℕ, 0 < n → 3 ≤ p → p.Prime → (p+d).Prime →
    ((Finset.Icc 2 (10^n / 2)).filter fun k => p < 2*k ∧ 2*k < p+d).card =
      min (d / 2) ((10^n + 1 - p) / 2)

/-- Beyond any fixed bound, every disallowed bin loses a pairwise comparison. -/
def H3 : Prop :=
  let W := fun n d : ℕ =>
    let P := (Finset.Icc 3 (10^n)).filter fun p : ℕ =>
      p.Prime ∧ (p+d).Prime ∧ ∀ q ∈ Finset.Ioo p (p+d), ¬ q.Prime
    ∑ p ∈ P, min (d / 2) ((10^n + 1 - p) / 2)
  ∀ B : ℕ, ∀ᶠ n in atTop, ∀ d : ℕ, d ≤ B ∨ ¬ 6 ∣ d →
    ∃ e : ℕ, W n d < W n e ∨ (W n d = W n e ∧ e < d)

/-- If the upper side of a cutoff strictly wins at one decade,
it still strictly wins at the next. The winning bin may change. -/
def H4 : Prop :=
  let W := fun n d : ℕ =>
    let P := (Finset.Icc 3 (10^n)).filter fun p : ℕ =>
      p.Prime ∧ (p+d).Prime ∧ ∀ q ∈ Finset.Ioo p (p+d), ¬ q.Prime
    ∑ p ∈ P, min (d / 2) ((10^n + 1 - p) / 2)
  ∀ᶠ n in atTop, ∀ b : ℕ,
    (∀ i ≤ b, ∃ j > b, W n i < W n j) →
    (∀ i ≤ b, ∃ j > b, W (n+1) i < W (n+1) j)

private theorem mode (n : ℕ) : ∃ d : ℕ, IsMostFrequent n d := by
  classical
  have bd : BddAbove (Set.range (gapFrequency n)) := by
    refine ⟨(Finset.Icc 2 (10^n / 2) : Finset ℕ).card, ?_⟩
    rintro _ ⟨d, rfl⟩
    exact Finset.card_filter_le _ _
  have ex : ∃ d, gapFrequency n d = sSup (Set.range (gapFrequency n)) :=
    Nat.sSup_mem (Set.range_nonempty _) bd
  refine ⟨Nat.find ex, ?_, ?_⟩
  · intro e
    rw [Nat.find_spec ex]
    exact le_csSup bd (Set.mem_range_self e)
  · intro e he
    exact Nat.find_min' ex (he.trans (Nat.find_spec ex))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a092937_c2.main := by
  intro count width exclude cross
  let W := fun n d : ℕ =>
    let P := (Finset.Icc 3 (10^n)).filter fun p : ℕ =>
      p.Prime ∧ (p+d).Prime ∧ ∀ q ∈ Finset.Ioo p (p+d), ¬ q.Prime
    ∑ p ∈ P, min (d / 2) ((10^n + 1 - p) / 2)
  have eq (n d : ℕ) (hn : 0 < n) : gapFrequency n d = W n d := by
    rw [count n d hn]
    refine Finset.sum_congr rfl ?_
    intro p hp
    obtain ⟨hp', hp, hq, _⟩ := Finset.mem_filter.mp hp
    exact width n p d hn (Finset.mem_Icc.mp hp').1 hp hq
  choose a ha using mode
  have top (n d : ℕ) (hn : 0 < n) : W n d ≤ W n (a n) := by
    rw [← eq n d hn, ← eq n (a n) hn]
    exact (ha n).1 d
  have strict (n d : ℕ) (hn : 0 < n) (hd : d < a n) : W n d < W n (a n) := by
    refine lt_of_le_of_ne (top n d hn) ?_
    rw [← eq n d hn, ← eq n (a n) hn]
    exact fun he => hd.not_ge ((ha n).2 d he)
  have good (B : ℕ) : ∀ᶠ n in atTop, B < a n ∧ 6 ∣ a n := by
    filter_upwards [exclude B, eventually_gt_atTop (0 : ℕ)] with n h hn
    have hbad : ¬ (a n ≤ B ∨ ¬ 6 ∣ a n) := by
      intro bad
      obtain ⟨e, better | ⟨tie, early⟩⟩ := h (a n) bad
      · exact (top n e hn).not_gt better
      · exact (strict n e hn early).ne tie.symm
    simp only [not_or, not_le, not_not] at hbad
    exact hbad
  refine ⟨a, fun n _ => ha n, (good 0).mono fun _ h => h.2, ?_, ?_⟩
  · filter_upwards [cross, eventually_gt_atTop (0 : ℕ)] with n h hn
    by_contra! drop
    have win : ∀ i ≤ a (n+1), ∃ j > a (n+1), W n i < W n j := by
      intro i hi
      exact ⟨a n, drop, strict n i hn (hi.trans_lt drop)⟩
    obtain ⟨j, _, hj⟩ := h (a (n+1)) win (a (n+1)) le_rfl
    exact (top (n+1) j (Nat.succ_pos _)).not_gt hj
  · exact tendsto_atTop.2 fun B => (good B).mono fun _ h => h.1.le

end OMA.R_oeis_a092937_c2_R1
