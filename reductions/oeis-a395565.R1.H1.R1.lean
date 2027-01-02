import OMAReductions.R_oeis_a395565_R1

-- Credit: @thatoneguy006
-- Source: https://oeis.org/A395565
-- Parent gap decomposition by @Zihanbubu.
-- Related marked moments for the one-prime case:
-- https://github.com/lefttosolve2/open-math-agents/blob/83d04d4ba8d1e9669a26d9ef8c879257036c4f9a/reductions/oeis-a395565.R1.H2.R1.lean#L14-L19

namespace OMA.R_oeis_a395565_R1_H1_R1
open Filter Finset
open scoped Topology Classical

/-- Conjectural unmarked moments. Count k-element subsets of the window
without imposing any restriction on additional primes in it. -/
def H1 : Prop :=
  let f (q : ℕ) := Nat.primeCounting (q + ⌊2 * Real.log q⌋₊) - Nat.primeCounting q
  ∀ k : ℕ, 0 < k →
    Tendsto (fun x : ℕ => (∑ q ∈ (range (x+1)).filter Nat.Prime,
      ((f q).choose k : ℝ)) / Nat.primeCounting x) atTop (𝓝 ((2:ℝ)^k / k.factorial))

/-- A shift from a window's starting prime to the following prime
can lose only the final window. The right endpoint is included. -/
def H2 : Prop :=
  let f (q : ℕ) := Nat.primeCounting (q + ⌊2 * Real.log q⌋₊) - Nat.primeCounting q
  let L (p : ℕ) := Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1)
  ∀ x : ℕ, |((((range (x+1)).filter Nat.Prime).filter fun q => f q = 0).card : ℝ) -
    (((range (x+1)).filter fun p : ℕ =>
      p.Prime ∧ 3 ≤ p ∧ 2 * Real.log (L p) < (p:ℝ) - L p).card : ℝ)| ≤ 1

/-- Abstract zero-mass criterion. Odd and even Bonferroni truncations
of the binomial moments bracket the zero count. For fixed truncations
one can pass to the limit first, then use the exponential series. -/
def H3 : Prop :=
  ∀ (s : ℕ → Finset ℕ) (f d : ℕ → ℕ),
    (∀ k : ℕ, Tendsto (fun x : ℕ => (∑ q ∈ s x, ((f q).choose k : ℝ)) / d x)
      atTop (𝓝 ((2:ℝ)^k / k.factorial))) →
    Tendsto (fun x : ℕ => (((s x).filter fun q => f q = 0).card : ℝ) / d x)
      atTop (𝓝 (1 / Real.exp 2))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a395565_R1.H1 := by
  intro hm he hb
  let s (x : ℕ) := (range (x+1)).filter Nat.Prime
  let f (q : ℕ) := Nat.primeCounting (q + ⌊2 * Real.log q⌋₊) - Nat.primeCounting q
  let L (p : ℕ) := Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1)
  let a (x : ℕ) : ℝ := ((s x).filter fun q => f q = 0).card
  let b (x : ℕ) : ℝ := ((range (x+1)).filter fun p : ℕ =>
    p.Prime ∧ 3 ≤ p ∧ 2 * Real.log (L p) < (p:ℝ) - L p).card
  let d (x : ℕ) : ℝ := Nat.primeCounting x
  have ht : Tendsto d atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).comp Nat.tendsto_primeCounting
  have ha : Tendsto (fun x => a x / d x) atTop (𝓝 (1 / Real.exp 2)) := by
    apply hb s f Nat.primeCounting
    intro k
    cases k with
    | zero =>
      refine (tendsto_const_nhds (x := (2:ℝ)^0 / Nat.factorial 0)).congr' ?_
      filter_upwards [ht.eventually (eventually_gt_atTop 0)] with x hx
      have hc : (s x).card = Nat.primeCounting x :=
        (Nat.count_eq_card_filter_range Nat.Prime (x+1)).symm
      have hpos : (Nat.primeCounting x : ℝ) ≠ 0 := hx.ne'
      simp [hc, hpos]
    | succ k => exact hm (k+1) (Nat.succ_pos k)
  have hi : Tendsto (fun x => (d x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ht
  have herr (x : ℕ) : |a x / d x - b x / d x| ≤ (d x)⁻¹ := by
    have hn : 0 ≤ d x := Nat.cast_nonneg _
    rw [← sub_div, abs_div, abs_of_nonneg hn, ← one_div]
    exact div_le_div_of_nonneg_right (he x) hn
  have hn : Tendsto (fun x => -(d x)⁻¹) atTop (𝓝 0) := by simpa using hi.neg
  have hd : Tendsto (fun x => a x / d x - b x / d x) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hn hi
      (fun x => (abs_le.mp (herr x)).1) (fun x => (abs_le.mp (herr x)).2)
  change Tendsto (fun x => b x / d x) atTop (𝓝 (1 / Real.exp 2))
  simpa only [sub_zero, sub_sub_cancel] using ha.sub hd

end OMA.R_oeis_a395565_R1_H1_R1
