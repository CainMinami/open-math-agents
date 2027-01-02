import OMAReductions.R_oeis_a051699_R1_H1_R1

-- Credit: @thatoneguy006
-- Source: https://oeis.org/A051699
-- Half-gap formulation by @kumagi:
-- https://github.com/lefttosolve2/open-math-agents/blob/df7061ad80a446ec48488d90d464d24e41e8a438/reductions/oeis-a051699.R1.H1.R1.lean

namespace OMA.R_oeis_a051699_R1_H1_R1_H1_R1
open Filter Finset
open scoped Topology Classical

/-- Conjectural vacancy probability for windows starting at ordinary
integers. Neither endpoint has to be prime. -/
def H1 : Prop :=
  ∀ t : ℝ, 0 < t → Tendsto (fun n : ℕ =>
    (((range n).filter fun j =>
      Nat.primeCounting (j + ⌊2*t*Real.log n⌋₊) = Nat.primeCounting j).card : ℝ) / n)
    atTop (𝓝 (Real.exp (-(2*t))))

/-- A gap of length g contains max(g-r,0) vacant windows of integer
length r starting within it. Replacing g by twice its integer half,
and the integer cutoff by the real cutoff, costs at most one per gap.
The two initial starts and the final incomplete gap are extra. -/
def H2 : Prop :=
  let p := Nat.nth Nat.Prime
  let h (i : ℕ) := (p (i+1) - p i)/2
  ∀ n : ℕ, 2 ≤ n → ∀ t : ℝ, 0 < t →
    |(((range n).filter fun j =>
        Nat.primeCounting (j + ⌊2*t*Real.log n⌋₊) = Nat.primeCounting j).card : ℝ) -
      2 * (∑ i ∈ range (n.primeCounting-1), max ((h i:ℝ) - t * Real.log n) 0)| ≤
        (n.primeCounting : ℝ) + n - p (n.primeCounting-1) + 2

/-- Endpoint control from the prime number theorem: primes have zero
density and the last prime through n is asymptotic to n. -/
def H3 : Prop :=
  Tendsto (fun n : ℕ => ((n.primeCounting : ℝ) + n -
    Nat.nth Nat.Prime (n.primeCounting-1) + 2) / n) atTop (𝓝 0)

/-- An analytic transfer independent of primes. Bound the candidate
slopes by secants, pass to the limit at fixed secant length, then
let the secant length tend to zero from both sides. -/
def H4 : Prop :=
  ∀ F D : ℕ → ℝ → ℝ,
    (∀ t : ℝ, 0 < t → Tendsto (fun n => F n t) atTop (𝓝 (Real.exp (-(2*t))))) →
    (∀ (n : ℕ) (x y : ℝ), 0 < x → x < y →
      2*(y-x)*D n y ≤ F n x - F n y ∧ F n x - F n y ≤ 2*(y-x)*D n x) →
    ∀ t : ℝ, 0 < t → Tendsto (fun n => D n t) atTop (𝓝 (Real.exp (-(2*t))))

private lemma excess (a p q : ℝ) (hpq : p ≤ q) :
    (q-p) * (if q < a then (1:ℝ) else 0) ≤ max (a-p) 0 - max (a-q) 0 ∧
    max (a-p) 0 - max (a-q) 0 ≤ (q-p) * (if p < a then (1:ℝ) else 0) := by
  by_cases hq : q < a
  · rw [if_pos hq, if_pos (hpq.trans_lt hq), max_eq_left (sub_nonneg.mpr (hpq.trans hq.le)),
      max_eq_left (sub_nonneg.mpr hq.le)]
    constructor <;> linarith
  rw [if_neg hq, max_eq_right (sub_nonpos.mpr (le_of_not_gt hq))]
  by_cases hp : p < a
  · rw [if_pos hp, max_eq_left (sub_nonneg.mpr hp.le)]
    constructor <;> linarith
  rw [if_neg hp, max_eq_right (sub_nonpos.mpr (le_of_not_gt hp))]
  simp

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a051699_R1_H1_R1.H1 := by
  intro hv he hr hs
  let p := Nat.nth Nat.Prime
  let h (i : ℕ) := (p (i+1) - p i)/2
  let s (n : ℕ) := range (n.primeCounting-1)
  let F (n : ℕ) (t : ℝ) := 2 * (∑ i ∈ s n, max ((h i:ℝ) - t * Real.log n) 0) / n
  let D (n : ℕ) (t : ℝ) := Real.log n / n * (∑ i ∈ s n,
      if t * Real.log n < (h i:ℝ) then (1:ℝ) else 0)
  apply hs F D
  · intro t ht
    let V (n : ℕ) := (((range n).filter fun j =>
      Nat.primeCounting (j + ⌊2*t*Real.log n⌋₊) = Nat.primeCounting j).card : ℝ) / n
    let R (n : ℕ) := ((n.primeCounting : ℝ) + n - p (n.primeCounting-1) + 2) / n
    have hv' : Tendsto V atTop (𝓝 (Real.exp (-(2*t)))) := hv t ht
    have hr' : Tendsto R atTop (𝓝 0) := hr
    have hneg : Tendsto (fun n => - R n) atTop (𝓝 0) := by simpa using hr'.neg
    have dist (n : ℕ) (hn : 2 ≤ n) : |V n - F n t| ≤ R n := by
      dsimp only [V, F, R]
      rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
      exact div_le_div_of_nonneg_right (he n hn t ht) (Nat.cast_nonneg n)
    have hd : Tendsto (fun n => V n - F n t) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg hr' ?_ ?_
      · filter_upwards [eventually_ge_atTop 2] with n hn
        exact (abs_le.mp (dist n hn)).1
      · filter_upwards [eventually_ge_atTop 2] with n hn
        exact (abs_le.mp (dist n hn)).2
    simpa only [sub_zero, sub_sub_cancel] using hv'.sub hd
  · intro n x y _ hxy
    have hl : 0 ≤ Real.log n := by
      cases n with
      | zero => simp
      | succ m => exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos m)
    have hpq := mul_le_mul_of_nonneg_right hxy.le hl
    have lo := Finset.sum_le_sum (s := s n) (fun i _ => (excess (h i) _ _ hpq).1)
    have hi := Finset.sum_le_sum (s := s n) (fun i _ => (excess (h i) _ _ hpq).2)
    rw [← mul_sum, sum_sub_distrib] at lo
    rw [← mul_sum, sum_sub_distrib] at hi
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    have h2 : (0:ℝ) ≤ 2 := by norm_num
    have scale (z : ℝ) : 2*(y-x)*(Real.log n / n * z) =
        2*((y*Real.log n - x*Real.log n)*z) / n := by ring
    dsimp only [F, D]
    rw [← sub_div, ← mul_sub, scale, scale]
    exact ⟨div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left lo h2) hn,
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi h2) hn⟩

end OMA.R_oeis_a051699_R1_H1_R1_H1_R1
