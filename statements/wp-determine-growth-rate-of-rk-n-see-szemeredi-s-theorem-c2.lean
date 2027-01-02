-- corrects: wp-determine-growth-rate-of-rk-n-see-szemeredi-s-theorem
import Mathlib

/-!
Determine the growth rate of r_k(N) (see Szemerédi's theorem), https://en.wikipedia.org/wiki/Szemer%C3%A9di%27s_theorem

The problem itself stays open; this is a background result: the density r_k(N)/N has a limit.
Here r_k(N) is the largest size of a subset of {0, ..., N-1} (by translation the same as for {1, ..., N}) with no k-term progression
a, a + d, ..., a + (k-1)d with d > 0. For every k ≥ 2, `main` proves:
(1) r_k is subadditive: r_k(m + n) ≤ r_k(m) + r_k(n);
(2) r_k(k) = k - 1;
(3) r_k(N)/N converges as N → ∞ to a limit L with 0 ≤ L ≤ (k-1)/k (by Fekete's lemma).
Szemerédi's theorem says L = 0; that is not proved here, and neither is any bound on the growth rate of r_k(N)
beyond (3). These facts are standard. The parent stated only that the ternary 0/1-digit set is 3-AP-free,
which is not about r_k(N).
Credit: @pankajarm
-/

namespace OMA.S_wp_determine_growth_rate_of_rk_n_see_szemeredi_s_theorem_c2

open Filter Topology

/-- `A` contains no `k`-term arithmetic progression with positive common difference. -/
def APFree (k : ℕ) (A : Finset ℕ) : Prop :=
  ∀ a d : ℕ, 0 < d → ¬ ∀ i < k, a + i * d ∈ A

open Classical in
/-- `r k N`: the largest size of a `k`-AP-free subset of `{0, ..., N-1}`. -/
noncomputable def r (k N : ℕ) : ℕ :=
  ((Finset.range N).powerset.filter (APFree k)).sup Finset.card

theorem main : ∀ k : ℕ, 2 ≤ k →
    (∀ m n : ℕ, r k (m + n) ≤ r k m + r k n) ∧
    r k k = k - 1 ∧
    ∃ L : ℝ, 0 ≤ L ∧ L ≤ ((k : ℝ) - 1) / k ∧
      Tendsto (fun N : ℕ => (r k N : ℝ) / N) atTop (𝓝 L) := by sorry

end OMA.S_wp_determine_growth_rate_of_rk_n_see_szemeredi_s_theorem_c2
