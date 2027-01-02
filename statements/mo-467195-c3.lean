-- corrects: mo-467195-c2
import Mathlib

/-!
The recurrence and both questions come from https://mathoverflow.net/questions/467195.
The finite minimum is computed by the descent from `mo-467195-c2`, with the same
large-index estimates. The missing frequency uses the inclusive threshold `u n ≥ c`.
It tends to `1 - c` for irrational `c`. For a rational `c` of reduced denominator
`q`, it tends to `1 - c + 1/q` when `q * x` is an integer and to `1 - c` otherwise.
In the extra case, the orbit visits the threshold once per period after entry into
`(0, 1]`. The underlying sequence is a circle rotation, as studied in
Kuipers and Niederreiter, *Uniform Distribution of Sequences*.
-/

namespace OMA.S_mo_467195_c3

open Filter Topology

/-- `u` is the sequence of the source with parameter `c` and starting value `x`. -/
def IsSeq (c x : ℝ) (u : ℕ → ℝ) : Prop :=
  u 0 = x ∧ ∀ n, (u n ≤ c → u (n + 1) = u n + (1 - c)) ∧ (c < u n → u (n + 1) = u n - c)

/-- The representative of `t` modulo `1` in the half-open interval `(0, 1]`. -/
noncomputable def red (t : ℝ) : ℝ := t - ⌈t⌉ + 1

/-- The number of steps after which the sequence is in `(0, 1]` for ever. -/
noncomputable def entry (c x : ℝ) : ℕ :=
  if x ≤ 0 then ⌊-x / (1 - c)⌋₊ + 1 else ⌈(x - 1) / c⌉₊

/-- `min {u_n : n ≤ N}`. -/
noncomputable def minUpTo (u : ℕ → ℝ) (N : ℕ) : ℝ :=
  (Finset.range (N + 1)).inf' Finset.nonempty_range_add_one u

/-- Frequency of terms at or above the threshold, using indices from zero through `N`. -/
noncomputable def frequency (c : ℝ) (u : ℕ → ℝ) (N : ℕ) : ℝ := by
  classical
  exact (((Finset.range (N + 1)).filter (fun n => c ≤ u n)).card : ℝ) / N

/-- Extra frequency contributed by visits to the threshold for a rational rotation. -/
noncomputable def latticeCorrection (r : ℚ) (x : ℝ) : ℝ := by
  classical
  exact if ∃ z : ℤ, (r.den : ℝ) * x = z then 1 / (r.den : ℝ) else 0

theorem main : ∀ (c x : ℝ) (u : ℕ → ℝ), 0 < c → c < 1 → IsSeq c x u →
    /- the minimum for a given `N` -/
    ((x ≤ 0 → ∀ N, minUpTo u N = x) ∧
      (0 < x → ∀ N ≤ entry c x, minUpTo u N = x - N * c) ∧
      (0 < x → 0 < x - entry c x * c ∧ x - entry c x * c ≤ 1 ∧
        IsSeq c (x - entry c x * c) (fun n => u (entry c x + n)) ∧
        ∀ N, entry c x ≤ N → minUpTo u N = minUpTo (fun n => u (entry c x + n)) (N - entry c x)) ∧
      (0 < x → x ≤ 1 → ∀ N K : ℕ, (K : ℤ) = 1 - ⌈x - (N + 1) * c⌉ →
        K = ((Finset.range (N + 1)).filter (fun n => u n ≤ c)).card ∧
        (K = 0 → minUpTo u N = x - N * c) ∧
        (K = N + 1 → minUpTo u N = x) ∧
        (1 ≤ K → ∀ v : ℕ → ℝ, IsSeq (⌈1 / c⌉ - 1 / c) (red (x / c)) v →
          minUpTo u N = c * minUpTo v (K - 1)))) ∧
    /- the minimum for large `N` -/
    ((0 < x → ∀ N, 0 < minUpTo u N) ∧
      (0 < x → Irrational c → Tendsto (minUpTo u) atTop (𝓝 0)) ∧
      (0 < x → ∀ p q : ℕ, 0 < q → Nat.Coprime p q → |c - p / q| < 1 / (q : ℝ) ^ 2 →
        ∀ N, entry c x + q ≤ N + 1 → minUpTo u N ≤ 2 / q) ∧
      (0 < x → ∀ p q : ℕ, 0 < q → Nat.Coprime p q → c = p / q →
        ∀ N, entry c x + q ≤ N + 1 → minUpTo u N = red (q * x) / q)) ∧
    (Irrational c → Tendsto (frequency c u) atTop (𝓝 (1 - c))) ∧
    (∀ r : ℚ, c = (r : ℝ) →
      Tendsto (frequency c u) atTop
        (𝓝 (1 - c + latticeCorrection r x))) := by
  sorry

end OMA.S_mo_467195_c3
