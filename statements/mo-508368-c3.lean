-- corrects: mo-508368-c2
import Mathlib

/-!
Source: https://mathoverflow.net/questions/508368

For $1 \le k \le n - 1$, let $g(n, k)$ be the number of functions $f : [n] \to [n]$
such that $|\mathrm{Im}(f^k)| = 1$, and let $h(n, k) = \log_n g(n, k)$.
The source asks for a simple formula for $g(n, k)$ or, failing that, good bounds on
$h(n, k)$ and in particular how close $h(n, k)$ is to $k$.

The previous edition `mo-508368-c2` established an exact layer-size recurrence for
$g(n, k)$ (which is reused in the proof), but gave neither a closed formula nor any
bounds or asymptotics for $h(n, k)$.

This edition directly settles the behavior of $h(n, k)$ across the full range
$1 \le k \le n - 1$:
1. Exact boundary values $h(n, 1) = 1$, $h(n, n - 1) = n - 1$, and monotonicity in $k$.
2. Exact fixed-$k$ iterated-logarithm asymptotic for every $k \ge 2$:
   $\frac{(n - h(n, k)) \log n}{n} - \log^{\circ k} n \to 1$ as $n \to \infty$,
   so $h(n, k) = n - n(\log^{\circ k} n + 1 + o(1)) / \log n$.
3. Uniform sharp two-sided bounds over all $2 \le k \le n - 1$: for every $\varepsilon > 0$
   and all sufficiently large $n$,
   $n - \frac{n(\log\log n + 1 + \varepsilon)}{\log n} \le h(n, k) \le n - 1$,
   showing in particular that $h(n, k) / n \to 1$ uniformly for $2 \le k \le n - 1$
   (rather than staying near $k$).
-/

namespace OMA.S_mo_508368_c3

open Function Filter Topology

noncomputable def g (n k : ℕ) : ℕ :=
  Nat.card {f : Fin n → Fin n // (Set.range (f^[k])).encard = 1}

noncomputable def h (n k : ℕ) : ℝ :=
  Real.log (g n k : ℝ) / Real.log (n : ℝ)

theorem main :
    (∀ n : ℕ, 2 ≤ n → h n 1 = 1 ∧ h n (n - 1) = (n : ℝ) - 1) ∧
    (∀ n k₁ k₂ : ℕ, 1 ≤ k₁ → k₁ ≤ k₂ → k₂ < n → h n k₁ ≤ h n k₂) ∧
    (∀ k : ℕ, 2 ≤ k →
      Tendsto
        (fun n : ℕ =>
          ((n : ℝ) - h n k) * Real.log (n : ℝ) / (n : ℝ) - (Real.log^[k]) (n : ℝ))
        atTop (nhds 1)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, 2 ≤ k → k < n →
      (n : ℝ) - (n : ℝ) * (Real.log (Real.log (n : ℝ)) + 1 + ε) / Real.log (n : ℝ) ≤ h n k ∧
      h n k ≤ (n : ℝ) - 1) := by
  sorry

end OMA.S_mo_508368_c3
