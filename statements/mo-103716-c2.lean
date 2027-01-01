-- corrects: mo-103716
import Mathlib

/-!
# Necklaces and the generating function for inversions
Source: https://mathoverflow.net/questions/103716

We use the rotation-only necklace formula and count strict inversions on Fin n.
The first identity explains the symmetric group factor for every real weight.
For each fixed alphabet of size a ≥ 2, the second assertion makes the omitted
factor precise: relative to the displayed expression in the question one needs
((a-1)/a)^n and a positive limiting constant. Products index lengths by i+1.
-/

open Filter Topology Finset

namespace OMA.S_mo_103716_c2

noncomputable def N (p a : ℕ) : ℝ :=
  (∑ d ∈ p.divisors, (Nat.totient d : ℝ) * (a : ℝ) ^ (p / d)) / p

def inversions {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i, ∑ j, if i < j ∧ σ j < σ i then 1 else 0

noncomputable def invGen (n : ℕ) (q : ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), q ^ inversions σ

theorem main :
    (∀ (n : ℕ) (q : ℝ), invGen n q =
      ∏ i ∈ range n, ∑ k ∈ range (i + 1), q ^ k) ∧
    ∀ a : ℕ, 2 ≤ a → ∃ C : ℝ, 0 < C ∧
      Tendsto (fun n : ℕ => (∏ i ∈ range n, N (i + 1) a) /
        (((a : ℝ) - 1) ^ n / n.factorial * invGen n a)) atTop (𝓝 C) := by
  sorry

end OMA.S_mo_103716_c2
