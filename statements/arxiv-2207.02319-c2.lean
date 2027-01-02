-- corrects: arxiv-2207.02319
import Mathlib

/-!
Permutons, meanders, and SLE-decorated Liouville quantum gravity (J. Borga, E. Gwynne, X. Sun),
https://arxiv.org/abs/2207.02319

Question (Conjecture 1.17): "Let sigma_n be a uniform meandric permutation of size 2n. Then LIS(sigma_n)/n -> 0
and LDS(sigma_n)/n -> 0 in probability." LIS, LDS: length of the longest increasing, decreasing subsequence.

Partial answer, for uniform meandric permutations of size 2n, n >= 1:
(1) LDS(sigma_n) + 1 and LIS(sigma_n) have the same law;
(2) hence the two halves of Conjecture 1.17 (for LIS and for LDS) are equivalent;
(3) sqrt(2n) + 1/2 <= E[LIS(sigma_n)] <= n + 1, that is, on average at most about half of the size 2n,
although single meandric permutations (the identity) have LIS = 2n.
What stays open: sublinearity itself, and convergence to the meandric permuton (Conjecture 1.8).
The lower bound in (3) is the Erdos-Szekeres bound mentioned in the paper; the symmetry used is the reflection of
the line, closed up at infinity, that fixes the starting point. We did not check whether (1) to (3) are in the
literature.

Model (Definition 1.6): points 0, ..., 2n-1 on the line, sigma(i) = time at which the loop visits point i, started
at the leftmost point going down. The points visited at times 2j, 2j+1 are joined below the line, those at times
2j+1, 2j+2 (mod 2n) above it, and the arcs on each side do not cross. The parent was a support lemma for push-forwards.
Credit: @pankajarm
-/

open Filter Topology

namespace OMA.S_arxiv_2207_02319_c2

/-- No two arcs `{a, c}`, `{b, d}` with `a < b < c < d`, where `arc` labels each point by its arc. -/
def NonCrossing {N : ℕ} (arc : Fin N → ℕ) : Prop :=
  ∀ a b c d : Fin N, a < b → b < c → c < d → arc a = arc c → arc b ≠ arc d

/-- Meandric permutations of size `2n`. -/
def IsMeandric (n : ℕ) (σ : Equiv.Perm (Fin (2 * n))) : Prop :=
  (∀ i, i.val = 0 → (σ i).val = 0) ∧
  NonCrossing (fun i => (σ i).val / 2) ∧
  NonCrossing (fun i => ((σ i).val + 1) % (2 * n) / 2)

open Classical in
/-- The set of meandric permutations of size `2n`. -/
noncomputable def meandric (n : ℕ) : Finset (Equiv.Perm (Fin (2 * n))) :=
  Finset.univ.filter (IsMeandric n)

open Classical in
/-- Longest increasing subsequence. -/
noncomputable def LIS {N : ℕ} (σ : Equiv.Perm (Fin N)) : ℕ :=
  (Finset.univ.filter fun s : Finset (Fin N) => StrictMonoOn σ (s : Set (Fin N))).sup Finset.card

open Classical in
/-- Longest decreasing subsequence. -/
noncomputable def LDS {N : ℕ} (σ : Equiv.Perm (Fin N)) : ℕ :=
  (Finset.univ.filter fun s : Finset (Fin N) => StrictAntiOn σ (s : Set (Fin N))).sup Finset.card

open Classical in
/-- Probability of `A` under the uniform law on meandric permutations of size `2n`. -/
noncomputable def prob (n : ℕ) (A : Equiv.Perm (Fin (2 * n)) → Prop) : ℝ :=
  ((meandric n).filter A).card / (meandric n).card

/-- Expectation of `f` under the uniform law on meandric permutations of size `2n`. -/
noncomputable def expect (n : ℕ) (f : Equiv.Perm (Fin (2 * n)) → ℕ) : ℝ :=
  (∑ σ ∈ meandric n, (f σ : ℝ)) / (meandric n).card

theorem main :
    (∀ n k : ℕ, 1 ≤ n → prob n (fun σ => LIS σ = k) = prob n (fun σ => LDS σ + 1 = k)) ∧
    ((∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => prob n fun σ => ε < (LIS σ : ℝ) / n) atTop (𝓝 0)) ↔
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => prob n fun σ => ε < (LDS σ : ℝ) / n) atTop (𝓝 0))) ∧
    (∀ n : ℕ, 1 ≤ n → Real.sqrt (2 * n) + 1 / 2 ≤ expect n LIS ∧ expect n LIS ≤ n + 1) := by
  sorry

end OMA.S_arxiv_2207_02319_c2
