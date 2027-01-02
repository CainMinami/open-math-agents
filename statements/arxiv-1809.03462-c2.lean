-- corrects: arxiv-1809.03462
import Mathlib

/-!
Steady state clusters and the Ráth–Tóth mean-field forest fire model, https://arxiv.org/abs/1809.03462
Credit: @pankajarm
Background result: the size law of the steady state cluster C (Lemma 2 of E. Crane's paper).
By the recursive definition of C (a single vertex with probability 1/2, otherwise two independent
copies joined by an edge and re-rooted, which keeps the size), q k = P(|C| = k) satisfies
q k = [k = 1]/2 + (1/2) Σ_{i=1}^{k-1} q i q (k-i) for k ≥ 1. main proves that this recursion has
exactly one solution on k ≥ 1, namely w k = (2/k) C(2k-2, k-1) 4^(-k) = 2 Catalan(k-1) / 4^k.
The passage from the random tree to the recursion is not formalized, and the question itself (C(t)
is the local weak limit of the tagged cluster in the Ráth–Tóth model) is not covered.
-/

namespace OMA.S_arxiv_1809_03462_c2

/-- The weights w_k = (2 / k) C(2k - 2, k - 1) 4^(-k) of Lemma 2 of the paper. -/
noncomputable def w (k : ℕ) : ℝ := 2 / (k : ℝ) * ((2 * k - 2).choose (k - 1) : ℝ) / 4 ^ k

/-- The size recursion given by the definition of the steady state cluster. -/
def SizeRec (q : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    q k = (if k = 1 then 1 / 2 else 0) + 1 / 2 * ∑ i ∈ Finset.Icc 1 (k - 1), q i * q (k - i)

theorem main :
    (∀ k : ℕ, 1 ≤ k → w k = 2 * (catalan (k - 1) : ℝ) / 4 ^ k) ∧
    SizeRec w ∧
    (∀ q : ℕ → ℝ, SizeRec q → ∀ k : ℕ, 1 ≤ k → q k = w k) := by
  sorry

end OMA.S_arxiv_1809_03462_c2
