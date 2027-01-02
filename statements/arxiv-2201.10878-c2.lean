-- corrects: arxiv-2201.10878
import Mathlib

/-!
Gopakumar-Vafa type invariants of holomorphic symplectic 4-folds, https://arxiv.org/abs/2201.10878
(Yalong Cao, Georg Oberdieck, Yukinobu Toda).
Credit: @pankajarm

Genus 0, along the multiples d·β of one primitive class β: the source defines n_{0,dβ}(γ_1, ..., γ_n) from the
Gromov-Witten invariants GW_d by GW_d = Σ_{k | d} k^(n-3) n_{0,(d/k)β}. Proved: for any number of insertions
n ≥ 3 (written m = n - 3), the numbers N_d = n_{0,dβ} are determined by the GW_d, and they are all integers
if and only if all the GW_d are integers. This is a partial answer: it reduces integrality in genus 0 with at
least three insertions to integrality of the GW invariants on the ray; the integrality of those GW invariants,
the cases n ≤ 2, higher genus and the sheaf-theoretic (DT) interpretation are not covered.
-/

namespace OMA.S_arxiv_2201_10878_c2

theorem main : ∀ (m : ℕ) (GW N : ℕ → ℚ),
    (∀ d : ℕ, 1 ≤ d → GW d = ∑ k ∈ d.divisors, (k : ℚ) ^ m * N (d / k)) →
    (∀ N' : ℕ → ℚ, (∀ d : ℕ, 1 ≤ d → GW d = ∑ k ∈ d.divisors, (k : ℚ) ^ m * N' (d / k)) →
      ∀ d : ℕ, 1 ≤ d → N' d = N d) ∧
    ((∀ d : ℕ, 1 ≤ d → ∃ z : ℤ, (z : ℚ) = N d) ↔ (∀ d : ℕ, 1 ≤ d → ∃ z : ℤ, (z : ℚ) = GW d)) := by
  sorry

end OMA.S_arxiv_2201_10878_c2
