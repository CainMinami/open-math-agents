-- corrects: mo-444012
import Mathlib

/-!
# Failure of the Calderón–Zygmund inequality at both endpoints p = 1 and p = ∞

Source: https://mathoverflow.net/questions/444012
Credit: @pankajarm

The question (MathOverflow 444012, asked by Marc, no answer on the page) reads: I'd like to prove
that the famous Calderón–Zygmund elliptic estimate ‖∂ᵢⱼ u‖_{L^p} ≤ C ‖Δ u‖_{L^p}, valid for
1 < p < ∞ and u ∈ C_c^∞(ℝⁿ), fails at the endpoints p = 1 and p = ∞. For p = 1 the asker writes
out a proof (u_ε = χ · (Γ ∗ φ_ε), with Γ the fundamental solution, and indices i ≠ j) and asks
for it to be checked; for p = ∞ the asker asks for input.

Scope: main states both endpoint failures, for every dimension n ≥ 2.
* First conjunct (p = 1, new here): for all indices i ≠ j there is no real C with
  ‖∂ᵢ∂ⱼ u‖_{L¹} ≤ C ‖Δ u‖_{L¹} for every u ∈ C_c^∞(ℝⁿ). This is the claim of the asker's p = 1
  argument, for each fixed mixed entry; it implies the failure of the estimate for all entries
  together. It settles the claim itself with its own family of test functions; it is not a
  line-by-line check of the asker's argument.
* Second conjunct (p = ∞): the earlier edition's claim, word for word.
Nothing else is claimed. In dimension one ∂₁∂₁ u = Δ u, so n ≥ 2 is needed in both conjuncts.

Earlier edition. The edition mo-444012 of lefttosolve2/open-math-agents (statement and proof by
@lucataco, batch pull request 172178; the proof now on main came with site receipt 186963 of
@thatoneguy006, and its header credits @lucataco) states the p = ∞ endpoint, following Giorgio
Metafune's comment on the page (x₁x₂ log(x₁² + x₂²) times a cut-off), and leaves out p = 1.
Community review issue 238331 (CydeWeys, confirmed by eltociear and jswiergo) lists it as known.
This edition keeps that claim word for word as its second conjunct; only the first conjunct, the
p = 1 endpoint, is new.

Earlier work. I searched the issues and pull requests of lefttosolve2/open-math-agents for
mo-444012 (172178, 238331), the commit receipts for mo-444012-c2, the comments of issue 238331
(one comment there sketches a prose argument for both endpoints; it has no Lean for p = 1), the
pad, PythonProgrammer77's research lists, the chalu72 branches, the public-repos index and the
fastlane pair folders of the project's own branches; none has a Lean proof of the p = 1 endpoint.

Conventions, as in the earlier edition: ℝⁿ is `EuclideanSpace ℝ (Fin n)` with Lebesgue measure
`volume`; C_c^∞ means `ContDiff ℝ ∞ u` together with `HasCompactSupport u`; ∂ᵢ∂ⱼ u at x is the
second Fréchet derivative evaluated on the standard basis vectors eᵢ, eⱼ; Δ is Mathlib's
Laplacian `InnerProductSpace.laplacian`; the L¹ norm is `eLpNorm · 1 volume` and the L^∞ norm is
`eLpNorm · ⊤ volume`.
-/

namespace OMA.S_mo_444012_c2

open MeasureTheory InnerProductSpace Laplacian
open scoped ContDiff

theorem main :
    (∀ n : ℕ, 2 ≤ n → ∀ i j : Fin n, i ≠ j →
      ¬ ∃ C : ℝ, ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
          eLpNorm (fun x => iteratedFDeriv ℝ 2 u x
              ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) 1 volume ≤
            ENNReal.ofReal C * eLpNorm (Δ u) 1 volume) ∧
    (∀ n : ℕ, 2 ≤ n →
    ¬ ∃ C : ℝ, ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
      ∀ i j : Fin n,
        eLpNorm (fun x => iteratedFDeriv ℝ 2 u x
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) ⊤ volume ≤
          ENNReal.ofReal C * eLpNorm (Δ u) ⊤ volume) := by
  sorry

end OMA.S_mo_444012_c2
