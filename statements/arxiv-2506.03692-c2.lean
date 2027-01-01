-- corrects: arxiv-2506.03692
import Mathlib

/-!
# Global optimality and simultaneous diagonalization for single-equality QCQPs

Source: Licheng Zhao, Rui Zhou, and Wenqiang Pu, *An Efficient and Globally
Optimal Algorithm for Nonconvex QCQP with One Equality Constraint*,
https://arxiv.org/abs/2506.03692 (Section 2.1, Lemma 1 and Theorem 2;
Section 2.2, bisection search and global optimality of SD-BS).

Review context: content/open_review.json (PR #207528, 2026-12-13) flags that
parent arxiv-2506.03692 only formalized Theorem 2 (the affine change of
variables) rather than the paper's main contribution (simultaneous
diagonalization, global optimality of the first- and second-order KKT system,
and the bisection secular equation).

This corrected edition states four parts together:

1. Parent Theorem 2 (`thm:eqv recast`) verbatim.
2. Lemma 1 (`lem:SD-full`): for any finite `ι`, symmetric `A₀`, and positive
   definite `A₁`, there exist an invertible matrix `T` and vector `a : ι → ℝ`
   with `A₀ = T * diagonal a * Tᵀ` and `A₁ = T * Tᵀ`.
3. Complete global optimality, KKT characterization, and strong Lagrangian
   duality for single-equality-constraint QCQPs with `A₀` symmetric,
   `A₁` positive definite, and strictly feasible constraint
   `∃ x, xᵀ A₁ x + 2 b₁ᵀ x + c₁ < 0` (so the ellipsoid has positive radius,
   covering both the easy case and the hard case): existence of a feasible
   global minimizer `xstar`
   and multiplier `lam` with `(A₀ + lam • A₁).PosSemidef` and
   `(A₀ + lam • A₁) *ᵥ xstar + (b₀ + lam • b₁) = 0`; sufficiency of those KKT
   conditions for global optimality; and equality of the optimal value with
   the Lagrangian dual supremum.
4. Complete analysis of the SD-BS scalar secular function
   `f(lam) = ∑ i, (b i)^2 / (a i + lam)^2` for `c > 0` and minimum diagonal
   entry `am`: strict antitonicity on `(-am, +∞)` when `b ≠ 0` and convergence
   to `0` at `+∞`; unique root `lamStar ∈ (-am, +∞)` and unique global
   minimizer `ystar i = b i / (a i + lamStar)` in the easy case
   `∃ i, a i = am ∧ b i ≠ 0`; and an explicit hard-case counterexample
   (`ι = Fin 2`, `a = ![0, 1]`, `b = ![0, 1/2]`, `c = 2`) where `f(lam) < c`
   for every `lam > -am`, while `lamStar = 0 = -am` and
   `ystar = ![√7 / 2, 1 / 2]` achieve the global minimum `-1/4` (refuting the
   paper's unqualified claim in Section 2.2 that `f(lam) = c` always has a
   root in `(-min a_i, +∞)`).

Not covered:
- Sections 3-6 extensions (rank-deficient `A₁`, indefinite `A₁`, constraint
  augmentation, and matrix-format variables) are not stated here.
- Iteration-count / complexity analysis of the finite-precision bisection loop
  is not stated here.

Credit: @yhay81
-/

open Matrix Filter Topology

namespace OMA.S_arxiv_2506_03692_c2

theorem main :
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι]
      (T : (Matrix ι ι ℝ)ˣ) (a b₀ b₁ : ι → ℝ) (c₀ c₁ : ℝ)
      (A₀ A₁ : Matrix ι ι ℝ),
      A₀ = (T : Matrix ι ι ℝ) * diagonal a * (T : Matrix ι ι ℝ)ᵀ →
      A₁ = (T : Matrix ι ι ℝ) * (T : Matrix ι ι ℝ)ᵀ →
      (∃ x, x ⬝ᵥ (A₁ *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁ = 0) →
      let d := (↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b₁
      let e := (↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b₀
      let y := fun x => (T : Matrix ι ι ℝ)ᵀ *ᵥ x + d
      let c := d ⬝ᵥ d - c₁
      let b := diagonal a *ᵥ d - e
      let k := d ⬝ᵥ (diagonal a *ᵥ d) - 2 * (e ⬝ᵥ d) + c₀
      Function.Bijective y ∧ 0 ≤ c ∧
        ∀ x,
          x ⬝ᵥ (A₁ *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁ = y x ⬝ᵥ y x - c ∧
          x ⬝ᵥ (A₀ *ᵥ x) + 2 * (b₀ ⬝ᵥ x) + c₀ =
            y x ⬝ᵥ (diagonal a *ᵥ y x) - 2 * (b ⬝ᵥ y x) + k) ∧
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A₀ A₁ : Matrix ι ι ℝ),
      A₀.IsSymm → A₁.PosDef →
      ∃ (T : (Matrix ι ι ℝ)ˣ) (a : ι → ℝ),
        A₀ = (T : Matrix ι ι ℝ) * diagonal a * (T : Matrix ι ι ℝ)ᵀ ∧
        A₁ = (T : Matrix ι ι ℝ) * (T : Matrix ι ι ℝ)ᵀ) ∧
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (A₀ A₁ : Matrix ι ι ℝ) (b₀ b₁ : ι → ℝ) (c₀ c₁ : ℝ),
      A₀.IsSymm → A₁.PosDef →
      (∃ x, x ⬝ᵥ (A₁ *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁ < 0) →
      (∃ (xstar : ι → ℝ) (lam : ℝ),
        xstar ⬝ᵥ (A₁ *ᵥ xstar) + 2 * (b₁ ⬝ᵥ xstar) + c₁ = 0 ∧
        (∀ x, x ⬝ᵥ (A₁ *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁ = 0 →
          xstar ⬝ᵥ (A₀ *ᵥ xstar) + 2 * (b₀ ⬝ᵥ xstar) + c₀ ≤
            x ⬝ᵥ (A₀ *ᵥ x) + 2 * (b₀ ⬝ᵥ x) + c₀) ∧
        (A₀ + lam • A₁).PosSemidef ∧
        (A₀ + lam • A₁) *ᵥ xstar + (b₀ + lam • b₁) = 0 ∧
        sSup {val : ℝ | ∃ μ : ℝ, (A₀ + μ • A₁).PosSemidef ∧
          ∀ x, val ≤ x ⬝ᵥ (A₀ *ᵥ x) + 2 * (b₀ ⬝ᵥ x) + c₀ +
            μ * (x ⬝ᵥ (A₁ *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁)} =
          xstar ⬝ᵥ (A₀ *ᵥ xstar) + 2 * (b₀ ⬝ᵥ xstar) + c₀) ∧
      (∀ (xstar : ι → ℝ) (lam : ℝ),
        xstar ⬝ᵥ (A₁ *ᵥ xstar) + 2 * (b₁ ⬝ᵥ xstar) + c₁ = 0 →
        (A₀ + lam • A₁).PosSemidef →
        (A₀ + lam • A₁) *ᵥ xstar + (b₀ + lam • b₁) = 0 →
        ∀ x, x ⬝ᵥ (A₁ *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁ = 0 →
          xstar ⬝ᵥ (A₀ *ᵥ xstar) + 2 * (b₀ ⬝ᵥ xstar) + c₀ ≤
            x ⬝ᵥ (A₀ *ᵥ x) + 2 * (b₀ ⬝ᵥ x) + c₀)) ∧
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a b : ι → ℝ) (c am : ℝ),
      0 < c → (∀ i, am ≤ a i) → (∃ i, a i = am) →
      let f : ℝ → ℝ := fun lam => ∑ i : ι, (b i) ^ 2 / (a i + lam) ^ 2
      (b ≠ 0 → StrictAntiOn f (Set.Ioi (-am))) ∧
      Tendsto f atTop (nhds 0) ∧
      ((∃ i, a i = am ∧ b i ≠ 0) →
        (∃! lam : ℝ, -am < lam ∧ f lam = c) ∧
        ∀ lam : ℝ, -am < lam → f lam = c →
          let ystar : ι → ℝ := fun i => b i / (a i + lam)
          ystar ⬝ᵥ ystar = c ∧
          ∀ y : ι → ℝ, y ⬝ᵥ y = c →
            ystar ⬝ᵥ (diagonal a *ᵥ ystar) - 2 * (b ⬝ᵥ ystar) ≤
              y ⬝ᵥ (diagonal a *ᵥ y) - 2 * (b ⬝ᵥ y) ∧
            (y ⬝ᵥ (diagonal a *ᵥ y) - 2 * (b ⬝ᵥ y) =
              ystar ⬝ᵥ (diagonal a *ᵥ ystar) - 2 * (b ⬝ᵥ ystar) → y = ystar))) ∧
    (let a : Fin 2 → ℝ := ![0, 1]
     let b : Fin 2 → ℝ := ![0, 1 / 2]
     let c : ℝ := 2
     let f : ℝ → ℝ := fun lam => ∑ i : Fin 2, (b i) ^ 2 / (a i + lam) ^ 2
     let ystar : Fin 2 → ℝ := ![Real.sqrt 7 / 2, 1 / 2]
     (∀ lam : ℝ, 0 < lam → f lam < c) ∧
     ystar ⬝ᵥ ystar = c ∧
     (∀ i : Fin 2, (a i + 0) * ystar i = b i) ∧
     ystar ⬝ᵥ (diagonal a *ᵥ ystar) - 2 * (b ⬝ᵥ ystar) = -(1 / 4 : ℝ) ∧
     (∀ y : Fin 2 → ℝ, y ⬝ᵥ y = c →
       -(1 / 4 : ℝ) ≤ y ⬝ᵥ (diagonal a *ᵥ y) - 2 * (b ⬝ᵥ y))) := by
  sorry

end OMA.S_arxiv_2506_03692_c2
