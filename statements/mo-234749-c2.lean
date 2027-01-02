-- corrects: mo-234749
import Mathlib

/-!
# Chord-arc property of n-tuples of commuting operators

Source: https://mathoverflow.net/questions/234749, asked by Karl Marx.

Let S⁰ = (S⁰_1, ..., S⁰_n) and S¹ be two n-tuples of commuting operators on a Hilbert space H.
The question asks whether they can always be joined by a piecewise smooth path t ↦ S(t),
0 ≤ t ≤ 1, such that 1) S(0) = S⁰ and S(1) = S¹; 2) every S(t) is an n-tuple of commuting
operators; 3) the length of the curve, in a reasonable metric, is at most M ‖S⁰ - S¹‖, where the
constant M does not depend on S⁰ and S¹. The asker notes that the analogous question for
self-adjoint tuples (MathOverflow question 51345) was unanswered, and asks the version without
self-adjointness.

The earlier statement mo-234749 only characterised when the straight segment between two
commuting pairs of real 2 × 2 matrices stays commuting; it had no Hilbert-space operators,
no general paths and no length bound.

How `main` matches the question. `main` is the assertion the source asks about, as asked.
* H is any complex Hilbert space and the operators are bounded operators `H →L[ℂ] H`; an
  n-tuple is a map `Fin n → (H →L[ℂ] H)`, and it is commuting when any two of its members commute
  (`IsCommutingTuple`).
* The constant M may depend on n and on H, but not on S⁰ and S¹ (it is chosen after n and H and
  before S⁰, S¹). This is the most generous reading of the phrase that M does not depend on S⁰
  and S¹.
* The path is a map `γ : ℝ → (Fin n → (H →L[ℂ] H))` that is piecewise smooth on [0, 1]
  (`IsPiecewiseSmoothOn01`: continuous on [0, 1] and continuously differentiable on each closed
  piece of a finite partition of [0, 1]), with γ 0 = S⁰, γ 1 = S¹, and γ t commuting for every
  t in [0, 1].
* Metric: the space of n-tuples carries the norm ‖S‖ = max_i ‖S_i‖ (operator norms; this is
  Mathlib's norm on a finite product). The length of the curve is its total variation
  `eVariationOn γ (Icc 0 1)` for this norm, which for a piecewise smooth curve is the usual
  ∫₀¹ ‖γ'(t)‖ dt. The distance ‖S⁰ - S¹‖ is measured in the same norm. Any other norm on n-tuples
  equivalent to this one (for example the sum, or the square root of the sum of squares, of the
  operator norms) changes lengths and distances by bounded factors only, so it changes M by a
  bounded factor and does not change whether such an M exists.

Prior work: none found. The question has no answers on MathOverflow; its only comment, by Chris
Ramsey, asks whether the property is known for tuples of commuting unitaries. The self-adjoint
version (MathOverflow question 51345) is a different question. A literature search (Lipschitz
normal embedding of matrix varieties, e.g. Kerner–Pedersen–Ruas, arXiv:1703.04520; distances
between commuting tuples) found no result on this question.

Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_mo_234749_c2

open Set

/-- An n-tuple `S = (S_1, ..., S_n)` of bounded operators on `H` is commuting when
`S_i S_j = S_j S_i` for all `i, j`. -/
def IsCommutingTuple {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Fin n → (H →L[ℂ] H)) : Prop :=
  ∀ i j, S i * S j = S j * S i

/-- `γ` is piecewise smooth on `[0, 1]`: it is continuous on `[0, 1]`, and there are points
`0 = t_0 < t_1 < ... < t_k = 1` such that `γ` is continuously differentiable (`C¹`) on each
closed piece `[t_i, t_{i+1}]`. -/
def IsPiecewiseSmoothOn01 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (γ : ℝ → V) : Prop :=
  ContinuousOn γ (Icc 0 1) ∧
    ∃ (k : ℕ) (t : Fin (k + 1) → ℝ), t 0 = 0 ∧ t (Fin.last k) = 1 ∧ StrictMono t ∧
      ∀ i : Fin k, ContDiffOn ℝ 1 γ (Icc (t i.castSucc) (t i.succ))

/-- For every `n` and every complex Hilbert space `H` there is a constant `M` such that any two
commuting `n`-tuples `S⁰, S¹` of bounded operators on `H` can be joined by a piecewise smooth path
`γ` of commuting `n`-tuples with `γ 0 = S⁰`, `γ 1 = S¹`, whose length (total variation on
`[0, 1]` for the norm `max_i ‖S_i‖`) is at most `M ‖S⁰ - S¹‖`. -/
theorem main : ∀ (n : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H], ∃ M : ℝ, ∀ S₀ S₁ : Fin n → (H →L[ℂ] H),
      IsCommutingTuple S₀ → IsCommutingTuple S₁ →
      ∃ γ : ℝ → (Fin n → (H →L[ℂ] H)),
        IsPiecewiseSmoothOn01 γ ∧ γ 0 = S₀ ∧ γ 1 = S₁ ∧
        (∀ t ∈ Icc (0 : ℝ) 1, IsCommutingTuple (γ t)) ∧
        eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (M * ‖S₀ - S₁‖) := by
  sorry

end OMA.S_mo_234749_c2
