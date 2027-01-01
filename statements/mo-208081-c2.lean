-- corrects: mo-208081
import Mathlib

/-!
# Question related to the h-invariant of a form
Source: https://mathoverflow.net/questions/208081, asked by SJY.

For a form `f` in `k[x_1, ..., x_n]` the source defines the Schmidt rank (h-invariant) `h_k(f)`
as the least `h` with `f = u_1 v_1 + ... + u_h v_h`, all `u_i, v_i` forms of degree at least 1.
It then asks to prove: let `f` be a form of degree `d > 1`, let positive integers `C` and `M` be
given, and let `h = h_k(f) > X C`, where `X` is sufficiently large with respect to `M`. Suppose
`h_k(f|_{x_j = 0}) = h - 1` for all `1 ≤ j ≤ n`. Then there exist `M' = M'(X, M, f) > 0` and
`MC` of the variables, `x' = (x_{i_1}, ..., x_{i_{MC}})`, with `h_k(f|_{x' = 0}) ≤ h - M' C`.
The asker guesses that this is true.

The earlier statement mo-208081 stated only the preliminary inequalities
`h - 1 ≤ h_k(f|_{x_j = 0}) ≤ h ≤ n` that the source calls easy, not the claim it asks about.

Why `main` has three parts. The source writes `M' = M'(X, M, f)`, so `M'` may depend on `f`.
Read this way the claim is true but empty: for a fixed `f` the number `h` is fixed, and
`M' = 1 / (h + 1)` gives `M' C < 1` for every admissible `C` (once `X ≥ 1`, `h > X C` forces
`C < h`), so the conclusion asks only for a drop of 1, which the hypothesis already gives for one
variable. Since `h ≤ n`, the same holds if `M'` may depend on the number of variables `n`: take
`M' = 1 / (n + 1)`.
The claim with content, a drop proportional to `C`, is the one where `M'` is chosen before `f`
and depends only on `X` and `M`, or only on `X`, `M`, the degree `d` and the field `k`. That
claim is false, already for quadratic forms over the real numbers. `main` states both sides:
* Part (1) is the claim exactly as written: for every positive integer `M` there is `X₀` such
  that for every real `X ≥ X₀`, every field `k` and every form `f` of degree `d > 1` with
  `h_k(f|_{x_j = 0}) = h_k(f) - 1` for every variable, there is a real `M' > 0`, chosen after
  `X`, `M`, `f` and before `C`, such that for every positive integer `C` with `h_k(f) > X C`
  some `M C` variables give `h_k(f|_{x' = 0}) ≤ h_k(f) - M' C`. This part is true.
* Part (2) is the failure, over every field of characteristic zero, of the reading where `M'`
  depends on `X` and `M` (and `k`) only: for every positive integer `M`, every real `X` (however
  large), every real `M' > 0` and every field `k` of characteristic zero there are `n`, `d > 1`,
  a form `f` of degree `d` in `k[x_1, ..., x_n]` and a positive integer `C` such that all
  hypotheses hold (`h_k(f|_{x_j = 0}) = h_k(f) - 1` for every `j`, and `h_k(f) > X C`), there
  are at least `M C` variables, and yet every choice of `M C` distinct variables gives
  `h_k(f|_{x' = 0}) > h_k(f) - M' C`. In the examples given in the proof `d` grows with `C`.
* Part (3) is the failure of the reading where `M'` may depend on the degree `d` and the field
  `k` as well: the same as part (2) with `d = 2` and `k = ℝ` fixed. So for quadratic forms over
  `ℝ` no `M' = M'(X, M)` works, and hence no `M' = M'(X, M, d, k)` works for all forms.
Part (3) names the field because the field matters for a fixed degree: over `ℂ` the h-invariant of
a quadratic form is half of its matrix rank, rounded up, and for `d = 2` a uniform `M'` does exist
there (this remark is not part of `main`).

Conventions. A form of degree `a` is a homogeneous polynomial of degree `a` (`IsHomogeneous`),
the zero polynomial included. `h_k(f)` is the infimum of the admissible `h`: the least positive
one for `f ≠ 0`, and `0` for `f = 0`, matching the value `0` at the end of the source's chain.
`f|_{x' = 0}` is `f` with `0` substituted for the variables of `x'`, an element of the same ring
`k[x_1, ..., x_n]`; the variables `x_{i_1}, ..., x_{i_{MC}}` are distinct (the `i_j` are a
reordering of `1, ..., n`), so they are given by a set `S` of exactly `M * C` indices. `M'` is a
real number; the source does not ask for an integer. The hypothesis
`h_k(f|_{x_j = 0}) = h - 1` is read in `ℕ`; where it matters (`h > X C ≥ 1`, or `h ≥ 2` in the
examples for parts (2) and (3)) this is ordinary subtraction.

Prior work: none found for this exact question; it has no answers on MathOverflow. Related:
Stanley Yao Xiao and Shuntaro Yamagishi, Zeroes of polynomials with prime inputs and Schmidt's
h-invariant, https://arxiv.org/abs/1512.01258, which works with `h(f|_{x_1 = 0})` and
substitutions that lower the h-invariant. W. M. Schmidt, The density of integer points on
homogeneous varieties, Acta Math. 154 (1985), introduces the h-invariant. D. Kazhdan, A. Lampert,
A. Polishchuk, Schmidt rank and singularities, https://arxiv.org/abs/2104.10198, compare the
Schmidt rank with the codimension of the singular locus; the lower bounds in the proof of part (2)
use the easy direction of this.
Statement and proof: @mjkang-estrella with Claude Opus 5.5 and Claude Opus 5.6.
-/

universe u

namespace OMA.S_mo_208081_c2

open MvPolynomial

/-- `f` is a sum of `h` products `u i * v i` in which every `u i` and every `v i` is a form
(homogeneous polynomial) of degree at least one. -/
def IsRep {k : Type u} [Field k] {n : ℕ} (f : MvPolynomial (Fin n) k) (h : ℕ) : Prop :=
  ∃ u v : Fin h → MvPolynomial (Fin n) k,
    (∀ i, ∃ a, 1 ≤ a ∧ (u i).IsHomogeneous a) ∧ (∀ i, ∃ b, 1 ≤ b ∧ (v i).IsHomogeneous b) ∧
      f = ∑ i, u i * v i

/-- The Schmidt rank (h-invariant) `h_k(f)`: the least `h` such that `f` is a sum of `h`
products of forms of degree at least one. -/
noncomputable def schmidtRank {k : Type u} [Field k] {n : ℕ} (f : MvPolynomial (Fin n) k) : ℕ :=
  sInf {h | IsRep f h}

/-- `f|_{x_S = 0}`: the polynomial obtained from `f` by substituting `0` for every variable
`x_i` with `i ∈ S`, as an element of the same polynomial ring. -/
noncomputable def restrict {k : Type u} [Field k] {n : ℕ} (S : Finset (Fin n))
    (f : MvPolynomial (Fin n) k) : MvPolynomial (Fin n) k :=
  bind₁ (fun i => if i ∈ S then 0 else X i) f

/-- (1) The claim as the source writes it, with `M' = M'(X, M, f)` chosen after `f`: for every
positive integer `M` there is `X₀` such that for every real `X ≥ X₀`, every field `k`, every form
`f` of degree `d > 1` in `k[x_1, ..., x_n]` with `h_k(f|_{x_j = 0}) = h_k(f) - 1` for every
variable `x_j`, there is a positive `M'` such that for every positive integer `C` with
`h_k(f) > X C` one can choose `M C` of the variables whose vanishing gives
`h_k(f|_{x' = 0}) ≤ h_k(f) - M' C`.
(2) The version with `M'` depending only on `X` and `M` (and `k`) fails: for every positive
integer `M`, every real `X`, every real `M' > 0` and every field `k` of characteristic zero there
are a form `f` of some degree `d > 1` and a positive integer `C` satisfying all the hypotheses
(`h_k(f|_{x_j = 0}) = h_k(f) - 1` for every `j`, `h_k(f) > X C`), with at least `M C` variables,
such that every choice of `M C` variables gives `h_k(f|_{x' = 0}) > h_k(f) - M' C`.
(3) The version with `M'` depending only on `X`, `M`, `d` and `k` fails as well: the same with
`d = 2` and `k = ℝ`, that is, for every positive integer `M`, every real `X` and every real
`M' > 0` there are a quadratic form `f` over `ℝ` and a positive integer `C` satisfying all the
hypotheses, with at least `M C` variables, such that every choice of `M C` variables gives
`h_ℝ(f|_{x' = 0}) > h_ℝ(f) - M' C`. -/
theorem main :
    (∀ M : ℕ, 0 < M → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      ∀ (k : Type u) [Field k] (n d : ℕ) (f : MvPolynomial (Fin n) k), 1 < d →
        f.IsHomogeneous d →
        (∀ j : Fin n, schmidtRank (restrict {j} f) = schmidtRank f - 1) →
        ∃ M' : ℝ, 0 < M' ∧ ∀ C : ℕ, 0 < C → X * C < schmidtRank f →
          ∃ S : Finset (Fin n), S.card = M * C ∧
            (schmidtRank (restrict S f) : ℝ) ≤ schmidtRank f - M' * C) ∧
    (∀ M : ℕ, 0 < M → ∀ X : ℝ, ∀ M' : ℝ, 0 < M' →
      ∀ (k : Type u) [Field k] [CharZero k],
        ∃ (n d : ℕ) (f : MvPolynomial (Fin n) k) (C : ℕ),
          1 < d ∧ f.IsHomogeneous d ∧
          (∀ j : Fin n, schmidtRank (restrict {j} f) = schmidtRank f - 1) ∧
          0 < C ∧ X * C < schmidtRank f ∧ M * C ≤ n ∧
          ∀ S : Finset (Fin n), S.card = M * C →
            (schmidtRank f : ℝ) - M' * C < schmidtRank (restrict S f)) ∧
    (∀ M : ℕ, 0 < M → ∀ X : ℝ, ∀ M' : ℝ, 0 < M' →
      ∃ (n : ℕ) (f : MvPolynomial (Fin n) ℝ) (C : ℕ),
        f.IsHomogeneous 2 ∧
        (∀ j : Fin n, schmidtRank (restrict {j} f) = schmidtRank f - 1) ∧
        0 < C ∧ X * C < schmidtRank f ∧ M * C ≤ n ∧
        ∀ S : Finset (Fin n), S.card = M * C →
          (schmidtRank f : ℝ) - M' * C < schmidtRank (restrict S f)) := by
  sorry

end OMA.S_mo_208081_c2
