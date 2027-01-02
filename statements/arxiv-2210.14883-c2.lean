-- corrects: arxiv-2210.14883
import Mathlib

/-!
Integrability of the Six-Vertex model and the Yang-Baxter Groupoid, https://arxiv.org/abs/2210.14883
(Slava Naprienko)

The question, Conjecture B.2 of the appendix: let `A ⊂ End(V ⊗ V)` be such that (1) for `u, v ∈ A` the
Yang-Baxter equation `[[u,w,v]] = 0` has a unique solution `w` up to a scalar (printed: "solution w ∈ A"), (2) every `a ∈ A` is
invertible and `a⁻¹ ∈ A`. Write `u ∗ v = w` when this `w` lies in `A`. Then `∗` is associative in the strong
sense: "if u ∗ v and v ∗ w are defined, then both (u ∗ v) ∗ w and u ∗ (v ∗ w) exist, and they are equal".

Counterexample: `main` gives a set `A` of endomorphisms of `V ⊗ V`, `V = ℂ²`, containing the identity, that
satisfies (1) and (2), and a `u ∈ A` such that `u ∗ u` is defined but neither `(u ∗ u) ∗ u` nor
`u ∗ (u ∗ u)` is. So the existence part of the conjecture fails when `∗` is a partial operation, the reading
explained below. For the same `A` the weaker
original form of Brubaker, Bump and Friedberg (if all four composites are defined, then
`(u ∗ v) ∗ w = u ∗ (v ∗ w)` up to a scalar) is proved. That weaker form for all `A` remains open here.

The set is `A = {c (1 + x P) : c ≠ 0, x ≠ 1, x ≠ -1}` with `P` the flip (Yang's classical R-matrices), where
`∗` adds the parameters `x`; `u = 1 + P/3`, and `1 + P` is not invertible. In `Admissible`, condition (1) is
taken in the strong form: there is a nonzero solution `w` in all of `End(V ⊗ V)`, in `A` or not, and every
solution in `End(V ⊗ V)` is a multiple of it; as in the paper, `u ∗ v` is undefined when this `w` is not in
`A` ("if w ∉ P(A), we leave the composition u ∗ v undefined"). The printed (1) literally asks for `w ∈ A` for all
`u, v ∈ A`; then `∗` would be defined everywhere, and for that literal reading this is not a counterexample.
`e12 u = u ⊗ 1` and `e23 w = 1 ⊗ w` act on `V ⊗ V ⊗ V`.
The parent statement only had identities for `[[u,w,v]]` proved in the paper, not the conjecture.
We did not check whether this counterexample is in the literature.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2210_14883_c2

/-- Endomorphisms of `V ⊗ V` for `V = ℂ²`. -/
abbrev Mat2 := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

/-- Endomorphisms of `V ⊗ V ⊗ V`. -/
abbrev Mat3 := Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ

/-- `u ⊗ 1`. -/
def e12 (u : Mat2) : Mat3 :=
  Matrix.of fun i j => if i.2.2 = j.2.2 then u (i.1, i.2.1) (j.1, j.2.1) else 0

/-- `1 ⊗ w`. -/
def e23 (w : Mat2) : Mat3 :=
  Matrix.of fun i j => if i.1 = j.1 then w i.2 j.2 else 0

/-- The Yang-Baxter equation `[[u,w,v]] = 0`. -/
def YB (u w v : Mat2) : Prop := e12 u * e23 w * e12 v = e23 v * e12 w * e23 u

/-- Hypotheses (1) and (2) of Conjecture B.2. -/
def Admissible (A : Set Mat2) : Prop :=
  (∀ u ∈ A, ∀ v ∈ A, ∃ w : Mat2, w ≠ 0 ∧ YB u w v ∧ ∀ w' : Mat2, YB u w' v → ∃ c : ℂ, w' = c • w) ∧
  ∀ a ∈ A, IsUnit a ∧ a⁻¹ ∈ A

/-- `u ∗ v` is defined and represented by `w`. -/
def Comp (A : Set Mat2) (u v w : Mat2) : Prop := w ∈ A ∧ YB u w v

theorem main : ∃ A : Set Mat2, Admissible A ∧ 1 ∈ A ∧
    (∃ u ∈ A, ∃ uu : Mat2, Comp A u u uu ∧
      (¬ ∃ z, Comp A uu u z) ∧ ¬ ∃ z, Comp A u uu z) ∧
    ∀ u ∈ A, ∀ v ∈ A, ∀ w ∈ A, ∀ uv vw z z' : Mat2,
      Comp A u v uv → Comp A v w vw → Comp A uv w z → Comp A u vw z' →
      ∃ c : ℂ, c ≠ 0 ∧ z' = c • z := by sorry

end OMA.S_arxiv_2210_14883_c2
