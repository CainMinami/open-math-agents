-- corrects: mo-360489
import Mathlib

/-!
# Invariant linear forms of the orthogonal group of a quadratic form over 𝔽₂

Source: https://mathoverflow.net/questions/360489 (comment by abx on the question).

The question concerns the monodromy of smooth plane curves of odd degree `d`, whose image is the
stabilizer of a quadratic form `q` on `H¹(X, ℤ/2) ≅ 𝔽₂^{2g}` refining the nondegenerate
intersection form; the question proposes the form attached to the theta characteristic
`N = O((d-3)/2)`. Asked why the quadratic form preserved by the monodromy is
unique, abx answers in a comment: two such quadratic forms differ by a linear form, and "there is
no nonzero linear form invariant under `O(q)`".

The sentence fails for exactly one kind of form: `g = 1` and `q` of Arf invariant 0 (on the
hyperbolic plane `q(x, y) = xy` the linear form `x + y` is invariant). For `g = 1` and Arf
invariant 1, that is, `q = 1` on all three nonzero vectors, it holds, and so it does for every
`g ≥ 2`. The forms of the question are of these kinds: `d = 3` gives `g = 1` and `N = O`,
whose form `q(L) = h⁰(L ⊗ N) - h⁰(N) (mod 2)` is `0 - 1 = 1` for every nonzero 2-torsion `L`;
`d ≥ 5` gives `g = (d-1)(d-2)/2 ≥ 6`. This file states the sentence for every quadratic form `q` on `𝔽₂^{2g}`,
`g ≥ 1`, with nondegenerate polar form and with `g ≥ 2` or `q = 1` on every nonzero vector.

Conventions: `𝔽₂^{2g}` is `Fin (2 * g) → ZMod 2`; a quadratic form is Mathlib's
`QuadraticForm (ZMod 2) _`; its polar form `q(x + y) - q(x) - q(y)` is
`QuadraticMap.polarBilin q`; `O(q)` is the type `q.IsometryEquiv q` of linear automorphisms
preserving `q`; a linear form is an element of `Module.Dual (ZMod 2) _`.

Credit: corrected statement: @TataSatyaPratheek.

What was corrected (review issue #294186, following #259653): the previous edition `mo-360489`
stated the sentence for every `g ≥ 1` and every such `q`, and is refuted at `g = 1` by
`q(x, y) = xy`. The hypothesis `1 < g ∨ ∀ v, v ≠ 0 → q v = 1` is added; it excludes exactly the
forms with `g = 1` and Arf invariant 0. Everything else is unchanged.

Not stated here: the monodromy question itself and the uniqueness of the form fixed by the
monodromy group.
-/

namespace OMA.S_mo_360489_c2

/-- abx's claim: for every `g ≥ 1` and every quadratic form on `𝔽₂^{2g}` with nondegenerate
polar form, other than the forms of Arf invariant 0 for `g = 1`, the only linear form invariant
under the orthogonal group is zero. -/
theorem main :
    ∀ (g : ℕ), 0 < g → ∀ Q : QuadraticForm (ZMod 2) (Fin (2 * g) → ZMod 2),
      (QuadraticMap.polarBilin Q).Nondegenerate →
      (1 < g ∨ ∀ v : Fin (2 * g) → ZMod 2, v ≠ 0 → Q v = 1) →
      ∀ l : Module.Dual (ZMod 2) (Fin (2 * g) → ZMod 2),
        (∀ (f : Q.IsometryEquiv Q) (v : Fin (2 * g) → ZMod 2), l (f v) = l v) → l = 0 := by
  sorry

end OMA.S_mo_360489_c2
