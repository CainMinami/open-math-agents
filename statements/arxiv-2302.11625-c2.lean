-- corrects: arxiv-2302.11625
import Mathlib

/-!
On automorphisms of quantum Schubert cells, https://arxiv.org/abs/2302.11625 (Garrett Johnson, Hayk Melikyan)
Question (Conjecture 1.1): let `g` be a finite dimensional complex simple Lie algebra of rank `r > 1`, `J` a nonempty set of
simple roots and `q` not a root of unity. Then the automorphism group of the quantized nilradical `U_q(n_J)` is
`(Kˣ)^r ⋊ Dynkin-Aut_J(g)`, except when `U_q(n_J)` is the quantum affine 3-space (`g = sl(4)`, `J = {α₁}` or `{α₃}`).
Partial answer: the smallest case, `g = sl(3)` and `J = {α₁}` or `{α₂}`. Here `r = 2`, no nontrivial diagram symmetry
fixes `J`, and `U_q(n_J)` is the quantum plane with generators `x, y` and the relation `x y = q y x` (this identification
is quoted from the paper, not proved here). `main` says, for every field `K` and every nonzero `q` that is not a root of
unity: each automorphism of the quantum plane scales `x` and `y` by unique nonzero constants, every pair of nonzero
constants occurs, and the automorphism group is isomorphic to `Kˣ × Kˣ`.
This case is known: it is due to Alev and Chamarie, as the paper recalls. Still open, and not settled here: the conjecture
in general.
Modelling: the quantum plane is the free algebra on two generators modulo that relation (`RingQuot`).
The parent stated only an abstract fact on graded automorphisms and computed no automorphism group.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2302_11625_c2

/-- The defining relation `x y = q y x` on the free algebra with generators `x = ι 0` and `y = ι 1`. -/
inductive Rel (K : Type) [Field K] (q : K) : FreeAlgebra K (Fin 2) → FreeAlgebra K (Fin 2) → Prop
  | comm : Rel K q (FreeAlgebra.ι K 0 * FreeAlgebra.ι K 1) (q • (FreeAlgebra.ι K 1 * FreeAlgebra.ι K 0))

/-- The quantum plane. -/
abbrev QPlane (K : Type) [Field K] (q : K) : Type := RingQuot (Rel K q)

/-- The generator `x`. -/
noncomputable def x (K : Type) [Field K] (q : K) : QPlane K q := RingQuot.mkAlgHom K (Rel K q) (FreeAlgebra.ι K 0)

/-- The generator `y`. -/
noncomputable def y (K : Type) [Field K] (q : K) : QPlane K q := RingQuot.mkAlgHom K (Rel K q) (FreeAlgebra.ι K 1)

theorem main :
    ∀ (K : Type) [Field K] (q : K), q ≠ 0 → (∀ n : ℕ, 0 < n → q ^ n ≠ 1) →
      (∀ φ : QPlane K q ≃ₐ[K] QPlane K q, ∃! c : Kˣ × Kˣ,
        φ (x K q) = (c.1 : K) • x K q ∧ φ (y K q) = (c.2 : K) • y K q) ∧
      (∀ c : Kˣ × Kˣ, ∃! φ : QPlane K q ≃ₐ[K] QPlane K q,
        φ (x K q) = (c.1 : K) • x K q ∧ φ (y K q) = (c.2 : K) • y K q) ∧
      Nonempty ((QPlane K q ≃ₐ[K] QPlane K q) ≃* (Kˣ × Kˣ)) := by sorry

end OMA.S_arxiv_2302_11625_c2
