-- corrects: arxiv-2010.08343
import Mathlib

/-!
Modules with Non-Cyclic Socle and the Extension Property, https://arxiv.org/abs/2010.08343
(Ali Assem Abd-AlQader Mahmoud).

Question: a finite module alphabet with a cyclic socle has the extension property (EP) for
symmetrized weight compositions; "the necessity remained an open question" (does EP force the
socle to be cyclic?).

Background result (a known case of a question that has since been answered yes): `main` proves the necessity for a
finite module `A` over a finite commutative ring `R` whenever any two elements of `A` that generate simple
submodules and have the same annihilator are exchanged by an `R`-automorphism of `A`; in particular (second part) a
finite vector space `V` over a finite field has EP only if its dimension is at most 1. This is not new. The thesis
proves the necessity, over any finite ring, under its "socle condition" (Theorem 3.2.10), and for commutative `R`
the homogeneity assumed here is equivalent to that condition, so `main` is the commutative case of that theorem.
The necessity without such a condition is claimed in arXiv:1412.6083 and arXiv:1505.00466 and in S. Dyshko,
arXiv:1512.05486; `main` does not cover modules without homogeneity or noncommutative rings. The two codes used in
the proof are in the style of J. Wood.

Model: a code of length `ι` is a submodule `C` of `ι → A`; `swc x a` counts the coordinates of `x` in the
`Aut_R(A)`-orbit of `a`; EP says that every linear injective map `f : C → A^ι` that preserves `swc` is the
restriction of a monomial map (a permutation of coordinates and an automorphism in each
coordinate). `socle R A` is the sum of the simple submodules.

The parent stated only the textbook parity-check matrix of a standard generator matrix.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2010_08343_c2

/-- The number of coordinates of `x` lying in the `Aut_R(A)`-orbit of `a`. -/
noncomputable def swc (R : Type) [Ring R] {A : Type} [AddCommGroup A] [Module R A]
    {ι : Type} [Fintype ι] (x : ι → A) (a : A) : ℕ :=
  Nat.card {i : ι // ∃ τ : A ≃ₗ[R] A, τ a = x i}

/-- The extension property for symmetrized weight compositions (for the full automorphism group). -/
def ExtensionProperty (R : Type) [Ring R] (A : Type) [AddCommGroup A] [Module R A] : Prop :=
  ∀ (ι : Type) [Fintype ι] (C : Submodule R (ι → A)) (f : C →ₗ[R] (ι → A)),
    Function.Injective f →
    (∀ (x : C) (a : A), swc R (f x) a = swc R (x : ι → A) a) →
    ∃ (σ : Equiv.Perm ι) (τ : ι → (A ≃ₗ[R] A)),
      ∀ (x : C) (i : ι), f x i = τ i ((x : ι → A) (σ i))

/-- The socle: the sum of all simple submodules. -/
def socle (R : Type) [Ring R] (A : Type) [AddCommGroup A] [Module R A] : Submodule R A :=
  sSup {N : Submodule R A | IsSimpleModule R N}

theorem main :
    (∀ (R : Type) [CommRing R] [Finite R] (A : Type) [AddCommGroup A] [Module R A] [Finite A],
      (∀ a b : A, IsSimpleModule R (Submodule.span R {a}) → IsSimpleModule R (Submodule.span R {b}) →
        (∀ r : R, r • a = 0 ↔ r • b = 0) → ∃ τ : A ≃ₗ[R] A, τ a = b) →
      ExtensionProperty R A → ∃ a : A, socle R A = Submodule.span R {a}) ∧
    (∀ (K : Type) [Field K] [Finite K] (V : Type) [AddCommGroup V] [Module K V] [Finite V],
      ExtensionProperty K V → Module.finrank K V ≤ 1) := by sorry

end OMA.S_arxiv_2010_08343_c2
