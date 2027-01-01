-- corrects: mo-316555
import Mathlib

/-!
# Symmetries and the orthogonal group of a lattice over a dyadic local field

Source: https://mathoverflow.net/questions/316555 (asked by user125345 on 2018-11-30; one answer,
by WKC, 2019-04-13; no comments when we read the page on 2026-12-31).
Credit: @pankajarm

## The question, word for word

Title: "On the orthogonal group of a lattice on a quadratic space over dyadic local field"

> Let $F$ be a local field with valuation ring $R$. $V$ is a n dimensional non-singular quadratic space over $F$ with bilinear form $B$ and quadratic map $Q$. As usual, $O(V)$ denotes the orthogonal group of $V$. Given a lattice $L$ on $V$. The orthogonal group of $L$ is defined to be $$O(L)=:\{\sigma\in O(V):\ \sigma (L)=L\}.$$
>
> Clearly, for a maximal anisotropic vector $u\in V$, the symmetry $\tau_u\in O(L)$ if and only if $\frac{2B(u,L)}{Q(u)}\in R$. When $F$ is non-dyadic, this is equivalent to saying that the sublattice $Ru$ splits in $L$. And by induction on the dimension $n$, it is easy to show that each element of $O(L)$ is a product of at most $2n-1$ symmetries in $O(L)$.
>
> Along this line, when $F$ is dyadic, are there any results on $O(L)$ similar to the non-dyadic case?

The question is open-ended. The text on Left to Solve makes it definite: "is every element of `O(L)`
a product of (boundedly many) symmetries lying in `O(L)`?"

## What is stated

`F` is any dyadic local field: a nonarchimedean local field of characteristic zero in which `2` is
not a unit of the valuation ring `𝒪[F]`. `𝓀[F]` is its residue field. `main` has three parts.

1. The asker's criterion, for every non-degenerate `Q` and every lattice `L`: for an anisotropic
   `u` that is a maximal (primitive) vector of `L`, `τ_u` lies in `O(L)` if and only if
   `2B(u,x)/Q(u)` is in `𝒪[F]` for all `x` in `L`.
2. Yes, with the asker's own bound, when the residue field is not `𝔽₂` and `L` is even modular:
   every element of `O(L)` is a product of at most `2n - 1` symmetries lying in `O(L)`, where
   `n = dim V`. Every `n` and every such `L` is covered.
3. No in general: when the residue field is `𝔽₂` (for example for `F = ℚ_2`) there are a
   4-dimensional non-degenerate space, an even modular lattice `L` on it and an element of `O(L)`
   that is not a product of any number of symmetries lying in `O(L)`.

So the literal analogue of the non-dyadic theorem is false for dyadic fields, and for the class of
even modular lattices it holds over `F` exactly when the residue field of `F` has more than two
elements.

Conventions.

- `QuadraticMap.polar Q x y = Q (x + y) - Q x - Q y` is the asker's `2B(x,y)`, with
  `Q x = B(x,x)`.
- A lattice on `V` is a finitely generated `𝒪[F]`-submodule that spans `V` over `F` (Mathlib's
  `Submodule.IsLattice`).
- "Even modular" means that after multiplying `Q` by some `c ≠ 0` the form takes integral values
  on `L` and `L` is its own dual for the polar form `2cB`. In O'Meara's language: `L` is
  modular and its norm ideal is twice its scale ideal, the smallest possible value.
  Multiplying `Q` by a constant changes neither `O(L)` nor any symmetry.
- A product of symmetries is a list `l` of vectors; the empty list gives the identity. For
  `n = 0` the bound `2 * n - 1` is `0` in natural numbers, which is correct there.

Not covered: lattices that are not even modular in part 2 (nothing is claimed for them when the
residue field is not `𝔽₂`); which lattices are exceptions when the residue field is `𝔽₂`, beyond the
one example; and the generation of `O(L)` by symmetries together with Eichler transformations,
which is what WKC's answer suggests for all lattices.

## How it is settled

Part 3. Take `L = 𝒪[F]^4` with `Q(x) = x₁x₂ + x₃x₄`, two hyperbolic planes, and let `s` exchange the
planes. If `u` is primitive and `τ_u` is in `O(L)` then `Q(u)` is a unit, so modulo the maximal ideal
`τ_u` acts as the transvection of a vector of `𝔽₂^4` with `Q = 1`. There are six such vectors, in
two triples, `{1100, 1011, 0111}` and `{0011, 1110, 1101}`. Each of the six transvections maps each
triple to itself, but `s` exchanges the triples. This is the classical exception of the
orthogonal group of plus type in dimension 4 over `𝔽₂`.

Part 2. After scaling, `L` is unimodular for the polar form and has a basis `w₁, …, wₙ` with
`Q(w₁)` a unit; let `x₁, …, xₙ` be the dual basis, again a basis of `L`. Given `σ` in `O(L)`, make it
fix `xₙ, …, x₁` one after the other. If `σ` fixes `x_i` for `i > j`, put `x = x_j`, `y = σx`. If
`Q(x - y)` is a unit, the symmetry of `x - y` moves `y` to `x` and keeps the earlier vectors
fixed. If not, choose `w` in `L` orthogonal to the earlier vectors with `Q(w)`, `2B(x,w)`, `2B(y,w)`
all units; then `Q(x - τ_w y)` is a unit and two symmetries suffice. Such a `w` is found in
the form `z + t w₁`, where `t` has to avoid the roots of a nonzero polynomial of degree at most 3
over the residue field, which has at least 4 elements. At the last vector one symmetry is enough,
which gives `2(n-1) + 1 = 2n - 1`.

## Earlier work

- WKC's answer (327946), in full: "I don't think that it is true for dyadic local fields. But I
  think in that case $O(L)$ is generated by symmetries and Eichler-transformations. Try the paper
  ``Generation of integral orthogonal groups over dyadic local fields" by Fei Xu, appeared in
  Pacific J, 1995." So the negative answer was first suggested there, without an example.
- The parent `statements/mo-316555.lean` asserts the bound `2n - 1` for all dyadic fields and all
  lattices. The source does not conjecture that, and it is false. The site records a disproof by @alireza-karimi
  (pull request 185596, 2026-12-12, written with Codex). That Lean file already contains the
  counterexample of part 3 for `F = ℚ_2`, as the determinant form on 2 by 2 matrices, and the
  same argument with a set of residue vectors kept by all integral symmetries; its proof never
  uses the length of the product. The idea of part 3 is therefore not new here. What is added in
  part 3 is the statement itself, for products of any length, and all fields with residue
  field `𝔽₂`.
- The community review, issue 262423 (2026-12-31, reported by CydeWeys, confirmed by JJYYY-JJY and
  vmancier), says that the post asks an open-ended question about which generation results hold
  over dyadic fields, and that the parent invented a universal claim that is classically false.
- The mathematics of parts 2 and 3 is classical. As we recall, generation of `O(L)` by symmetries
  was treated by O. T. O'Meara and B. Pollak (Generation of local integral orthogonal groups, I
  and II, Math. Z., 1960s) and, over local rings, by M. Kneser (Witts Satz für quadratische
  Formen über lokalen Ringen, 1972). We name these from memory and did not consult them or Fei
  Xu's paper. We claim as ours only this write-up and the Lean proof, which was written with
  Claude Code.
-/

namespace OMA.S_mo_316555_c2

open Module ValuativeRel

/-- The symmetry `τ_u(x) = x - (2B(u,x)/Q(u)) u`. It is used only for `Q u ≠ 0`. -/
noncomputable def symmetry {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (u x : V) : V :=
  x - (QuadraticMap.polar Q u x / Q u) • u

/-- The quadratic space `(V, Q)` is non-degenerate (non-singular). -/
def Nondegenerate {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) : Prop :=
  ∀ x, (∀ y, QuadraticMap.polar Q x y = 0) → x = 0

/-- The map `f` carries the lattice `L` onto itself, `f(L) = L`. -/
def Preserves {F V : Type} [Field F] [ValuativeRel F] [AddCommGroup V] [Module F V]
    (L : Submodule 𝒪[F] V) (f : V → V) : Prop :=
  f '' (L : Set V) = L

/-- `σ` is an element of `O(L)`: an isometry of `(V, Q)` with `σ(L) = L`. -/
def InOrthogonalGroup {F V : Type} [Field F] [ValuativeRel F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (L : Submodule 𝒪[F] V) (σ : V ≃ₗ[F] V) : Prop :=
  (∀ x, Q (σ x) = Q x) ∧ Preserves L σ

/-- `u` is a maximal (primitive) vector of `L`: it lies in `L`, and only integral multiples of it
do. -/
def IsMaximalVector {F V : Type} [Field F] [ValuativeRel F] [AddCommGroup V] [Module F V]
    (L : Submodule 𝒪[F] V) (u : V) : Prop :=
  u ∈ L ∧ ∀ a : F, a • u ∈ L → a ∈ 𝒪[F]

/-- `L` is even modular: for some scaling `c ≠ 0` the form `cQ` is integral on `L`, and `L` is
equal to its dual for the polar form of `cQ`. (That `L` lies in its dual follows from
integrality, so only the other inclusion is written.) -/
def IsEvenModular {F V : Type} [Field F] [ValuativeRel F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (L : Submodule 𝒪[F] V) : Prop :=
  ∃ c : F, c ≠ 0 ∧ (∀ x ∈ L, c * Q x ∈ 𝒪[F]) ∧
    ∀ x, (∀ y ∈ L, c * QuadraticMap.polar Q x y ∈ 𝒪[F]) → x ∈ L

/-- `σ` is the product `τ_{u₁} ∘ ⋯ ∘ τ_{u_m}` for the list `l = [u₁, …, u_m]`, and all these
symmetries lie in `O(L)`. (Every symmetry is an isometry, so only `τ_u(L) = L` is asked.) -/
def IsProductOfSymmetries {F V : Type} [Field F] [ValuativeRel F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (L : Submodule 𝒪[F] V) (l : List V) (σ : V ≃ₗ[F] V) : Prop :=
  (∀ u ∈ l, Q u ≠ 0 ∧ Preserves L (symmetry Q u)) ∧ ∀ x, σ x = l.foldr (symmetry Q) x

theorem main :
    ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F], ¬ IsUnit (2 : 𝒪[F]) →
      (∀ (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
        (Q : QuadraticForm F V), Nondegenerate Q →
        ∀ (L : Submodule 𝒪[F] V) [L.IsLattice F],
          (∀ u, IsMaximalVector L u → Q u ≠ 0 →
            (Preserves L (symmetry Q u) ↔ ∀ x ∈ L, QuadraticMap.polar Q u x / Q u ∈ 𝒪[F])) ∧
          (Nat.card 𝓀[F] ≠ 2 → IsEvenModular Q L →
            ∀ σ : V ≃ₗ[F] V, InOrthogonalGroup Q L σ →
              ∃ l : List V, l.length ≤ 2 * finrank F V - 1 ∧ IsProductOfSymmetries Q L l σ)) ∧
      (Nat.card 𝓀[F] = 2 →
        ∃ (V : Type) (_ : AddCommGroup V) (_ : Module F V) (Q : QuadraticForm F V)
          (L : Submodule 𝒪[F] V),
          finrank F V = 4 ∧ Nondegenerate Q ∧ L.IsLattice F ∧ IsEvenModular Q L ∧
          ∃ σ : V ≃ₗ[F] V, InOrthogonalGroup Q L σ ∧
            ∀ l : List V, ¬ IsProductOfSymmetries Q L l σ) := by
  sorry

end OMA.S_mo_316555_c2
