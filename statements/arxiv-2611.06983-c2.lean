-- corrects: arxiv-2611.06983
import Mathlib

/-!
# Local decomposition, the Euler element, graph contractions, and quadratic Lie algebras

Source: https://arxiv.org/abs/2611.06983 (Jiancai Sun and Ruochen Yang,
*Classification and C₂-cofiniteness of rational vertex operator algebras generated in
low conformal weights*):
- Proposition 3.7 (`prop:local`), Section 3.2;
- Definition 3.8 (`def:euler`) and Lemma 3.9 (`lem:euler`), Section 3.2;
- Definition 4.1 (`def:graph`), Lemma 4.3 (`lem:dual-basis`), Example 4.4 (`ex:contractions`),
  and Lemma 4.5 (`lem:graph`), Section 4.1;
- Definition 6.3 (`def:quadratic`), Definition 6.14 (`def:orthogonal`), and
  Lemma 6.15 (`lem:orthogonal-basic`), Section 6.2.

What this file states (correcting the scope of `arxiv-2611.06983`, which stated only
Lemma 3.9 as an isolated auxiliary lemma):
1. Lemma 3.9 (`lem:euler`), retaining the parent statement verbatim: for any
   finite-dimensional commutative associative unital `ℂ`-algebra `A`, linear form
   `f : A →ₗ[ℂ] ℂ`, finite basis `b`, and dual basis `d` with `f (b i * d j) = δ_{ij}`,
   the Euler element `e = ∑ i, b i * d i` is independent of the choice of basis and dual
   basis, satisfies `f (e * a) = Algebra.trace ℂ A a` and `f e = dim A`, spans the socle
   `{x | ∀ y ∈ m, x * y = 0}` when `A` is local, and satisfies `e ∈ m` and `e^2 = 0` when
   `A` is local and not isomorphic to `ℂ`.
2. Proposition 3.7 (`prop:local`): every finite-dimensional commutative associative unital
   `ℂ`-algebra decomposes into nonzero primitive pairwise orthogonal idempotents
   `e_1, ..., e_s` summing to `1` (`s = 0` when `A = 0`) such that each corner `e_i A` is
   a local algebra (its non-units form an ideal) with identity `e_i`; this family of
   idempotents is unique up to permutation; for a Frobenius form `f`, distinct corners are
   orthogonal and each restricted form is nondegenerate; and in the local case the socle is
   one-dimensional, with `Soc(A) ⊆ m` whenever `A ≄ ℂ`.
3. Lemma 4.3 (`lem:dual-basis`) and the contraction identity `eq:collapse`: for a Frobenius
   form `f` and finite basis `b`, the Gram matrix `η_{ij} = f (b i * b j)` is invertible,
   `d i = ∑ j, η^{ij} • b j` is dual to `b`, every `a ∈ A` expands as
   `∑ i, ∑ j, f (a * b i) * η^{ij} • b j`, and `∑ i, ∑ j, f (a * b i) * η^{ij} * f (b j * c) = f (a * c)`.
4. Example 4.4 (`ex:contractions`): for a Frobenius form `f` and basis `b`, the single-vertex
   self-loop graph evaluates to `f e = dim A`, and the two-vertex three-edge graph evaluates
   to `f (e^2)`, which vanishes when `A` is local and `A ≄ ℂ`.
5. Lemma 4.5 (`lem:graph`): modeling a finite multigraph with possible self-loops and
   multiple edges by a vertex type `V`, a half-edge type `H`, an attachment map `vtx : H → V`,
   and a fixed-point-free involution `flip : H → H`, if every vertex has degree at least `2`
   and the graph is nonempty and connected, then `|E| ≥ |V|` and its tensor contraction equals
   `f (e^(|E| - |V| + 1))`; if additionally `A` is local, `A ≄ ℂ`, and some vertex has degree
   strictly greater than `2`, then the contraction vanishes. For any (possibly empty or
   disconnected) finite graph with all degrees at least `2`, the contraction equals the
   product of the contractions over its connected components (with empty product `1`).
6. Lemma 6.15 (`lem:orthogonal-basic`): for any finite-dimensional complex Lie algebra `L`
   equipped with a symmetric invariant nondegenerate bilinear form `B` (a quadratic Lie
   algebra, Definition 6.3): (1) `(X⊥)⊥ = X`, `dim X + dim X⊥ = dim L`, and nondegeneracy
   gives `L = X ⊕ X⊥` with nondegenerate restrictions; (2) for an ideal `X`, `X⊥` is an
   ideal with `[X, X⊥] = 0`; (3) `Z(L) = [L, L]⊥`; (4) a nondegenerate ideal `X` yields an
   orthogonal direct sum of quadratic Lie algebras `L = X ⊥ X⊥`; (5) an isotropic ideal `X`
   is abelian and sits inside `X⊥`, and `X⊥ / X` carries the induced quadratic Lie algebra
   structure.

Not covered: the vertex operator algebra constructions and classification theorems
(Theorems 1.1 and 1.3, Corollary 1.2, Sections 3.3, 4.2-4.3, 5, 6.1, 6.3, and 7), and the
remaining Lie-algebra lemmas in Section 6.2 (Proposition 6.13, Lemma 6.16, and Lemmas
6.19-6.25). This formalizes only the finite-dimensional commutative Frobenius algebra,
graph contraction, and basic quadratic Lie algebra results listed above; it does not settle
the paper's classification results or Zhu's conjecture.

Credit: @yhay81.
-/

open scoped BigOperators Matrix

namespace OMA.S_arxiv_2611_06983_c2

/-- Dual basis condition for a linear form `f` on a commutative `ℂ`-algebra `A`. -/
def IsDual {A ι : Type*} [CommRing A] [Algebra ℂ A] [DecidableEq ι]
    (f : A →ₗ[ℂ] ℂ) (b : Module.Basis ι ℂ A) (d : ι → A) : Prop :=
  ∀ i j, f (b i * d j) = if i = j then 1 else 0

/-- The Euler element `∑ i, b i * d i` (Definition 3.8). -/
noncomputable def euler {A ι : Type*} [CommRing A] [Algebra ℂ A] [Fintype ι]
    (b : Module.Basis ι ℂ A) (d : ι → A) : A :=
  ∑ i, b i * d i

/-- The Gram matrix `η_{ij} = f (b i * b j)` of the Frobenius pairing. -/
noncomputable def gramMatrix {A ι : Type*} [CommRing A] [Algebra ℂ A]
    (f : A →ₗ[ℂ] ℂ) (b : Module.Basis ι ℂ A) : Matrix ι ι ℂ :=
  fun i j => f (b i * b j)

/-- Nondegeneracy of the pairing `(a, b) ↦ f (a * b)` (Definition 3.3). -/
def IsFrobenius {A : Type*} [CommRing A] [Algebra ℂ A] (f : A →ₗ[ℂ] ℂ) : Prop :=
  ∀ a : A, (∀ b : A, f (a * b) = 0) → a = 0

/-- A nonzero idempotent that cannot be split as a sum of two nonzero orthogonal idempotents. -/
def IsPrimitiveIdempotent {A : Type*} [CommRing A] (e : A) : Prop :=
  e ≠ 0 ∧ e * e = e ∧
    ∀ e₁ e₂ : A, e₁ * e₁ = e₁ → e₂ * e₂ = e₂ → e₁ * e₂ = 0 → e₁ + e₂ = e →
      e₁ = 0 ∨ e₂ = 0

/-- Invertibility in the corner algebra `e A` with identity `e`. -/
def IsCornerUnit {A : Type*} [CommRing A] (e x : A) : Prop :=
  ∃ y : A, y * e = y ∧ x * y = e

/-- Locality of the corner algebra `e A`: `e ≠ 0` and its non-units are closed under addition
(equivalently, form a unique maximal ideal). -/
def IsLocalCorner {A : Type*} [CommRing A] (e : A) : Prop :=
  e ≠ 0 ∧ ∀ x y : A, x * e = x → y * e = y →
    ¬ IsCornerUnit e x → ¬ IsCornerUnit e y → ¬ IsCornerUnit e (x + y)

/-- The socle `{x ∈ A | ∀ y ∈ m, x * y = 0}` of a local commutative `ℂ`-algebra. -/
def socle {A : Type*} [CommRing A] [Algebra ℂ A] [IsLocalRing A] : Submodule ℂ A where
  carrier := {x : A | ∀ y ∈ IsLocalRing.maximalIdeal A, x * y = 0}
  add_mem' := fun hx hy y hmy => by rw [add_mul, hx y hmy, hy y hmy, add_zero]
  zero_mem' := fun y _ => zero_mul y
  smul_mem' := fun c x hx y hmy => by rw [smul_mul_assoc, hx y hmy, smul_zero]

/-- A finite multigraph (allowing self-loops and multiple edges) given by half-edges. -/
structure HalfEdgeGraph (V H : Type*) where
  vtx : H → V
  flip : H → H
  flip_inv : Function.Involutive flip
  flip_ne : ∀ h : H, flip h ≠ h

/-- Degree of a vertex: number of attached half-edges (each self-loop counts twice). -/
noncomputable def HalfEdgeGraph.deg {V H : Type*} [Fintype H] [DecidableEq V]
    (Γ : HalfEdgeGraph V H) (v : V) : ℕ :=
  (Finset.univ.filter (fun h => Γ.vtx h = v)).card

/-- Number of edges of a finite half-edge graph. -/
noncomputable def HalfEdgeGraph.edgeCount {V H : Type*} [Fintype H]
    (_Γ : HalfEdgeGraph V H) : ℕ :=
  Fintype.card H / 2

/-- Adjacency relation induced by edges of a half-edge graph. -/
def graphAdj {V H : Type*} (Γ : HalfEdgeGraph V H) (v w : V) : Prop :=
  ∃ h : H, Γ.vtx h = v ∧ Γ.vtx (Γ.flip h) = w

/-- Nonempty connected finite graph (Definition 4.1). -/
def IsConnectedGraph {V H : Type*} (Γ : HalfEdgeGraph V H) : Prop :=
  Nonempty V ∧ ∀ v w : V, Relation.ReflTransGen (graphAdj Γ) v w

/-- Connected component equivalence class of a vertex. -/
abbrev graphComp {V H : Type*} (Γ : HalfEdgeGraph V H) :=
  Quot (Relation.ReflTransGen (graphAdj Γ))

/-- The subgraph induced by a connected component. -/
def HalfEdgeGraph.restrictComp {V H : Type*} (Γ : HalfEdgeGraph V H) (c : graphComp Γ) :
    HalfEdgeGraph {v : V // Quot.mk _ v = c} {h : H // Quot.mk _ (Γ.vtx h) = c} where
  vtx h := ⟨Γ.vtx h.val, h.property⟩
  flip h := ⟨Γ.flip h.val, by
    have hadj : Relation.ReflTransGen (graphAdj Γ) (Γ.vtx h.val) (Γ.vtx (Γ.flip h.val)) :=
      Relation.ReflTransGen.single ⟨h.val, rfl, rfl⟩
    exact (Quot.sound hadj).symm.trans h.property⟩
  flip_inv h := Subtype.ext (Γ.flip_inv h.val)
  flip_ne h heq := Γ.flip_ne h.val (congrArg Subtype.val heq)

/-- Tensor contraction `Z(Γ)` of Definition 4.1, equation `(eq:graphsum)`. -/
noncomputable def graphEval {A V H ι : Type*} [CommRing A] [Algebra ℂ A]
    [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H]
    [Fintype ι] [DecidableEq ι]
    (Γ : HalfEdgeGraph V H) (f : A →ₗ[ℂ] ℂ) (b : Module.Basis ι ℂ A) : ℂ :=
  let invη := (gramMatrix f b)⁻¹
  ∑ κ : H → ι,
    (∏ v : V, f (∏ h ∈ Finset.univ.filter (fun h => Γ.vtx h = v), b (κ h))) *
    (∏ e ∈ Finset.univ.image (fun h : H => s(h, Γ.flip h)),
      Sym2.lift ⟨fun h₁ h₂ => invη (κ h₁) (κ h₂), by
        intro h₁ h₂
        have hT : (gramMatrix f b)ᵀ = gramMatrix f b := by
          ext i j; simp [gramMatrix, mul_comm]
        have hinv : ((gramMatrix f b)⁻¹)ᵀ = (gramMatrix f b)⁻¹ := by
          rw [Matrix.transpose_nonsing_inv, hT]
        exact congrFun (congrFun hinv (κ h₂)) (κ h₁)⟩ e)

/-- Single-vertex self-loop graph of Example 4.4. -/
def loopGraph : HalfEdgeGraph Unit (Fin 2) where
  vtx _ := ()
  flip h := ⟨1 - h.val, by omega⟩
  flip_inv h := by ext; dsimp; omega
  flip_ne h := by intro heq; have := congrArg Fin.val heq; dsimp at this; omega

/-- Two-vertex three-edge graph of Example 4.4. -/
def thetaGraph : HalfEdgeGraph (Fin 2) (Fin 6) where
  vtx h := ⟨h.val % 2, by omega⟩
  flip h := ⟨if h.val % 2 = 0 then h.val + 1 else h.val - 1, by split_ifs <;> omega⟩
  flip_inv h := by ext; dsimp; split_ifs <;> omega
  flip_ne h := by intro heq; have := congrArg Fin.val heq; dsimp at this; split_ifs at this <;> omega

/-- A symmetric, invariant, nondegenerate bilinear form on a complex Lie algebra
(Definition 6.3). -/
def IsQuadForm {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (B : L →ₗ[ℂ] L →ₗ[ℂ] ℂ) : Prop :=
  (∀ x y : L, B x y = B y x) ∧
  (∀ x y z : L, B ⁅x, y⁆ z = B x ⁅y, z⁆) ∧
  (∀ x : L, (∀ y : L, B x y = 0) → x = 0)

/-- The orthogonal complement `X⊥ = {x ∈ L | ∀ w ∈ X, B x w = 0}` (Definition 6.14). -/
def orthComp {L : Type*} [AddCommGroup L] [Module ℂ L]
    (B : L →ₗ[ℂ] L →ₗ[ℂ] ℂ) (X : Submodule ℂ L) : Submodule ℂ L where
  carrier := {x : L | ∀ w ∈ X, B x w = 0}
  add_mem' := fun hx hy w hw => by simp [map_add, hx w hw, hy w hw]
  zero_mem' := fun w _ => by simp
  smul_mem' := fun c x hx w hw => by simp [map_smul, hx w hw]

/-- Restriction of a bilinear form to a submodule. -/
def restrictForm {L : Type*} [AddCommGroup L] [Module ℂ L]
    (B : L →ₗ[ℂ] L →ₗ[ℂ] ℂ) (X : Submodule ℂ L) : X →ₗ[ℂ] X →ₗ[ℂ] ℂ :=
  (B.comp X.subtype).flip.comp X.subtype |>.flip

/-- Restriction of a bilinear form to a Lie ideal. -/
def restrictFormIdeal {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (B : L →ₗ[ℂ] L →ₗ[ℂ] ℂ) (X : LieIdeal ℂ L) : X →ₗ[ℂ] X →ₗ[ℂ] ℂ :=
  restrictForm B X.toSubmodule

/-- The orthogonal complement of an ideal as a Lie ideal (when `B` is invariant). -/
def orthCompIdeal {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (B : L →ₗ[ℂ] L →ₗ[ℂ] ℂ) (hinv : ∀ x y z : L, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (X : LieIdeal ℂ L) : LieIdeal ℂ L where
  toSubmodule := orthComp B X.toSubmodule
  lie_mem := by
    intro a x hx w hw
    have h1 : B ⁅a, x⁆ w = - B ⁅x, a⁆ w := by rw [← lie_skew a x, map_neg, LinearMap.neg_apply]
    rw [h1, hinv x a w, hx ⁅a, w⁆ (X.lie_mem hw), neg_zero]

/-- The center `Z(L) = {x ∈ L | ∀ w, ⁅x, w⁆ = 0}` as a Lie ideal (Definition 6.14). -/
def centerIdeal (L : Type*) [LieRing L] [LieAlgebra ℂ L] : LieIdeal ℂ L where
  carrier := {x : L | ∀ w : L, ⁅x, w⁆ = 0}
  add_mem' := fun hx hy w => by rw [add_lie, hx w, hy w, add_zero]
  zero_mem' := fun w => zero_lie w
  smul_mem' := fun c x hx w => by rw [smul_lie, hx w, smul_zero]
  lie_mem := fun {a x} hx w => by
    have hax : ⁅a, x⁆ = 0 := by rw [← lie_skew a x, hx a, neg_zero]
    rw [hax, zero_lie]

/-- Main theorem combining Proposition 3.7, Lemma 3.9 (parent statement verbatim),
Lemma 4.3, Example 4.4, Lemma 4.5, and Lemma 6.15 of arXiv:2611.06983. -/
theorem main :
    /- (1) Lemma 3.9 (`lem:euler`, parent statement verbatim) -/
    (∀ {A ι : Type*} [CommRing A] [Algebra ℂ A] [Fintype ι] [DecidableEq ι]
      (f : A →ₗ[ℂ] ℂ) (b : Module.Basis ι ℂ A) (d : ι → A) (_ : IsDual f b d),
      let e := euler b d
      (∀ {κ : Type*} [Fintype κ] [DecidableEq κ] (c : Module.Basis κ ℂ A)
        (g : κ → A), IsDual f c g → e = euler c g) ∧
      (∀ a : A, f (e * a) = Algebra.trace ℂ A a) ∧
      f e = Module.finrank ℂ A ∧
      (∀ [IsLocalRing A],
        {x : A | ∀ y ∈ IsLocalRing.maximalIdeal A, x * y = 0} =
          (Submodule.span ℂ {e} : Set A) ∧
        (¬ Nonempty (A ≃ₐ[ℂ] ℂ) → e ∈ IsLocalRing.maximalIdeal A ∧ e ^ 2 = 0))) ∧
    /- (2) Proposition 3.7 (`prop:local`) -/
    (∀ {A : Type*} [CommRing A] [Algebra ℂ A] [Module.Finite ℂ A],
      (∃ (s : ℕ) (e : Fin s → A),
        (∀ i, IsPrimitiveIdempotent (e i)) ∧
        (∑ i, e i = 1) ∧
        (∀ i j, i ≠ j → e i * e j = 0) ∧
        (∀ i, IsLocalCorner (e i)) ∧
        (∀ (s' : ℕ) (e' : Fin s' → A),
          (∀ j, IsPrimitiveIdempotent (e' j)) →
          (∑ j, e' j = 1) →
          (∀ j₁ j₂, j₁ ≠ j₂ → e' j₁ * e' j₂ = 0) →
          ∃ σ : Fin s' ≃ Fin s, ∀ j, e' j = e (σ j)) ∧
        (∀ (f : A →ₗ[ℂ] ℂ), IsFrobenius f →
          (∀ i j, i ≠ j → ∀ a b : A, f ((a * e i) * (b * e j)) = 0) ∧
          (∀ i, ∀ a : A, a * e i = a → (∀ b : A, b * e i = b → f (a * b) = 0) → a = 0))) ∧
      (∀ [IsLocalRing A] (f : A →ₗ[ℂ] ℂ), IsFrobenius f →
        Module.finrank ℂ (socle (A := A)) = 1 ∧
        (¬ Nonempty (A ≃ₐ[ℂ] ℂ) →
          (socle (A := A) : Set A) ⊆ (IsLocalRing.maximalIdeal A : Set A)))) ∧
    /- (3) Lemma 4.3 (`lem:dual-basis`) and collapse identity (`eq:collapse`) -/
    (∀ {A ι : Type*} [CommRing A] [Algebra ℂ A] [Fintype ι] [DecidableEq ι]
      (f : A →ₗ[ℂ] ℂ) (_ : IsFrobenius f) (b : Module.Basis ι ℂ A),
      IsUnit (gramMatrix f b) ∧
      IsDual f b (fun i => ∑ j, (gramMatrix f b)⁻¹ i j • b j) ∧
      (∀ a : A, a = ∑ i, ∑ j, (f (a * b i) * (gramMatrix f b)⁻¹ i j) • b j) ∧
      (∀ a c : A,
        ∑ i, ∑ j, f (a * b i) * (gramMatrix f b)⁻¹ i j * f (b j * c) = f (a * c))) ∧
    /- (4) Example 4.4 (`ex:contractions`) -/
    (∀ {A ι : Type*} [CommRing A] [Algebra ℂ A] [Fintype ι] [DecidableEq ι]
      (f : A →ₗ[ℂ] ℂ) (_ : IsFrobenius f) (b : Module.Basis ι ℂ A),
      let d : ι → A := fun i => ∑ j, (gramMatrix f b)⁻¹ i j • b j
      graphEval loopGraph f b = f (euler b d) ∧
      graphEval loopGraph f b = (Module.finrank ℂ A : ℂ) ∧
      graphEval thetaGraph f b = f (euler b d ^ 2) ∧
      (∀ [IsLocalRing A], ¬ Nonempty (A ≃ₐ[ℂ] ℂ) → graphEval thetaGraph f b = 0)) ∧
    /- (5) Lemma 4.5 (`lem:graph`) -/
    (∀ {A ι V H : Type*} [CommRing A] [Algebra ℂ A] [Fintype ι] [DecidableEq ι]
      [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H]
      (f : A →ₗ[ℂ] ℂ) (_ : IsFrobenius f) (b : Module.Basis ι ℂ A)
      (Γ : HalfEdgeGraph V H) (_ : ∀ v : V, 2 ≤ Γ.deg v),
      let d : ι → A := fun i => ∑ j, (gramMatrix f b)⁻¹ i j • b j
      (IsConnectedGraph Γ →
        Fintype.card V ≤ Γ.edgeCount ∧
        graphEval Γ f b = f (euler b d ^ (Γ.edgeCount - Fintype.card V + 1)) ∧
        (∀ [IsLocalRing A], ¬ Nonempty (A ≃ₐ[ℂ] ℂ) →
          (∃ v : V, 2 < Γ.deg v) → graphEval Γ f b = 0)) ∧
      (∀ [Fintype (graphComp Γ)],
        graphEval Γ f b =
          ∏ c : graphComp Γ,
            letI := Classical.propDecidable
            graphEval (Γ.restrictComp c) f b)) ∧
    /- (6) Lemma 6.15 (`lem:orthogonal-basic`) -/
    (∀ {L : Type*} [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L]
      (B : L →ₗ[ℂ] L →ₗ[ℂ] ℂ) (hB : IsQuadForm B),
      (∀ X : Submodule ℂ L,
        orthComp B (orthComp B X) = X ∧
        Module.finrank ℂ X + Module.finrank ℂ (orthComp B X) = Module.finrank ℂ L ∧
        (X ⊓ orthComp B X = ⊥ →
          IsCompl X (orthComp B X) ∧
          (∀ x : X, (∀ y : X, restrictForm B X x y = 0) → x = 0) ∧
          (∀ x : orthComp B X,
            (∀ y : orthComp B X, restrictForm B (orthComp B X) x y = 0) → x = 0))) ∧
      (∀ X : LieIdeal ℂ L,
        (∀ a ∈ X, ∀ x ∈ orthComp B X.toSubmodule, ⁅a, x⁆ = 0) ∧
        (∀ a : L, ∀ x ∈ orthComp B X.toSubmodule, ⁅a, x⁆ ∈ orthComp B X.toSubmodule)) ∧
      ((centerIdeal L).toSubmodule =
        orthComp B (⁅(⊤ : LieIdeal ℂ L), (⊤ : LieIdeal ℂ L)⁆ : LieIdeal ℂ L).toSubmodule) ∧
      (∀ X : LieIdeal ℂ L, X.toSubmodule ⊓ orthComp B X.toSubmodule = ⊥ →
        let Y := orthCompIdeal B hB.2.1 X
        IsCompl X.toSubmodule Y.toSubmodule ∧
        (∀ x ∈ X, ∀ y ∈ Y, ⁅x, y⁆ = 0) ∧
        IsQuadForm (restrictFormIdeal B X) ∧
        IsQuadForm (restrictFormIdeal B Y)) ∧
      (∀ X : LieIdeal ℂ L, X.toSubmodule ≤ orthComp B X.toSubmodule →
        let Y := orthCompIdeal B hB.2.1 X
        let Xsub : LieIdeal ℂ Y := X.comap Y.incl
        (∀ x ∈ X, ∀ y ∈ X, ⁅x, y⁆ = 0) ∧
        X.toSubmodule ≤ Y.toSubmodule ∧
        ∃ Bq : (Y ⧸ Xsub) →ₗ[ℂ] (Y ⧸ Xsub) →ₗ[ℂ] ℂ,
          (∀ x y : Y,
            Bq (LieSubmodule.Quotient.mk x) (LieSubmodule.Quotient.mk y) = B x.val y.val) ∧
          IsQuadForm Bq)) := by
  sorry

end OMA.S_arxiv_2611_06983_c2
