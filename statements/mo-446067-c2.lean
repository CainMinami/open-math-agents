-- corrects: mo-446067
import Mathlib

/-!
# What is a quasi-isomorphism of complexes of vector bundles?

Source: https://mathoverflow.net/questions/446067 (asked by Mattis Bakken on 2023-05-03).
Credit: @pankajarm

## The question, word for word

> Consider a homomorphism $f$ between two complexes of vector bundles over a fixed smooth manifold
> $M$.
> $$\cdots \to V_{i - 1} \xrightarrow{\delta_{i-1}} V_i \xrightarrow{\delta_i} V_{i + 1} \to \cdots$$
> $$\cdots \to W_{i - 1} \xrightarrow{\Delta_{i-1}} W_i \xrightarrow{\Delta_i} W_{i + 1} \to \cdots$$
> When people (e.g. those working in derived algebraic geometry) say that $f$ is a
> quasi-isomorphism, does that simply mean that we have isomorphisms
> $\frac{\ker \delta_i}{\operatorname{im} \delta_{i-1}}|_x \to
> \frac{\ker \Delta_i}{\operatorname{im} \Delta_{i-1}}|_x$ for all $x \in M$?
>
> I'm worried since $\frac{\ker \delta_i}{\operatorname{im} \delta_{i-1}}$ may not form a smooth
> vector bundle.

In a comment the asker repeats the question: "Is being a quasi-isomorphism of complexes of coherent
sheaves equivalent to the pointwise condition in the question?"

## What is stated

`M` is any smooth manifold of any dimension `n` (without boundary; Hausdorff and second countable
are not needed), the bundles are arbitrary smooth real vector bundles of finite rank, not
necessarily trivial, and the complexes are indexed by all integers, with no boundedness assumed.
The maps are smooth maps of total spaces that are linear on the fibres.

`IsQuasiIso f` is the usual meaning, as in the comments of Sasha and Sam Gunningham: `f` is a
quasi-isomorphism of the complexes of sheaves of smooth sections, that is, it induces isomorphisms
on the cohomology sheaves, which is checked on stalks. The stalks are built from germs of smooth
sections.

The displayed condition at a point `x` can be read in two ways, and the answer depends on it.

1. `IsoOnFibreCohomology f`: restrict the complexes to the fibres at `x`, which gives two complexes
   of finite dimensional real vector spaces, and take `ker / im` there. With this reading the
   answer is yes: `f` is a quasi-isomorphism if and only if the condition holds at all `x` and
   in all degrees. That `ker / im` need not be a vector bundle does no harm.
2. `IsoOnSheafFibres f`: take the cohomology sheaf `ker δ_i / im δ_{i-1}` and then its fibre
   `H_x / m_x H_x` at `x`, where `m_x` is the ideal of the functions vanishing at `x`. With this
   reading the answer is no: a quasi-isomorphism satisfies the condition, but the converse
   fails. The last part of `main` states that there is a counterexample on the line, a map between
   two complexes of bundles of rank one in degrees 0 and 1 and of rank zero in all other degrees.

Conventions and scope.
- The cohomology in degree `i + 1` is written as `ker d_{i+1} / im d_i`. As `i` runs over all
  integers, this covers every degree.
- `M` is modelled on `EuclideanSpace ℝ (Fin n)`, and smooth means `C^∞`.
- A vector bundle has one model fibre, as in Mathlib, so its rank is the same on all components.
- Stalks and the ideal `m_x` are written over the ring `smoothNear n x` of the functions that are
  smooth near `x`. This ring acts on germs through its ring of germs at `x`, so the quotient by the
  ideal is the same as over the ring of germs.
- The sheaves are not formed as objects of Mathlib's category of sheaves. The passage from
  cohomology sheaves to their stalks is what the parent statement expresses.
- Not covered: complexes on algebraic varieties, holomorphic bundles, complex vector bundles,
  manifolds with boundary and manifolds of infinite dimension.

## How it is settled

Passing to the mapping cone, one compares exactness of a complex of bundles on germs at `x` with
exactness on the fibres at `x`.
- Fibres to germs: choose constant linear maps `s`, `t` with `a s + t b = id` at `x`, in local
  frames, for consecutive differentials `a`, `b`. Near `x` the map `Q = a s + t b` is invertible and
  preserves `ker b`, so a closed section `c` equals `a (s (Q⁻¹ c))`.
- Germs to fibres: with local coordinates `t_1, ..., t_n` centred at `x` one shows by induction on `k`
  that the complex is exact on sections over `t_1 = ... = t_k = 0`. If `D c` vanishes where
  `t_1, ..., t_{k+1}` do, then `D c = t_{k+1} v` there by Hadamard's lemma, `D v = 0` by density, so
  `v = D w`, and `c - t_{k+1} w` is closed. For `k = n` this is exactness on the fibre. No
  boundedness is needed, because the dimension of `M` is finite.
- The counterexample is Sasha's: the map `(t, 1)` from `O → O`, multiplication by `t^2`, to
  `O → O`, multiplication by `t`, here with smooth functions on the line. At `t = 0` the map on
  `H^0` of the fibres is zero, so this map does not satisfy the condition in reading 1.

## Earlier work

- The parent `statements/mo-446067.lean` states that a map of complexes of sheaves of abelian groups
  on any topological space is a quasi-isomorphism if and only if it induces isomorphisms on all
  stalks of the homology sheaves. It has no manifold, no vector bundle and no fibre, and its
  docstring says that stalks are not vector bundle fibres, so the pointwise condition of the
  question is not treated. Review issue 186347, opened by CydeWeys, objects that the parent is a
  textbook definition. In that issue jswiergo (2026-12-07) and tox5tox5 (2026-12-14) confirm
  that the statement is standard and was already given on the question page.
- The question page has no answer, but its comments of 2023-05-03 settle part of it. Sasha says that
  a quasi-isomorphism is meant on the level of sheaves, and answers the asker's second question with
  no, giving the example `(t, 1)` on the affine line used here. Sam Gunningham says that
  a quasi-isomorphism means one of the sheaves of sections, that this can be checked on stalks, and
  that isomorphisms on the fibres at `x` of the homology sheaves do not suffice. Gabriel
  remarks that care is needed because vector bundles do not form an abelian category. So the
  answer no in reading 2 is theirs.
- sassmama27 (issue 186347, 2026-12-04) gives the complex `O → O`, multiplication by `x` on the line,
  whose `H^0` is zero on the stalk at 0 but not on the fibre. So the two cohomologies of one
  complex differ, although by `main` the two conditions on a map `f` are equivalent.
- The equivalence in reading 1 is not on the question page. It rests on standard facts
  (Hadamard's lemma and the Koszul argument), and we do not claim that it is new as mathematics. What we
  add is the statement for general smooth bundles and unbounded complexes and the Lean proof.
-/

namespace OMA.S_mo_446067_c2

open scoped Manifold ContDiff Topology Bundle
open Bundle

universe u v

/-- A smooth real vector bundle of finite rank over the smooth manifold `M` of dimension `n`, in
Mathlib's sense: `F` is the model fibre, `E x` is the fibre at `x`, and the changes of
trivialization are smooth. Nothing is assumed to be trivial. -/
structure SmoothBundle (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] where
  /-- the model fibre -/
  F : Type v
  [normedF : NormedAddCommGroup F]
  [spaceF : NormedSpace ℝ F]
  [finiteF : FiniteDimensional ℝ F]
  /-- the fibre at a point -/
  E : M → Type v
  [groupE : ∀ x, AddCommGroup (E x)]
  [moduleE : ∀ x, Module ℝ (E x)]
  [topE : ∀ x, TopologicalSpace (E x)]
  [topTotal : TopologicalSpace (TotalSpace F E)]
  [fiberBundle : FiberBundle F E]
  [vectorBundle : VectorBundle ℝ F E]
  [smoothBundle : ContMDiffVectorBundle ∞ F E (𝓡 n)]

section Defs

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

instance (V : SmoothBundle.{u, v} n M) : NormedAddCommGroup V.F := V.normedF
instance (V : SmoothBundle.{u, v} n M) : NormedSpace ℝ V.F := V.spaceF
instance (V : SmoothBundle.{u, v} n M) : FiniteDimensional ℝ V.F := V.finiteF
instance (V : SmoothBundle.{u, v} n M) (x : M) : AddCommGroup (V.E x) := V.groupE x
instance (V : SmoothBundle.{u, v} n M) (x : M) : Module ℝ (V.E x) := V.moduleE x
instance (V : SmoothBundle.{u, v} n M) (x : M) : TopologicalSpace (V.E x) := V.topE x
instance (V : SmoothBundle.{u, v} n M) : TopologicalSpace (TotalSpace V.F V.E) := V.topTotal
instance (V : SmoothBundle.{u, v} n M) : FiberBundle V.F V.E := V.fiberBundle
instance (V : SmoothBundle.{u, v} n M) : VectorBundle ℝ V.F V.E := V.vectorBundle
instance (V : SmoothBundle.{u, v} n M) : ContMDiffVectorBundle ∞ V.F V.E (𝓡 n) :=
  V.smoothBundle

/-- A homomorphism of smooth vector bundles over `M`: a linear map on every fibre such that the
resulting map of total spaces is smooth. -/
structure BundleHom (V W : SmoothBundle.{u, v} n M) where
  /-- the linear map on the fibre at `x` -/
  app : ∀ x, V.E x →ₗ[ℝ] W.E x
  /-- smoothness of the map of total spaces -/
  smooth : ContMDiff ((𝓡 n).prod 𝓘(ℝ, V.F)) ((𝓡 n).prod 𝓘(ℝ, W.F)) ∞
    (fun p : TotalSpace V.F V.E ↦ (⟨p.1, app p.1 p.2⟩ : TotalSpace W.F W.E))

variable (n M) in
/-- A complex of smooth vector bundles over `M`, indexed by all integers. No boundedness is
assumed. -/
structure BundleComplex where
  /-- the bundle in degree `i` -/
  X : ℤ → SmoothBundle.{u, v} n M
  /-- the differential from degree `i` to degree `i + 1` -/
  d : ∀ i, BundleHom (X i) (X (i + 1))
  /-- two consecutive differentials compose to zero -/
  d_d : ∀ i x (v : (X i).E x), (d (i + 1)).app x ((d i).app x v) = 0

/-- A homomorphism of complexes of smooth vector bundles. -/
structure ComplexHom (V W : BundleComplex.{u, v} n M) where
  /-- the bundle map in degree `i` -/
  f : ∀ i, BundleHom (V.X i) (W.X i)
  /-- compatibility with the differentials -/
  comm : ∀ i x (v : (V.X i).E x),
    (f (i + 1)).app x ((V.d i).app x v) = (W.d i).app x ((f i).app x v)

end Defs

section Algebra

variable {R : Type*} [CommRing R]
  {A B C A' B' C' : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
  [Module R A] [Module R B] [Module R C] [Module R A'] [Module R B'] [Module R C']

/-- The cohomology `ker e / im d` at `B` of `A --d--> B --e--> C`. -/
abbrev Coh (d : A →ₗ[R] B) (e : B →ₗ[R] C) : Type _ :=
  LinearMap.ker e ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker e)

/-- The map `ker e / im d → ker e' / im d'` induced by a commutative ladder `a, b, c`. -/
def cohMap {d : A →ₗ[R] B} {e : B →ₗ[R] C} {d' : A' →ₗ[R] B'} {e' : B' →ₗ[R] C'}
    (a : A →ₗ[R] A') (b : B →ₗ[R] B') (c : C →ₗ[R] C')
    (h : ∀ v, b (d v) = d' (a v)) (h' : ∀ v, c (e v) = e' (b v)) :
    Coh d e →ₗ[R] Coh d' e' :=
  Submodule.mapQ _ _
    (b.restrict (p := LinearMap.ker e) (q := LinearMap.ker e') (fun v hv ↦ by
      rw [LinearMap.mem_ker] at hv ⊢
      rw [← h', hv, map_zero]))
    (by
      rintro ⟨v, hv⟩ ⟨y, hy⟩
      exact ⟨a y, by rw [← h]; exact congrArg b hy⟩)

/-- The map `P / J P → Q / J Q` induced by an `R`-linear map `P → Q` and an ideal `J` of `R`. -/
def modIdealMap {P Q : Type*} [AddCommGroup P] [AddCommGroup Q] [Module R P] [Module R Q]
    (J : Ideal R) (g : P →ₗ[R] Q) :
    (P ⧸ (J • ⊤ : Submodule R P)) →ₗ[R] (Q ⧸ (J • ⊤ : Submodule R Q)) :=
  Submodule.mapQ _ _ g (Submodule.smul_top_le_comap_smul_top J g)

end Algebra

section Stalks

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

variable (n) in
/-- The ring of real functions on `M` that are smooth on some neighbourhood of `x`. Two such
functions with the same germ at `x` act in the same way on all the stalks below. -/
def smoothNear (x : M) : Subring (M → ℝ) where
  carrier := {g | ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ g y}
  mul_mem' := fun ha hb ↦ by
    filter_upwards [ha, hb] with y h h' using h.mul h'
  one_mem' := Filter.Eventually.of_forall fun _ ↦ contMDiffAt_const
  add_mem' := fun ha hb ↦ by
    filter_upwards [ha, hb] with y h h' using h.add h'
  zero_mem' := Filter.Eventually.of_forall fun _ ↦ contMDiffAt_const
  neg_mem' := fun ha ↦ by
    filter_upwards [ha] with y h using h.neg

variable (n) in
/-- The ideal of the functions that vanish at `x`. -/
def vanishingAt (x : M) : Ideal (smoothNear n x) where
  carrier := {g | g.1 x = 0}
  add_mem' := fun {a b} ha hb ↦ by
    change a.1 x + b.1 x = 0
    rw [show a.1 x = 0 from ha, show b.1 x = 0 from hb, add_zero]
  zero_mem' := rfl
  smul_mem' := fun c a ha ↦ by
    change c.1 x * a.1 x = 0
    rw [show a.1 x = 0 from ha, mul_zero]

/-- The sections of `V` that are smooth on some neighbourhood of `x`. -/
def sectionsNear (V : SmoothBundle.{u, v} n M) (x : M) :
    Submodule (smoothNear n x) (∀ y, V.E y) where
  carrier := {s | ∀ᶠ y in 𝓝 x,
    ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V.F)) ∞ (fun z ↦ TotalSpace.mk' V.F z (s z)) y}
  add_mem' := fun ha hb ↦ by
    filter_upwards [ha, hb] with y h h' using h.add_section h'
  zero_mem' := Filter.Eventually.of_forall fun y ↦ contMDiffAt_zeroSection ℝ V.E
  smul_mem' := fun c a ha ↦ by
    filter_upwards [c.2, ha] with y h h' using h.smul_section h'

/-- The sections that vanish on some neighbourhood of `x`, that is, those with germ zero. -/
def zeroNear (V : SmoothBundle.{u, v} n M) (x : M) :
    Submodule (smoothNear n x) (sectionsNear V x) where
  carrier := {s | ∀ᶠ y in 𝓝 x, s.1 y = 0}
  add_mem' := fun {a b} ha hb ↦ by
    filter_upwards [ha, hb] with y h h'
    change a.1 y + b.1 y = 0
    rw [h, h', add_zero]
  zero_mem' := Filter.Eventually.of_forall fun y ↦ rfl
  smul_mem' := fun c a ha ↦ by
    filter_upwards [ha] with y h
    change c.1 y • a.1 y = 0
    rw [h, smul_zero]

/-- The stalk at `x` of the sheaf of smooth sections of `V`: germs at `x` of smooth sections. -/
abbrev Stalk (V : SmoothBundle.{u, v} n M) (x : M) : Type _ :=
  sectionsNear V x ⧸ zeroNear V x

/-- A bundle map acts on the sections that are smooth near `x`. -/
def BundleHom.onSections {V W : SmoothBundle.{u, v} n M} (φ : BundleHom V W) (x : M) :
    sectionsNear V x →ₗ[smoothNear n x] sectionsNear W x where
  toFun s := ⟨fun y ↦ φ.app y (s.1 y), by
    have hs := s.2
    filter_upwards [hs] with y h
    exact (φ.smooth.contMDiffAt (x := ⟨y, s.1 y⟩)).comp y h⟩
  map_add' s t := Subtype.ext (funext fun y ↦ map_add (φ.app y) (s.1 y) (t.1 y))
  map_smul' c s := Subtype.ext (funext fun y ↦ map_smul (φ.app y) (c.1 y) (s.1 y))

/-- The map on stalks induced by a bundle map. -/
def BundleHom.onStalk {V W : SmoothBundle.{u, v} n M} (φ : BundleHom V W) (x : M) :
    Stalk V x →ₗ[smoothNear n x] Stalk W x :=
  Submodule.mapQ _ _ (φ.onSections x) (fun s hs ↦ by
    have hs' : ∀ᶠ y in 𝓝 x, s.1 y = 0 := hs
    change ∀ᶠ y in 𝓝 x, φ.app y (s.1 y) = 0
    filter_upwards [hs'] with y h
    rw [h, map_zero])

end Stalks

section Conditions

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {V W : BundleComplex.{u, v} n M}

/-- The map induced by `f` on the stalks at `x` of the cohomology sheaves in degree `i + 1`:
`(ker δ_{i+1} / im δ_i)_x → (ker Δ_{i+1} / im Δ_i)_x`, computed with germs of smooth sections. -/
def stalkCohMap (f : ComplexHom V W) (i : ℤ) (x : M) :
    Coh ((V.d i).onStalk x) ((V.d (i + 1)).onStalk x) →ₗ[smoothNear n x]
      Coh ((W.d i).onStalk x) ((W.d (i + 1)).onStalk x) :=
  cohMap ((f.f i).onStalk x) ((f.f (i + 1)).onStalk x) ((f.f (i + 1 + 1)).onStalk x)
    (fun v ↦ by
      obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      exact congrArg (Submodule.Quotient.mk (p := zeroNear _ x))
        (Subtype.ext (funext fun y ↦ f.comm i y (s.1 y))))
    (fun v ↦ by
      obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      exact congrArg (Submodule.Quotient.mk (p := zeroNear _ x))
        (Subtype.ext (funext fun y ↦ f.comm (i + 1) y (s.1 y))))

/-- The map induced by `f` on the cohomology in degree `i + 1` of the complexes of fibres at `x`:
`ker δ_{i+1}(x) / im δ_i(x) → ker Δ_{i+1}(x) / im Δ_i(x)`, real vector spaces. -/
def fibreCohMap (f : ComplexHom V W) (i : ℤ) (x : M) :
    Coh ((V.d i).app x) ((V.d (i + 1)).app x) →ₗ[ℝ]
      Coh ((W.d i).app x) ((W.d (i + 1)).app x) :=
  cohMap ((f.f i).app x) ((f.f (i + 1)).app x) ((f.f (i + 1 + 1)).app x)
    (f.comm i x) (f.comm (i + 1) x)

/-- `f` is a quasi-isomorphism of the complexes of sheaves of smooth sections: it induces an
isomorphism on every stalk of every cohomology sheaf. (Every integer is `i + 1` for one `i`.) -/
def IsQuasiIso (f : ComplexHom V W) : Prop :=
  ∀ (i : ℤ) (x : M), Function.Bijective (stalkCohMap f i x)

/-- First reading of the condition in the question: `f` induces isomorphisms on the cohomology of
the complexes of fibres at every point. -/
def IsoOnFibreCohomology (f : ComplexHom V W) : Prop :=
  ∀ (i : ℤ) (x : M), Function.Bijective (fibreCohMap f i x)

/-- Second reading of the condition in the question: `f` induces isomorphisms on the fibres at
every point of the cohomology sheaves, the fibre at `x` of a sheaf of modules `H` over the smooth
functions being `H_x / m_x H_x`, where `m_x` is the ideal of functions vanishing at `x`. -/
def IsoOnSheafFibres (f : ComplexHom V W) : Prop :=
  ∀ (i : ℤ) (x : M), Function.Bijective (modIdealMap (vanishingAt n x) (stalkCohMap f i x))

end Conditions

theorem main :
    (∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
        [IsManifold (𝓡 n) ∞ M] (V W : BundleComplex.{u, v} n M) (f : ComplexHom V W),
      (IsQuasiIso f ↔ IsoOnFibreCohomology f) ∧ (IsQuasiIso f → IsoOnSheafFibres f)) ∧
    ∃ (V W : BundleComplex.{0, 0} 1 (EuclideanSpace ℝ (Fin 1))) (f : ComplexHom V W),
      (∀ i, Module.finrank ℝ (V.X i).F = if i = 0 ∨ i = 1 then 1 else 0) ∧
      (∀ i, Module.finrank ℝ (W.X i).F = if i = 0 ∨ i = 1 then 1 else 0) ∧
      IsoOnSheafFibres f ∧ ¬ IsQuasiIso f := by
  sorry

end OMA.S_mo_446067_c2
