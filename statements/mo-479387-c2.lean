-- corrects: mo-479387
import Mathlib

/-!
Descent of classifying stack, https://mathoverflow.net/questions/479387
Credit: @Harry-Jing

What the source asks. Over `Spec ℝ` there are two gerbes banded by `μ_2`, because
`H²(Spec ℝ, μ_2)` is the `2`-torsion `ℤ/2` of the Brauer group of `ℝ`. One is the classifying stack
`𝐁μ_2`. What does the other one, `𝒳`, look like, and is the guess
`𝒳 ≅ 𝐁μ_2 × [Spec ℂ[x]/(x²+1) / μ_2]` (with `ζ · x = ζ x`) correct?

Two readings of the guess. The last formula of the question has `ℂ[x]/(x²+1)`, as quoted above. A few
lines earlier the question considers the quotient `[Spec ℝ[x]/(x²+1) / μ_2]` over `Spec ℝ`, and
`ℂ[x]/(x²+1)` appears there as its base change to `ℂ`. So the guess can be read literally, with `ℂ[x]`
(`proposedC` below), or with `ℝ[x]` as the second factor (`proposed` below). Both readings are
treated, and the answer is no for both, for different reasons.

What this edition states (the question itself, with its answer).
1. The nontrivial gerbe is the quotient stack `[Spec ℂ / (ℤ/4)]`, where the constant group `ℤ/4`
   acts on `Spec ℂ` through its quotient `ℤ/2`, by complex conjugation. This stack is a gerbe over
   `Spec ℝ` banded by `μ_2`, it has an object over `Spec ℂ` and none over `Spec ℝ`, and there is no
   morphism of stacks over `Spec ℝ`, in particular no equivalence, from `𝐁μ_2` to it.
2. The guess with `ℂ[x]`, as written, is not correct: that stack is not a gerbe over `Spec ℝ` at all
   (it has two objects over `Spec ℂ` which are not locally isomorphic), and it is not equivalent over
   `Spec ℝ` to `[Spec ℂ / (ℤ/4)]`.
3. The guess with `ℝ[x]` is not correct either: that product is equivalent over `Spec ℝ` to the
   trivial gerbe `𝐁μ_2`, and there is no morphism over `Spec ℝ` from it to `[Spec ℂ / (ℤ/4)]`.

Whose result. The page has no answer; a comment there suggests a group of order four acting
through its square. The statement and the proof here are worked out from that hint, with the constant
group `ℤ/4`. (Remark, not part of the theorem: with the group scheme `μ_4` in its place the quotient has
an object over `Spec ℝ`, the torsor `y⁴ = -1` with `x = y²`, so that quotient is again trivial.)

What the earlier statement got wrong. It was a finite computation with labels in `ZMod 4`, without
schemes, stacks, torsors, gerbes or a topology.

What is not covered. That there are exactly two `μ_2`-gerbes over `Spec ℝ` up to equivalence, that is
`H²(Spec ℝ, μ_2) ≅ ℤ/2`, is a fact which the question itself recalls; it is not proved again here.

Conventions. Everything lives on the big étale site of schemes over `Spec ℝ`, and products are over
`Spec ℝ`. For the group schemes in question étale and fppf torsors agree, and the source itself
identifies the étale and the fppf `H²`. Stacks are categories over this site (Mathlib's
`BasedCategory`). The object `[X/G]` is the usual category of `G`-torsors `P → T` with a
`G`-equivariant map `P → X`. Group schemes and the schemes `Spec ℝ[x]/(x²+1)` and `Spec ℂ[x]/(x²+1)`
are given by their functors of points on schemes over `Spec ℝ`, and torsors are sheaves. The
definition of a gerbe includes the full stack condition (gluing of morphisms and of objects).
-/

namespace OMA.S_mo_479387_c2

open CategoryTheory AlgebraicGeometry Opposite

universe v u

section General

variable {C : Type u} [Category.{v} C]

/-- An action of a presheaf of (commutative) groups `G` on a presheaf of sets `X`. -/
structure GrpAction (G : Cᵒᵖ ⥤ CommGrpCat.{v}) (X : Cᵒᵖ ⥤ Type v) where
  /-- the action of sections over `U` -/
  act : ∀ {U : Cᵒᵖ}, G.obj U → X.obj U → X.obj U
  one_act : ∀ {U : Cᵒᵖ} (x : X.obj U), act 1 x = x
  mul_act : ∀ {U : Cᵒᵖ} (g h : G.obj U) (x : X.obj U), act (g * h) x = act g (act h x)
  map_act : ∀ {U V : Cᵒᵖ} (r : U ⟶ V) (g : G.obj U) (x : X.obj U),
    X.map r (act g x) = act (G.map r g) (X.map r x)

/-- An object of the quotient stack `[X/G]` for the topology `J`: a base `T`, a `G`-torsor
`P → T` (a sheaf `P` with a `G`-action and an invariant map `π` to `T` such that `G` acts simply
transitively on the fibres of `π` and `π` has sections locally on `T`), and a
`G`-equivariant map `f : P → X`. -/
structure QuotObj (J : GrothendieckTopology C) {G : Cᵒᵖ ⥤ CommGrpCat.{v}} {X : Cᵒᵖ ⥤ Type v}
    (a : GrpAction G X) where
  /-- the base `T` -/
  base : C
  /-- the total space of the torsor -/
  P : Cᵒᵖ ⥤ Type v
  isSheaf : Presieve.IsSheaf J P
  /-- the action of `G` on the torsor -/
  action : GrpAction G P
  /-- the structure map `P → T`, on `U`-valued points -/
  π : ∀ {U : Cᵒᵖ}, P.obj U → (U.unop ⟶ base)
  π_map : ∀ {U V : Cᵒᵖ} (r : U ⟶ V) (p : P.obj U), π (P.map r p) = r.unop ≫ π p
  π_act : ∀ {U : Cᵒᵖ} (g : G.obj U) (p : P.obj U), π (action.act g p) = π p
  simply_transitive : ∀ {U : Cᵒᵖ} (p q : P.obj U), π p = π q → ∃! g : G.obj U, action.act g p = q
  locally_nonempty : ∃ S ∈ J base, ∀ ⦃V : C⦄ (v : V ⟶ base), S v → ∃ p : P.obj (op V), π p = v
  /-- the equivariant map `P → X` -/
  f : P ⟶ X
  f_act : ∀ {U : Cᵒᵖ} (g : G.obj U) (p : P.obj U),
    f.app U (action.act g p) = a.act g (f.app U p)

variable {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ CommGrpCat.{v}} {X : Cᵒᵖ ⥤ Type v}
  {a : GrpAction G X}

/-- A morphism of `[X/G]`: a map of bases together with an equivariant map of torsors above it
which is compatible with the maps to `X`. -/
structure QuotHom (x y : QuotObj J a) where
  /-- the map of bases -/
  base : x.base ⟶ y.base
  /-- the map of torsors -/
  map : x.P ⟶ y.P
  map_π : ∀ {U : Cᵒᵖ} (p : x.P.obj U), y.π (map.app U p) = x.π p ≫ base
  map_act : ∀ {U : Cᵒᵖ} (g : G.obj U) (p : x.P.obj U),
    map.app U (x.action.act g p) = y.action.act g (map.app U p)
  map_f : map ≫ y.f = x.f

/-- The category of all objects of `[X/G]`, over all bases. -/
instance : Category (QuotObj J a) where
  Hom := QuotHom
  id x := ⟨𝟙 _, 𝟙 _, by simp, by simp, by simp⟩
  comp φ ψ := ⟨φ.base ≫ ψ.base, φ.map ≫ ψ.map, by simp [φ.map_π, ψ.map_π],
    by simp [φ.map_act, ψ.map_act], by simp [φ.map_f, ψ.map_f]⟩
  id_comp φ := (QuotHom.mk.injEq ..).mpr ⟨Category.id_comp _, Category.id_comp _⟩
  comp_id φ := (QuotHom.mk.injEq ..).mpr ⟨Category.comp_id _, Category.comp_id _⟩
  assoc φ ψ χ := (QuotHom.mk.injEq ..).mpr ⟨Category.assoc _ _ _, Category.assoc _ _ _⟩

/-- The quotient stack `[X/G]`, as a category over `C`. -/
def quotStack (J : GrothendieckTopology C) {G : Cᵒᵖ ⥤ CommGrpCat.{v}} {X : Cᵒᵖ ⥤ Type v}
    (a : GrpAction G X) : BasedCategory C :=
  .ofFunctor (𝒳 := QuotObj J a)
    { obj := fun x => x.base
      map := fun φ => QuotHom.base φ
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }

/-- The fibre product `𝒳 ×_C 𝒴` of two categories over `C` (pairs of objects with an isomorphism of
their bases), again over `C`. For stacks over `Spec ℝ` this is the product over `Spec ℝ`. -/
def prodStack (𝒳 𝒴 : BasedCategory C) : BasedCategory C :=
  .ofFunctor (Limits.CategoricalPullback.π₁ 𝒳.p 𝒴.p ⋙ 𝒳.p)

/-- `𝒳` is a stack in groupoids on `(C, J)`: it is fibred in groupoids, morphisms glue, and
objects glue (every descent datum is effective). -/
structure IsStackInGroupoids (J : GrothendieckTopology C) (𝒳 : BasedCategory C) : Prop where
  fibered : 𝒳.p.IsFibered
  cartesian : ∀ {x y : 𝒳.obj} (φ : x ⟶ y), 𝒳.p.IsStronglyCartesian (𝒳.p.map φ) φ
  hom_glue : ∀ (x y : 𝒳.obj) (r : 𝒳.p.obj x ⟶ 𝒳.p.obj y), ∀ S ∈ J (𝒳.p.obj x),
    ∀ φ : (z : 𝒳.obj) → (c : z ⟶ x) → S (𝒳.p.map c) → (z ⟶ y),
      (∀ z c h, 𝒳.p.map (φ z c h) = 𝒳.p.map c ≫ r) →
      (∀ z z' (d : z' ⟶ z) (c : z ⟶ x) h h', φ z' (d ≫ c) h' = d ≫ φ z c h) →
      ∃! ψ : x ⟶ y, 𝒳.p.map ψ = r ∧ ∀ z c h, c ≫ ψ = φ z c h
  obj_glue : ∀ (T : C), ∀ S ∈ J T, ∀ (F : S.arrows.category ⥤ 𝒳.obj)
    (e : F ⋙ 𝒳.p ≅ S.arrows.diagram),
      ∃ (x : 𝒳.obj) (ε : 𝒳.p.obj x ≅ T) (α : ∀ s, F.obj s ⟶ x),
        (∀ s s' (m : s ⟶ s'), F.map m ≫ α s' = α s) ∧
        ∀ s, 𝒳.p.map (α s) ≫ ε.hom = e.hom.app s ≫ s.obj.hom

/-- `𝒳` is a gerbe on `(C, J)`: a stack in groupoids which locally has objects and in which any two
objects over the same base are locally isomorphic (`z` is a common restriction of `x` and `y`). -/
structure IsGerbe (J : GrothendieckTopology C) (𝒳 : BasedCategory C) : Prop
    extends IsStackInGroupoids J 𝒳 where
  locally_nonempty : ∀ T : C, ∃ S ∈ J T, ∀ ⦃V : C⦄ (v : V ⟶ T), S v → Nonempty (𝒳.p.Fiber V)
  locally_connected : ∀ (T : C) (x y : 𝒳.p.Fiber T), ∃ S ∈ J T, ∀ ⦃V : C⦄ (v : V ⟶ T), S v →
    ∃ (z : 𝒳.obj) (φ : z ⟶ x.1) (ψ : z ⟶ y.1), 𝒳.p.IsHomLift v φ ∧ 𝒳.p.IsHomLift v ψ

/-- An `A`-banding: for every object `x` over `T` an isomorphism of `A(T)` with the group of
automorphisms of `x` over the identity of `T`, natural in `x`. -/
structure Banding (𝒳 : BasedCategory C) (A : Cᵒᵖ ⥤ CommGrpCat.{v}) where
  /-- the isomorphism at `x` -/
  iso : ∀ x : 𝒳.obj, A.obj (op (𝒳.p.obj x)) ≃* (𝒳.p.mapAut x).ker
  natural : ∀ {x y : 𝒳.obj} (φ : x ⟶ y) (t : A.obj (op (𝒳.p.obj y))),
    (iso x (A.map (𝒳.p.map φ).op t)).1.hom ≫ φ = φ ≫ (iso y t).1.hom

end General

section Real

/-- The scheme `Spec ℝ`. -/
noncomputable abbrev SpecR : Scheme.{0} := Spec (.of ℝ)

/-- `Spec ℝ` as a scheme over itself. -/
noncomputable def baseR : Over SpecR := Over.mk (𝟙 SpecR)

/-- `Spec ℂ` as a scheme over `Spec ℝ`. -/
noncomputable def baseC : Over SpecR :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)))

/-- The (big) étale topology on schemes over `Spec ℝ`. -/
noncomputable def etR : GrothendieckTopology (Over SpecR) := Scheme.etaleTopology.over SpecR

/-- The ring of global functions of a scheme over `Spec ℝ`. -/
noncomputable def fn : (Over SpecR)ᵒᵖ ⥤ CommRingCat.{0} := (Over.forget SpecR).op ⋙ Scheme.Γ

/-- The group scheme `μ_n` over `Spec ℝ`, through its points: `μ_n(U)` is the group of `n`-th
roots of `1` in the ring of functions of `U`. -/
noncomputable def mu (n : ℕ) : (Over SpecR)ᵒᵖ ⥤ CommGrpCat.{0} where
  obj U := .of (rootsOfUnity n (fn.obj U))
  map r := CommGrpCat.ofHom (restrictRootsOfUnity (fn.map r).hom n)
  map_id U := by ext x; simp
  map_comp r s := by ext x; simp

/-- The points of `Spec ℝ[x]/(x²+1) = Spec ℂ` over `Spec ℝ`: a map from `U` is a root of
`x²+1` in the ring of functions of `U`. -/
noncomputable def rootsNegOne : (Over SpecR)ᵒᵖ ⥤ Type where
  obj U := {z : fn.obj U // z ^ 2 + 1 = 0}
  map r := ↾fun z => ⟨fn.map r z.1, by
    have h := congrArg (fn.map r).hom z.2
    rw [map_add, map_pow, map_one, map_zero] at h
    exact h⟩
  map_id U := by ext x; simp
  map_comp r s := by ext x; simp

/-- The one-point presheaf, that is `Spec ℝ` as a scheme over `Spec ℝ`. -/
noncomputable def pt : (Over SpecR)ᵒᵖ ⥤ Type := (Functor.const _).obj PUnit

/-- The points of the constant group scheme `ℤ/4` with values in a ring `A`: a map
from `Spec A` to the disjoint union of four points indexed by `ℤ/4` is a decomposition of `Spec A`
into four open and closed pieces, that is a family of orthogonal idempotents `e i` with sum `1`
(`e i` is the function equal to `1` exactly where the element of `ℤ/4` is `i`). -/
structure ConstZ4 (A : Type) [CommRing A] where
  /-- the idempotents -/
  e : ZMod 4 → A
  orth : ∀ i j, i ≠ j → e i * e j = 0
  sum : ∑ i, e i = 1

/-- The group law of `ℤ/4` on points: on the piece where the two elements are `i` and `k - i`, the
sum is `k`. -/
instance (A : Type) [CommRing A] : CommGroup (ConstZ4 A) where
  mul e f := ⟨fun k => ∑ i, e.e i * f.e (k - i), by
    intro k l hkl
    rw [Finset.sum_mul_sum]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      have := f.orth (k - i) (l - i) (fun h => hkl (sub_left_injective h))
      linear_combination (e.e i * e.e i) * this
    · linear_combination (f.e (k - i) * f.e (l - j)) * e.orth i j hij, by
    rw [Finset.sum_comm]
    have h : ∀ i, ∑ k, e.e i * f.e (k - i) = e.e i := fun i => by
      rw [← Finset.mul_sum, Fintype.sum_equiv (Equiv.subRight i) (fun k => f.e (k - i)) f.e
        (fun _ => rfl), f.sum, mul_one]
    simp only [h, e.sum]⟩
  one := ⟨fun i => if i = 0 then 1 else 0, by
    intro i j hij
    by_cases hi : i = 0
    · have : j ≠ 0 := fun h => hij (hi.trans h.symm)
      simp [this]
    · simp [hi], by simp⟩
  inv e := ⟨fun i => e.e (-i), fun i j hij => e.orth _ _ (fun h => hij (neg_injective h)), by
    exact (Fintype.sum_equiv (Equiv.neg (ZMod 4)) (fun i => e.e (-i)) e.e (fun _ => rfl)).trans e.sum⟩
  mul_assoc e f g := by
    refine (ConstZ4.mk.injEq ..).mpr (funext fun k => ?_)
    change ∑ j, (∑ i, e.e i * f.e (j - i)) * g.e (k - j) =
      ∑ i, e.e i * ∑ j, f.e j * g.e (k - i - j)
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun j => ?_
    simp [mul_assoc]
  one_mul e := by
    refine (ConstZ4.mk.injEq ..).mpr (funext fun k => ?_)
    change ∑ i, (if i = 0 then (1 : A) else 0) * e.e (k - i) = e.e k
    simp
  mul_one e := by
    refine (ConstZ4.mk.injEq ..).mpr (funext fun k => ?_)
    change ∑ i, e.e i * (if k - i = 0 then (1 : A) else 0) = e.e k
    simp [sub_eq_zero]
  inv_mul_cancel e := by
    refine (ConstZ4.mk.injEq ..).mpr (funext fun k => ?_)
    change ∑ i, e.e (-i) * e.e (k - i) = if k = 0 then 1 else 0
    by_cases hk : k = 0
    · subst hk
      have h : ∀ i, e.e i * e.e i = e.e i := fun i => by
        conv_rhs => rw [← mul_one (e.e i), ← e.sum, Finset.mul_sum]
        rw [Finset.sum_eq_single i (fun j _ hj => e.orth i j hj.symm) (by simp)]
      simp only [zero_sub, h, if_true]
      exact (Fintype.sum_equiv (Equiv.neg (ZMod 4)) (fun i => e.e (-i)) e.e (fun _ => rfl)).trans e.sum
    · rw [if_neg hk]
      exact Finset.sum_eq_zero fun i _ => e.orth _ _ (fun h => hk (by linear_combination -h))
  mul_comm e f := by
    refine (ConstZ4.mk.injEq ..).mpr (funext fun k => ?_)
    rw [← (Equiv.subLeft k).sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]

/-- The constant group scheme `ℤ/4` over `Spec ℝ`, through its points. -/
noncomputable def constZ4 : (Over SpecR)ᵒᵖ ⥤ CommGrpCat.{0} where
  obj U := .of (ConstZ4 (fn.obj U))
  map r := CommGrpCat.ofHom
    { toFun := fun e => ⟨fun i => fn.map r (e.e i),
        fun i j h => by rw [← map_mul, e.orth i j h, map_zero], by rw [← map_sum, e.sum, map_one]⟩
      map_one' := by
        refine (ConstZ4.mk.injEq ..).mpr (funext fun i => ?_)
        change fn.map r (if i = 0 then 1 else 0) = if i = 0 then 1 else 0
        split_ifs <;> simp
      map_mul' := fun e f => by
        refine (ConstZ4.mk.injEq ..).mpr (funext fun i => ?_)
        change fn.map r (∑ j, e.e j * f.e (i - j)) = ∑ j, fn.map r (e.e j) * fn.map r (f.e (i - j))
        simp }
  map_id U := by ext x; exact (ConstZ4.mk.injEq ..).mpr (funext fun i => by simp)
  map_comp r s := by ext x; exact (ConstZ4.mk.injEq ..).mpr (funext fun i => by simp; rfl)

/-- The sign character of `ℤ/4` on points: the function `(-1)^i` on the piece with index `i`. -/
def signZ4 {A : Type} [CommRing A] : ConstZ4 A →* A where
  toFun e := e.e 0 - e.e 1 + e.e 2 - e.e 3
  map_one' := by
    change (if (0 : ZMod 4) = 0 then (1 : A) else 0) - (if (1 : ZMod 4) = 0 then (1 : A) else 0) +
      (if (2 : ZMod 4) = 0 then (1 : A) else 0) - (if (3 : ZMod 4) = 0 then (1 : A) else 0) = 1
    rw [if_pos rfl, if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    ring
  map_mul' e f := by
    have h : ∀ k, (e * f).e k = e.e 0 * f.e (k - 0) + e.e 1 * f.e (k - 1) + e.e 2 * f.e (k - 2) +
        e.e 3 * f.e (k - 3) := fun k => Fin.sum_univ_four (fun i : ZMod 4 => e.e i * f.e (k - i))
    rw [h, h, h, h, show (0 : ZMod 4) - 0 = 0 by decide, show (0 : ZMod 4) - 1 = 3 by decide,
      show (0 : ZMod 4) - 2 = 2 by decide, show (0 : ZMod 4) - 3 = 1 by decide,
      show (1 : ZMod 4) - 0 = 1 by decide, show (1 : ZMod 4) - 1 = 0 by decide,
      show (1 : ZMod 4) - 2 = 3 by decide, show (1 : ZMod 4) - 3 = 2 by decide,
      show (2 : ZMod 4) - 0 = 2 by decide, show (2 : ZMod 4) - 1 = 1 by decide,
      show (2 : ZMod 4) - 2 = 0 by decide, show (2 : ZMod 4) - 3 = 3 by decide,
      show (3 : ZMod 4) - 0 = 3 by decide, show (3 : ZMod 4) - 1 = 2 by decide,
      show (3 : ZMod 4) - 2 = 1 by decide, show (3 : ZMod 4) - 3 = 0 by decide]
    ring

/-- The action of the constant group `ℤ/4` on `Spec ℂ = Spec ℝ[x]/(x²+1)` through its quotient
`ℤ/2`: the generator sends `x` to `-x`, so it acts as complex conjugation. -/
noncomputable def actZ4 : GrpAction constZ4 rootsNegOne where
  act {U} g z := ⟨signZ4 (A := fn.obj U) g * z.1, by
    have h := z.2
    have hs : g.e 0 + g.e 1 + g.e 2 + g.e 3 = 1 := (Fin.sum_univ_four g.e).symm.trans g.sum
    have h1 := g.orth 0 1 (by decide)
    have h2 := g.orth 0 3 (by decide)
    have h3 := g.orth 1 2 (by decide)
    have h4 := g.orth 2 3 (by decide)
    change ((g.e 0 - g.e 1 + g.e 2 - g.e 3) * z.1) ^ 2 + 1 = 0
    linear_combination h + z.1 ^ 2 * (-4 * (h1 + h2 + h3 + h4) +
      (g.e 0 + g.e 1 + g.e 2 + g.e 3 + 1) * hs)⟩
  one_act {U} z := Subtype.ext (by
    change signZ4 (A := fn.obj U) 1 * z.1 = z.1
    rw [map_one, one_mul])
  mul_act {U} g h z := Subtype.ext (by
    exact (congrArg (· * z.1) (map_mul (signZ4 (A := fn.obj U)) g h)).trans (mul_assoc _ _ z.1))
  map_act {U V} r g z := Subtype.ext (by
    change fn.map r ((g.e 0 - g.e 1 + g.e 2 - g.e 3) * z.1) =
      (fn.map r (g.e 0) - fn.map r (g.e 1) + fn.map r (g.e 2) - fn.map r (g.e 3)) * fn.map r z.1
    simp)

/-- The points of `Spec ℂ[x]/(x²+1)` as a scheme over `Spec ℝ`. Since `ℂ = ℝ[i]/(i²+1)`, a map from
`U` over `Spec ℝ` is a pair of roots of `-1` in the ring of functions of `U`: the first is the image of
`i` (it gives the map `U → Spec ℂ`), the second is the image of `x`. -/
noncomputable def rootsNegOneC : (Over SpecR)ᵒᵖ ⥤ Type where
  obj U := rootsNegOne.obj U × rootsNegOne.obj U
  map r := ↾fun z => (rootsNegOne.map r z.1, rootsNegOne.map r z.2)
  map_id U := by ext x <;> simp
  map_comp r s := by ext x <;> simp

/-- The action of `μ_2` on `Spec ℝ[x]/(x²+1)` of the question: `ζ · x = ζ x`. -/
noncomputable def actMu2 : GrpAction (mu 2) rootsNegOne where
  act {U} (g : rootsOfUnity 2 (fn.obj U)) z := ⟨(g.1 : fn.obj U) * z.1, by
    have h := z.2
    have hg : (g.1 : fn.obj U) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, g.2, Units.val_one]
    linear_combination h + z.1 ^ 2 * hg⟩
  one_act {U} z := Subtype.ext (one_mul z.1)
  mul_act {U} g h z := Subtype.ext (mul_assoc _ _ z.1)
  map_act {U V} r g z := Subtype.ext (map_mul (fn.map r).hom _ z.1)

/-- The action of `μ_2` on `Spec ℂ[x]/(x²+1)` of the question: `ζ · x = ζ x`, and `ℂ` is fixed. -/
noncomputable def actMu2C : GrpAction (mu 2) rootsNegOneC where
  act g z := (z.1, actMu2.act g z.2)
  one_act z := Prod.ext rfl (actMu2.one_act z.2)
  mul_act g h z := Prod.ext rfl (actMu2.mul_act g h z.2)
  map_act r g z := Prod.ext rfl (actMu2.map_act r g z.2)

/-- The trivial action of `μ_2` on `Spec ℝ`. -/
noncomputable def actTriv : GrpAction (mu 2) pt where
  act _ z := z
  one_act _ := rfl
  mul_act _ _ _ := rfl
  map_act _ _ _ := rfl

/-- The classifying stack `𝐁μ_2` over `Spec ℝ`, that is `[Spec ℝ / μ_2]`. -/
noncomputable def BMu2 : BasedCategory (Over SpecR) := quotStack etR actTriv

/-- The quotient stack `[Spec ℂ / (ℤ/4)]` over `Spec ℝ`. -/
noncomputable def gerbeX : BasedCategory (Over SpecR) := quotStack etR actZ4

/-- The stack proposed in the last line of the question, as written there:
`𝐁μ_2 × [Spec (ℂ[x]/(x²+1)) / μ_2]`, over `Spec ℝ`. -/
noncomputable def proposedC : BasedCategory (Over SpecR) := prodStack BMu2 (quotStack etR actMu2C)

/-- The same proposal with `ℝ[x]` in place of `ℂ[x]`, that is with the quotient stack over `Spec ℝ`
which the question considers first: `𝐁μ_2 × [Spec (ℝ[x]/(x²+1)) / μ_2]`, over `Spec ℝ`. -/
noncomputable def proposed : BasedCategory (Over SpecR) := prodStack BMu2 (quotStack etR actMu2)

end Real

/-- First line: `𝐁μ_2` is a gerbe over `Spec ℝ` banded by `μ_2`, with an object over `Spec ℝ`.
Second and third line: `[Spec ℂ / (ℤ/4)]` is a gerbe over `Spec ℝ` banded by `μ_2`, with an object over
`Spec ℂ` and no object over `Spec ℝ`. Fourth line: no morphism over `Spec ℝ` from `𝐁μ_2` to it.
Fifth line (the guess as written, with `ℂ[x]`): it is not a gerbe over `Spec ℝ` and not equivalent
over `Spec ℝ` to `[Spec ℂ / (ℤ/4)]`. Last two lines (the guess with `ℝ[x]`): it is equivalent to `𝐁μ_2`
over `Spec ℝ`, and there is no morphism over `Spec ℝ` from it to `[Spec ℂ / (ℤ/4)]`. -/
theorem main :
    (IsGerbe etR BMu2 ∧ Nonempty (Banding BMu2 (mu 2)) ∧ Nonempty (BMu2.p.Fiber baseR)) ∧
    (IsGerbe etR gerbeX ∧ Nonempty (Banding gerbeX (mu 2)) ∧
      Nonempty (gerbeX.p.Fiber baseC) ∧ IsEmpty (gerbeX.p.Fiber baseR)) ∧
    IsEmpty (BasedFunctor BMu2 gerbeX) ∧
    (¬ IsGerbe etR proposedC ∧ ¬ ∃ F : BasedFunctor proposedC gerbeX, F.toFunctor.IsEquivalence) ∧
    (∃ F : BasedFunctor proposed BMu2, F.toFunctor.IsEquivalence) ∧
    IsEmpty (BasedFunctor proposed gerbeX) := by sorry

end OMA.S_mo_479387_c2
