-- corrects: mo-342800
import Mathlib

/-!
Model structures on groupoids (MathOverflow 342800).

We prove the stronger negative answer. Even before specifying the Čech
cofibrant replacements, the torsor fibrant replacements or requiring Morita
equivalences to be weak equivalences, there is no model structure at all.
We use the finite-limit convention of Mathlib, so the obstruction applies
also under the small-limit convention.

Manifolds are finite dimensional, Hausdorff and second countable, without
boundary. Multiplication is defined only on composable pairs. Smoothness
there is expressed by testing on smooth parametrizations of pairs, the
universal smooth structure on the pullback along a submersion.
-/

namespace OMA.S_mo_342800_c2
open CategoryTheory HomotopicalAlgebra
open scoped ContDiff Manifold

structure Mfd where
  X : Type
  E : Type
  [add : NormedAddCommGroup E]
  [vec : NormedSpace ℝ E]
  [fin : FiniteDimensional ℝ E]
  [top : TopologicalSpace X]
  [haus : T2Space X]
  [sc : SecondCountableTopology X]
  [chart : ChartedSpace E X]
  [man : IsManifold 𝓘(ℝ, E) ∞ X]

instance (M : Mfd) : NormedAddCommGroup M.E := M.add
instance (M : Mfd) : NormedSpace ℝ M.E := M.vec
instance (M : Mfd) : FiniteDimensional ℝ M.E := M.fin
instance (M : Mfd) : TopologicalSpace M.X := M.top
instance (M : Mfd) : T2Space M.X := M.haus
instance (M : Mfd) : SecondCountableTopology M.X := M.sc
instance (M : Mfd) : ChartedSpace M.E M.X := M.chart
instance (M : Mfd) : IsManifold 𝓘(ℝ, M.E) ∞ M.X := M.man

abbrev Sm (X Y : Mfd) (f : X.X → Y.X) :=
  ContMDiff 𝓘(ℝ, X.E) 𝓘(ℝ, Y.E) ∞ f

structure LieGpd where
  O : Mfd
  A : Mfd
  s : A.X → O.X
  t : A.X → O.X
  unit : O.X → A.X
  inv : A.X → A.X
  mul : (a b : A.X) → t a = s b → A.X
  sub_s : Manifold.IsSubmersion 𝓘(ℝ, A.E) 𝓘(ℝ, O.E) ∞ s
  sub_t : Manifold.IsSubmersion 𝓘(ℝ, A.E) 𝓘(ℝ, O.E) ∞ t
  sm_unit : Sm O A unit
  sm_inv : Sm A A inv
  sm_mul : ∀ (P : Mfd) (a b : P.X → A.X) (h : ∀ x, t (a x) = s (b x)),
    Sm P A a → Sm P A b → Sm P A (fun x => mul (a x) (b x) (h x))
  su : ∀ x, s (unit x) = x
  tu : ∀ x, t (unit x) = x
  si : ∀ a, s (inv a) = t a
  ti : ∀ a, t (inv a) = s a
  sm : ∀ a b h, s (mul a b h) = s a
  tm : ∀ a b h, t (mul a b h) = t b
  left : ∀ a, mul (unit (s a)) a (tu _) = a
  right : ∀ a, mul a (unit (t a)) (su _).symm = a
  linv : ∀ a, mul (inv a) a (ti a) = unit (t a)
  rinv : ∀ a, mul a (inv a) (si a).symm = unit (s a)
  assoc : ∀ a b c h k, mul (mul a b h) c ((tm _ _ _).trans k) =
    mul a (mul b c k) (h.trans (sm _ _ _).symm)

structure SmoothFunctor (G H : LieGpd) where
  obj : G.O.X → H.O.X
  arr : G.A.X → H.A.X
  smooth : Sm G.O H.O obj
  smoothArr : Sm G.A H.A arr
  src : ∀ a, H.s (arr a) = obj (G.s a)
  tgt : ∀ a, H.t (arr a) = obj (G.t a)
  units : ∀ x, arr (G.unit x) = H.unit (obj x)
  mult : ∀ a b h, arr (G.mul a b h) =
    H.mul (arr a) (arr b) ((tgt a).trans ((congrArg obj h).trans (src b).symm))

instance : Category LieGpd where
  Hom := SmoothFunctor
  id _ := ⟨id, id, contMDiff_id, contMDiff_id, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ _ _ => rfl⟩
  comp f g := {
    obj := g.obj ∘ f.obj
    arr := g.arr ∘ f.arr
    smooth := g.smooth.comp f.smooth
    smoothArr := g.smoothArr.comp f.smoothArr
    src := fun a => (g.src _).trans (congrArg g.obj (f.src a))
    tgt := fun a => (g.tgt _).trans (congrArg g.obj (f.tgt a))
    units := fun x => (congrArg g.arr (f.units x)).trans (g.units _)
    mult := fun a b h => (congrArg g.arr (f.mult a b h)).trans (g.mult _ _ _) }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

theorem main : ¬ Nonempty (ModelCategory LieGpd) := by sorry

end OMA.S_mo_342800_c2
