-- corrects: mo-294964
import Mathlib

namespace OMA.S_mo_294964_c2

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable def padicBase (p : ℕ) [Fact p.Prime] : Scheme.{0} :=
  Spec (CommRingCat.of (ℤ_[p]))

noncomputable def reduction (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Spec (CommRingCat.of (ZMod (p ^ n))) ⟶ padicBase p :=
  Spec.map (CommRingCat.ofHom (PadicInt.toZModPow (p := p) n))

noncomputable def residueInclusion (p : ℕ) [Fact p.Prime] :
    Spec (CommRingCat.of (ZMod p)) ⟶ padicBase p :=
  Spec.map (CommRingCat.ofHom (PadicInt.toZMod (p := p)))

noncomputable def specialFiber {p : ℕ} [Fact p.Prime] {X : Scheme.{0}}
    (f : X ⟶ padicBase p) : Scheme.{0} :=
  pullback f (residueInclusion p)

def FlatCompletion {p : ℕ} [Fact p.Prime] {X : Scheme.{0}}
    (f : X ⟶ padicBase p) : Prop :=
  ∀ n : ℕ, Flat (pullback.snd f (reduction p (n + 1)))

noncomputable def structureModule (X : Scheme.{0}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

def IsLineBundle {X : Scheme.{0}} (L : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty (L.restrict U.ι ≅ (structureModule X).restrict U.ι)

noncomputable def tensorPower {X : Scheme.{0}} (L : X.Modules) : ℕ → X.Modules
  | 0 => structureModule X
  | 1 => L
  | n + 2 =>
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
      (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf)
        ((Scheme.Modules.toPresheafOfModules X).obj (tensorPower L (n + 1)))
        ((Scheme.Modules.toPresheafOfModules X).obj L))

def GeneratesAt {X : Scheme.{0}} {M : X.Modules}
    (s : structureModule X ⟶ M) (x : X) : Prop :=
  ∃ V : X.Opens, x ∈ V ∧ IsIso ((Scheme.Modules.restrictFunctor V.ι).map s)

def HasAmpleLineBundle (X : Scheme.{0}) : Prop :=
  CompactSpace X ∧ ∃ L : X.Modules, IsLineBundle L ∧
    ∀ x : X, ∃ (n : ℕ) (_ : 0 < n) (s : structureModule X ⟶ tensorPower L n)
        (U : X.Opens), IsAffineOpen U ∧ x ∈ U ∧ ∀ y : X, y ∈ U ↔ GeneratesAt s y

noncomputable def completionOnEtale {p : ℕ} [Fact p.Prime] {X : Scheme.{0}}
    (f : X ⟶ padicBase p) : X.Etale ⥤ (specialFiber f).Etale := by
  let i : specialFiber f ⟶ X := pullback.fst f (residueInclusion p)
  letI : MorphismProperty.HasPullbacksAlong @Etale i := ⟨fun _ _ => inferInstance⟩
  letI : MorphismProperty.IsStableUnderBaseChangeAlong @Etale i :=
    ⟨fun square h => Etale.etale_isStableUnderBaseChange.of_isPullback square h⟩
  exact MorphismProperty.Over.pullback @Etale ⊤ i

/--
MathOverflow 294964, user92332, https://mathoverflow.net/questions/294964
The small étale site question, with properness as in Achinger's comments.
We index by a proper algebraization with nonempty special fiber and flat
positive reductions. Via invariance of the adic étale site under reduction,
completion is base change to the special fiber. A site equivalence must
give an equivalence of categories and preserve and reflect covering sieves.
The finite étale and cohomological comparisons are separate questions.
-/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (X : Scheme.{0}) (f : X ⟶ padicBase p)
      [IsProper f],
    FlatCompletion f → Nonempty (specialFiber f) → HasAmpleLineBundle (specialFiber f) →
    (completionOnEtale f).IsEquivalence ∧
      ∀ (U : X.Etale) (S : Sieve U),
        S ∈ X.smallEtaleTopology U ↔
          S.functorPushforward (completionOnEtale f) ∈
            (specialFiber f).smallEtaleTopology ((completionOnEtale f).obj U) := by
  sorry

end OMA.S_mo_294964_c2
