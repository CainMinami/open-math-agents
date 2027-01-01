-- corrects: mo-390143
import Mathlib

/-!
https://mathoverflow.net/questions/390143

The question leaves the arrows unspecified. We use strict limits in topological
groups. Objects remember the action but only require existence of a reduction.
Arrows preserve the action on the fixed fibre. For subgroups of Aut(F) we use
inclusions and the induced topology. The ambient topological automorphism group
and its reduction are supplied as in the question. No connectedness or
classification theorem for maps into classifying spaces is needed.
-/

namespace OMA.S_mo_390143_c2

structure TG where
  T : Type
  [grp : Group T]
  [space : TopologicalSpace T]
  [topGrp : IsTopologicalGroup T]

instance (G : TG) : Group G.T := G.grp
instance (G : TG) : TopologicalSpace G.T := G.space
instance (G : TG) : IsTopologicalGroup G.T := G.topGrp

variable {B E F : Type} [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace F]

/-- An open trivializing cover, choosing one neighbourhood at each point. -/
structure Atlas (p : E → B) (F : Type) [TopologicalSpace F] where
  U : B → Set B
  isOpen : ∀ i, IsOpen (U i)
  covers : ∀ i, i ∈ U i
  chart : ∀ i, ↥(p ⁻¹' U i) ≃ₜ (↥(U i) × F)
  proj_eq : ∀ i x, ((chart i x).1 : B) = p x

/-- Continuous cocycle lifts are required even for nonfaithful actions. -/
def Reduces (p : E → B) (G : TG) (ρ : G.T →* (F ≃ₜ F)) : Prop :=
  ∃ (a : Atlas p F) (t : ∀ i j, ↥(a.U i ∩ a.U j) → G.T),
    (∀ i j, Continuous (t i j)) ∧
    (∀ i j k b hi hj hk,
      t i j ⟨b, hi, hj⟩ * t j k ⟨b, hj, hk⟩ = t i k ⟨b, hi, hk⟩) ∧
    ∀ i j (x : E) hi hj,
      (a.chart i ⟨x, hi⟩).2 =
        ρ (t i j ⟨p x, hi, hj⟩) (a.chart j ⟨x, hj⟩).2

structure Symmetry (p : E → B) (F : Type) [TopologicalSpace F] where
  G : TG
  act : G.T →* (F ≃ₜ F)
  joint : Continuous (fun z : G.T × F => act z.1 z.2)
  reduction : Reduces p G act

/-- A diagram described by its objects and the allowed continuous homomorphisms. -/
structure Diagram where
  I : Type 1
  obj : I → TG
  arrow : ∀ i j, ((obj i).T →ₜ* (obj j).T) → Prop

def Diagram.Cone (D : Diagram) (X : TG) (q : ∀ i, X.T →ₜ* (D.obj i).T) : Prop :=
  ∀ i j f, D.arrow i j f → ∀ x, f (q i x) = q j x

/-- The universal property in topological groups, with no reduction required of L. -/
def Diagram.Limit (D : Diagram) (L : TG) : Prop :=
  ∃ l : ∀ i, L.T →ₜ* (D.obj i).T, D.Cone L l ∧
    ∀ (X : TG) (q : ∀ i, X.T →ₜ* (D.obj i).T), D.Cone X q →
      ∃! u : X.T →ₜ* L.T, ∀ i x, l i (u x) = q i x

def allDiagram (p : E → B) (F : Type) [TopologicalSpace F] : Diagram where
  I := Symmetry p F
  obj s := s.G
  arrow s t f := ∀ g, t.act (f g) = s.act g

def subTG {A : TG} (H : Subgroup A.T) : TG := ⟨H⟩

variable (p : E → B) (A : TG) (e : A.T ≃* (F ≃ₜ F))

def reductions : Set (Subgroup A.T) :=
  {H | Continuous (fun z : ↥H × F => e z.1.val z.2) ∧ Reduces p (subTG H) (e.toMonoidHom.comp H.subtype)}

structure SubSym : Type 1 where
  H : Subgroup A.T
  valid : H ∈ reductions p A e

def subDiagram : Diagram where
  I := SubSym p A e
  obj s := subTG s.H
  arrow s t f := ∀ g, t.H.subtype (f g) = s.H.subtype g

def trivialTG : TG := ⟨Unit⟩

/-- Both limits and the criteria for a prescribed topological group G. -/
theorem main :
    ∀ (joint : Continuous (fun z : A.T × F => e z.1 z.2))
    (bundle : Reduces p A e.toMonoidHom) (G : TG),
    (allDiagram p F).Limit trivialTG ∧
    (subDiagram p A e).Limit (subTG (sInf (reductions p A e))) ∧
    ((allDiagram p F).Limit G ↔ Subsingleton G.T) ∧
    ((subDiagram p A e).Limit G ↔
      Nonempty (ContinuousMulEquiv G.T ↥(sInf (reductions p A e)))) := by
  sorry

end OMA.S_mo_390143_c2
