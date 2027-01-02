-- corrects: mo-39936
import Mathlib

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace OMA.S_mo_39936_c2

/-! A local frame restricts to a basis on every smaller open. -/
def Rank {X : Scheme.{0}} (M : X.Modules) (r : ℕ) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ s : Fin r → Γ(M, U),
    ∀ V : X.Opens, ∀ i : V ⟶ U, ∃ b : Module.Basis (Fin r) Γ(X, V) Γ(M, V),
      ∀ j, b j = M.presheaf.map i.op (s j)

variable {S X Y P : Scheme.{0}} (E : S.Modules)

structure LineQuot (f : X ⟶ S) where
  L : X.Modules
  line : Rank L 1
  q : (pullback f).obj E ⟶ L
  surj : Epi q

variable {E}

def Matches {f : X ⟶ S} (a b : LineQuot E f) : Prop :=
  ∃ e : a.L ≅ b.L, a.q ≫ e.hom = b.q

def Induces {π : P ⟶ S} (a : LineQuot E π) {f : X ⟶ S}
    (g : X ⟶ P) (h : g ≫ π = f) (b : LineQuot E f) : Prop :=
  ∃ e : (pullback g).obj a.L ≅ b.L,
    (pullback g).map a.q ≫ e.hom =
      ((pullbackComp g π ≪≫ pullbackCongr h).hom.app E) ≫ b.q

/-! Proj(E) specified by the functor of points in MO 39936.
The classifier descends to a bijection on quotient classes. -/
structure ProjectiveBundle (E : S.Modules) (π : P ⟶ S) where
  classify : ∀ {T : Scheme.{0}} {f : T ⟶ S}, LineQuot E f → (T ⟶ P)
  overBase : ∀ {T : Scheme.{0}} {f : T ⟶ S} (a : LineQuot E f), classify a ≫ π = f
  fibers : ∀ {T : Scheme.{0}} {f : T ⟶ S} (a b : LineQuot E f),
    classify a = classify b ↔ Matches a b
  onto : ∀ {T : Scheme.{0}} (g : T ⟶ P) {f : T ⟶ S}, g ≫ π = f →
    ∃ a : LineQuot E f, classify a = g
  natural : ∀ {T U : Scheme.{0}} {p : U ⟶ S} (a : LineQuot E p)
    (g : T ⟶ U) {f : T ⟶ S} (h : g ≫ p = f),
    ∃ b : LineQuot E f, Induces a g h b ∧ classify b = g ≫ classify a

variable {π : P ⟶ S}

/-- The tautological O(1) with its quotient map realizes the given
classification by pullback along every S-morphism. -/
def Tautological (B : ProjectiveBundle E π) (a : LineQuot E π) : Prop :=
  ∀ {T : Scheme.{0}} (g : T ⟶ P) {f : T ⟶ S} (h : g ≫ π = f)
    (b : LineQuot E f), B.classify b = g ↔ Induces a g h b

theorem main : ∀ {S P : Scheme.{0}} (E : S.Modules) (r : ℕ), Rank E r →
    ∀ (π : P ⟶ S) (B : ProjectiveBundle E π),
    (∃ O1 : LineQuot E π, Tautological B O1) ∧
    (∀ a : LineQuot E π, Tautological B a ↔ B.classify a = 𝟙 P) ∧
    ∀ a b : LineQuot E π, Tautological B a → Tautological B b →
      ∃! e : a.L ≅ b.L, a.q ≫ e.hom = b.q := by sorry

end OMA.S_mo_39936_c2
