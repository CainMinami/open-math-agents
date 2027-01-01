-- corrects: mo-449503
import Mathlib

namespace OMA.S_mo_449503_c2

open AlgebraicGeometry CategoryTheory

/-!
The correction is to take the greatest lower modification with the given
fibre images. The image condition alone loses higher orders of vanishing.
We work on the whole scheme. Local Noetherianity and pairwise incomparable
points suffice, as for distinct prime divisors on a regular scheme.
We use only the affine finite generation and denominator clearing properties
of the ambient vector bundle, so the result applies also to coherent modules.
-/

variable {X : Scheme.{0}} (F : X.Modules)

/-- Sectionwise presentation of the fibre at x. Values are represented by
local sections, with kernel on germs equal to the maximal ideal times Fₓ. -/
structure Fibre (x : X) (V : Type) [AddCommGroup V] [Module (X.residueField x) V] where
  val : ∀ (U : X.Opens), x ∈ U → (Γ(F, U) →+ V)
  scalar : ∀ U h (a : Γ(X, U)) (s : Γ(F, U)),
    val U h (a • s) = X.evaluation U x h a • val U h s
  natural : ∀ {U W : X.Opens} (e : W ≤ U) (h : x ∈ W) (s : Γ(F, U)),
    val W h (F.presheaf.map (homOfLE e).op s) = val U (e h) s
  lift : ∀ v : V, ∃ (U : X.Opens) (h : x ∈ U) (s : Γ(F, U)), val U h s = v
  kernel : ∀ U h (s : Γ(F, U)), val U h s = 0 →
    ∃ (W : X.Opens) (e : W ≤ U) (p : x ∈ W),
      F.presheaf.map (homOfLE e).op s ∈
        RingHom.ker (X.evaluation W x p).hom • (⊤ : Submodule Γ(X, W) Γ(F, W))

abbrev Family := ∀ U : X.Opens, Submodule Γ(X, U) Γ(F, U)

/-- On D(f) every section comes from upstairs after multiplication by a power of f.
Injectivity after localization is inherited from the ambient sheaf. -/
def Clears (N : Family F) : Prop :=
  ∀ (U : X.Opens), IsAffineOpen U → ∀ (f : Γ(X, U)) (t : Γ(F, X.basicOpen f)),
    t ∈ N (X.basicOpen f) → ∃ (n : ℕ) (s : Γ(F, U)), s ∈ N U ∧
      F.presheaf.map (homOfLE (X.basicOpen_le f)).op s =
        (X.presheaf.map (homOfLE (X.basicOpen_le f)).op f) ^ n • t

/-- Restriction and locality inside a sheaf, then the affine coherence criterion. -/
def CoherentSub (N : Family F) : Prop :=
  (∀ {U W : X.Opens} (e : W ≤ U) (s : Γ(F, U)), s ∈ N U →
    F.presheaf.map (homOfLE e).op s ∈ N W) ∧
  (∀ (U : X.Opens) (s : Γ(F, U)), (∀ x ∈ U, ∃ (W : X.Opens) (e : W ≤ U),
    x ∈ W ∧ F.presheaf.map (homOfLE e).op s ∈ N W) → s ∈ N U) ∧
  (∀ U, IsAffineOpen U → (N U).FG) ∧ Clears F N

variable {n : ℕ} (η : Fin n → X) (V : Fin n → Type)
  [∀ i, AddCommGroup (V i)] [∀ i, Module (X.residueField (η i)) (V i)]
  (E : ∀ i, Fibre F (η i) (V i)) (S : ∀ i, Submodule (X.residueField (η i)) (V i))

/-- An open misses all the closures exactly when it contains none of the points.
The fibre image is the image of the stalk under reduction. -/
def Lower (N : Family F) : Prop :=
  CoherentSub F N ∧ (∀ U : X.Opens, (∀ i, η i ∉ U) → N U = ⊤) ∧
    ∀ i (v : V i), v ∈ S i ↔ ∃ (U : X.Opens) (h : η i ∈ U) (s : Γ(F, U)),
      s ∈ N U ∧ (E i).val U h s = v

theorem main :
    ∀ [IsLocallyNoetherian X],
    (∀ U : X.Opens, IsAffineOpen U → Module.Finite Γ(X, U) Γ(F, U)) →
    Clears F ⊤ →
    (∀ i j, i ≠ j → ∃ U : X.Opens, η i ∈ U ∧ η j ∉ U) →
    (∃! N : Family F, IsGreatest {P | Lower F η V E S P} N) ∧
    ∀ N : Family F, IsGreatest {P | Lower F η V E S P} N ↔
      ∀ (U : X.Opens) (s : Γ(F, U)), s ∈ N U ↔
        ∀ i (h : η i ∈ U), (E i).val U h s ∈ S i := by sorry

end OMA.S_mo_449503_c2
