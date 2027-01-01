-- corrects: mo-333005
import Mathlib

/-!
Hilbert class fields and transfer, MathOverflow 333005.
We work in a common algebraic closure. By Galois correspondence the
Hilbert class field corresponds to the least open subgroup containing
all commutators and inertia at every place, including the real places.
-/
namespace OMA.S_mo_333005_c2

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

/-- Subgroups acting trivially on a residue field of the algebraic
integers, or through complex conjugation at an archimedean embedding. -/
def InertiaSubgroup (D : Subgroup (Gal(Ω/k))) : Prop :=
  (∃ P : Ideal (integralClosure ℤ Ω), P.IsMaximal ∧
    ∀ d ∈ D, ∀ x : integralClosure ℤ Ω,
      ∃ y ∈ P, (y : Ω) = d (x : Ω) - (x : Ω)) ∨
  (∃ v : Ω →+* ℂ, ∀ d ∈ D, (∀ x, v (d x) = v x) ∨
    (∀ x, v (d x) = star (v x)))

/-- Allow all conjugate places. For a subgroup fixing K we intersect
these inertia groups with Gal(Ω/K). -/
def InInertia (g : Gal(Ω/k)) : Prop :=
  ∃ (D : Subgroup (Gal(Ω/k))) (a : Gal(Ω/k)), InertiaSubgroup D ∧ a * g * a⁻¹ ∈ D

/-- Krull openness, using pointwise stabilizers of finite sets and all their conjugates. -/
def OpenKernel {B : Type} [Group B] (i : B →* Gal(Ω/k)) (N : Subgroup B) : Prop :=
  ∃ S : Finset Ω, ∀ g : B, (∀ a : Gal(Ω/k), ∀ x ∈ S, i g (a x) = a x) → g ∈ N

def UnramifiedAbelian {B : Type} [Group B] (i : B →* Gal(Ω/k)) (N : Subgroup B) : Prop :=
  OpenKernel i N ∧ (∀ g : B, InInertia (i g) → g ∈ N) ∧
    ∀ g h : B, g * h * g⁻¹ * h⁻¹ ∈ N

/-- The map must be actual restriction to L inside Ω. Minimality of
its kernel expresses maximality among all finite unramified abelian
extensions of the base field fixed by i(B). -/
def IsHilbertRestriction {B F L : Type} [Group B] [Field F] [Field L]
    [Algebra F L] [Algebra L Ω] (i : B →* Gal(Ω/k)) (r : B →* Gal(L/F)) : Prop :=
  (∀ g x, algebraMap L Ω (r g x) = i g (algebraMap L Ω x)) ∧
  Function.Surjective r ∧ UnramifiedAbelian i r.ker ∧
  ∀ N, UnramifiedAbelian i N → r.ker ≤ N

open scoped IsMulCommutative

theorem main : ∀ (k Ω : Type) [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    [IsAlgClosure k Ω] (K : IntermediateField k Ω) [FiniteDimensional k K]
    [K.fixingSubgroup.FiniteIndex]
    (Hk HK : Type) [Field Hk] [Field HK] [Algebra k Hk] [Algebra K HK]
    [FiniteDimensional k Hk] [FiniteDimensional K HK]
    [IsAbelianGalois k Hk] [IsAbelianGalois K HK]
    [Algebra Hk Ω] [Algebra HK Ω] [IsScalarTower k Hk Ω] [IsScalarTower K HK Ω]
    (r : Gal(Ω/k) →* Gal(Hk/k)) (s : K.fixingSubgroup →* Gal(HK/K))
    (hr : IsHilbertRestriction (MonoidHom.id _) r)
    (hs : IsHilbertRestriction K.fixingSubgroup.subtype s),
    ∃! T : Gal(Hk/k) →* Gal(HK/K), ∀ g, T (r g) = MonoidHom.transfer s g := by sorry

end OMA.S_mo_333005_c2
