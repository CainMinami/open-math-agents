-- corrects: mo-102523
import Mathlib

/-! MathOverflow 102523. We work over ℂ. Coordinate algebras are realized
as rings of functions. The cotangent test uses only the indicated subalgebra
of right invariants and the character corresponding to the point. -/
namespace OMA.S_mo_102523_c2
noncomputable section
open MvPolynomial

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev GLn (n : ℕ) := (Mat n)ˣ
variable {n m : ℕ}

def cone {ι : Type} (S : Set (ι → ℂ)) : Prop :=
  ∃ F : Set (MvPolynomial ι ℂ), (∀ p ∈ F, ∃ d, p.IsHomogeneous d) ∧
    ∀ y, y ∈ S ↔ ∀ p ∈ F, eval y p = 0

def matrixCone (G : Subgroup (GLn n)) : Prop :=
  ∃ S : Set ((Fin n × Fin n) → ℂ), cone S ∧
    ∀ a : GLn n, a ∈ G ↔ (fun ij => a.val ij.1 ij.2) ∈ S

/-- In characteristic zero the unipotent radical is trivial iff every
normal subgroup consisting of unipotent matrices is trivial (take closures). -/
def reductive {D : Type} [Group D] (ρ : D → Mat n) : Prop :=
  ∀ N : Subgroup D, N.Normal → (∀ a ∈ N, IsNilpotent (ρ a - 1)) → N = ⊥

def functions (X : Set (Fin m → ℂ)) : Subalgebra ℂ (X → ℂ) :=
  Algebra.adjoin ℂ (Set.range (fun i : Fin m => fun y : X => y.val i))

def regular (G : Subgroup (GLn n)) : Subalgebra ℂ (G → ℂ) :=
  Algebra.adjoin ℂ (insert (fun g : G => (g.val.val.det)⁻¹)
    (Set.range (fun ij : Fin n × Fin n => fun g : G => g.val.val ij.1 ij.2)))

def pull {D E : Type} (u : D → E) : (E → ℂ) →ₐ[ℂ] (D → ℂ) where
  toFun f := fun d => f (u d)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

variable (G : Subgroup (GLn n)) (X : Set (Fin m → ℂ)) [MulAction G X]

/-- Regularity on the product, expressed by finite sums of separated functions. -/
def algebraic : Prop :=
  ∀ i : Fin m, ∃ d : ℕ, ∃ a : Fin d → regular G, ∃ b : Fin d → functions X,
    ∀ (g : G) (y : X), (g • y).val i = ∑ j, (a j).val g * (b j).val y

def compatible : Prop :=
  ∀ (t : ℂˣ) (g : G) (y : X),
    ∃ (h : G) (z : X), h.val.val = (t : ℂ) • g.val.val ∧
      z.val = (t : ℂ) • y.val ∧ h • y = g • z ∧
      (h • y).val = (t : ℂ) • (g • y).val

variable (x : X)

def invariants : Subalgebra ℂ (G → ℂ) where
  carrier := {f | f ∈ regular G ∧ ∀ g : G, ∀ h : MulAction.stabilizer G x, f (g * h.val) = f g}
  one_mem' := ⟨one_mem _, fun _ _ => rfl⟩
  zero_mem' := ⟨zero_mem _, fun _ _ => rfl⟩
  add_mem' := by
    rintro f k ⟨hf, ef⟩ ⟨hk, ek⟩
    exact ⟨add_mem hf hk, fun g h => congrArg₂ (· + ·) (ef g h) (ek g h)⟩
  mul_mem' := by
    rintro f k ⟨hf, ef⟩ ⟨hk, ek⟩
    exact ⟨mul_mem hf hk, fun g h => congrArg₂ (· * ·) (ef g h) (ek g h)⟩
  algebraMap_mem' c := ⟨(regular G).algebraMap_mem c, fun _ _ => rfl⟩

def orbitAlg : Subalgebra ℂ (G → ℂ) :=
  Algebra.adjoin ℂ (Set.range (fun i : Fin m => fun g : G => (g • x).val i))

def Z : Set X :=
  {y | ∀ f ∈ functions X, (∀ g : G, f (g • x) = 0) → f y = 0}

def coord : Subalgebra ℂ (Z G X x → ℂ) :=
  (functions X).map (pull Subtype.val)

def point (y : Z G X x) : coord G X x →+* ℂ :=
  (Pi.evalRingHom (fun _ => ℂ) y).comp (coord G X x).val.toRingHom

abbrev stalk {R : Type} [CommRing R] (χ : R →+* ℂ) :=
  letI := RingHom.ker_isPrime χ
  Localization.AtPrime (RingHom.ker χ)

def singular : Set X :=
  {y | ∃ hy : y ∈ Z G X x, ¬ IsRegularLocalRing (stalk (point G X x ⟨y, hy⟩))}

open IsLocalRing in
def excess {R : Type} [CommRing R] (χ : R →+* ℂ) : Prop :=
  Module.finrank (ResidueField (stalk χ)) (CotangentSpace (stalk χ)) ≠
    ringKrullDim (stalk χ)

theorem main : ∀ {n m : ℕ} (G : Subgroup (GLn n)) (X : Set (Fin m → ℂ))
    [MulAction G X] (x : X),
    matrixCone G → cone X → algebraic G X → compatible G X →
    reductive (fun g : G => g.val.val) →
    reductive (fun h : MulAction.stabilizer G x => h.val.val.val) →
    orbitAlg G X x ≤ invariants G X x ∧
    (∃ e : coord G X x ≃ₐ[ℂ] orbitAlg G X x,
      (∀ (f : coord G X x) (g : G), ∃ h : g • x ∈ Z G X x,
        (e f).val g = f.val ⟨g • x, h⟩) ∧
      ∀ y : Z G X x, y.val ∈ singular G X x ↔
        excess ((point G X x y).comp e.symm.toRingEquiv.toRingHom)) ∧
    (∀ (g : G) (y : X), g • y ∈ singular G X x ↔ y ∈ singular G X x) ∧
    (∀ (t : ℂˣ) (y : X), y ∈ singular G X x →
      ∃ z ∈ singular G X x, z.val = (t : ℂ) • y.val) := by sorry

end
end OMA.S_mo_102523_c2
