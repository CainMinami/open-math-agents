-- corrects: mo-478120
import Mathlib

/-! 在有限维代数的表示范畴中计算 Hom 维数。采用 Benson 在原帖评论中
指出的几乎分裂序列的交错和。左右公式分别允许投射点和内射点处的边界，
此时相应的核或余核为零。 -/
namespace OMA.S_mo_478120_c2
noncomputable section
open Module
variable (k A : Type) [Field k] [Ring A] [Algebra k A]

structure ArtinRep where
  V : Type
  [add : AddCommGroup V]
  [vec : Module k V]
  [act : Module A V]
  [tower : IsScalarTower k A V]
  [fd : FiniteDimensional k V]

variable {k A}

instance repAdd (X : ArtinRep k A) : AddCommGroup X.V := X.add
instance repVec (X : ArtinRep k A) : Module k X.V := X.vec
instance repAct (X : ArtinRep k A) : Module A X.V := X.act
instance repTower (X : ArtinRep k A) : IsScalarTower k A X.V := X.tower
instance repFinite (X : ArtinRep k A) : FiniteDimensional k X.V := X.fd

abbrev Hom (X Y : ArtinRep k A) := X.V →ₗ[A] Y.V
def dim (X Y : ArtinRep k A) := finrank k (Hom X Y)

def Indec (X : ArtinRep k A) : Prop :=
  Nontrivial X.V ∧ ∀ e : Hom X X, e.comp e = e → e ≠ 0 → e = LinearMap.id

open scoped Classical in
def delta (X Y : ArtinRep k A) : ℕ := if Nonempty (X.V ≃ₗ[A] Y.V) then 1 else 0

def post {E Y : ArtinRep k A} (p : Hom E Y) (X : ArtinRep k A) :
    Hom X E →ₗ[k] Hom X Y where
  toFun f := p.comp f
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp [LinearMap.map_smul_of_tower]

def pre {Y E : ArtinRep k A} (i : Hom Y E) (X : ArtinRep k A) :
    Hom E X →ₗ[k] Hom Y X where
  toFun f := f.comp i
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

/-- 右几乎分裂态射及其核，以核的泛性质表示。 -/
def RightMesh {L E Y : ArtinRep k A} (i : Hom L E) (p : Hom E Y) : Prop :=
  (¬ ∃ s : Hom Y E, p.comp s = LinearMap.id) ∧
  ∀ T : ArtinRep k A, Function.Injective (post i T) ∧
    LinearMap.range (post i T) = LinearMap.ker (post p T) ∧
    ∀ f : Hom T Y, (¬ ∃ s : Hom Y T, f.comp s = LinearMap.id) →
      f ∈ LinearMap.range (post p T)

/-- 左几乎分裂态射及其余核。 -/
def LeftMesh {Y E R : ArtinRep k A} (i : Hom Y E) (p : Hom E R) : Prop :=
  (¬ ∃ s : Hom E Y, s.comp i = LinearMap.id) ∧
  ∀ T : ArtinRep k A, Function.Injective (pre p T) ∧
    LinearMap.range (pre p T) = LinearMap.ker (pre i T) ∧
    ∀ f : Hom Y T, (¬ ∃ s : Hom T Y, s.comp f = LinearMap.id) →
      f ∈ LinearMap.range (pre i T)

def sumRep {ι : Type} [Fintype ι] (X : ι → ArtinRep k A) : ArtinRep k A where
  V := ∀ i, (X i).V

/-- 每个顶点按给定重数取直和。 -/
def copies {ι : Type} [Fintype ι] (V : ι → ArtinRep k A) (m : ι → ℕ) :=
  sumRep fun a => sumRep fun _ : Fin (m a) => V a

variable [FiniteDimensional k A]
def freeRep (k A : Type) [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
    (n : ℕ) : ArtinRep k A where
  V := Fin n → A

/-- 给定有限自由表示的满射，限制到关系子模。 -/
def relations {n : ℕ} {X : ArtinRep k A} (q : Hom (freeRep k A n) X)
    (Y : ArtinRep k A) :
    Hom (freeRep k A n) Y →ₗ[k] (LinearMap.ker q →ₗ[A] Y.V) where
  toFun f := f.comp (LinearMap.ker q).subtype
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

variable [IsAlgClosed k]

theorem main :
    (∀ (X Y : ArtinRep k A) (n : ℕ) (q : Hom (freeRep k A n) X),
      Function.Surjective q →
      dim X Y + finrank k (relations q Y).range = n * finrank k Y.V) ∧
    (∀ (P Y : ArtinRep k A) (n : ℕ) (q : Hom (freeRep k A n) P)
      (s : Hom P (freeRep k A n)), q.comp s = LinearMap.id →
      dim P Y = finrank k (pre (s.comp q) Y).range) ∧
    (∀ {ι κ : Type} [Fintype ι] [Fintype κ] (X : ι → ArtinRep k A)
      (Y : κ → ArtinRep k A),
      dim (sumRep X) (sumRep Y) = ∑ i, ∑ j, dim (X i) (Y j)) ∧
    (∀ (X Y L E : ArtinRep k A) (i : Hom L E) (p : Hom E Y),
      Indec X → Indec Y → RightMesh i p →
      dim X L + dim X Y = dim X E + delta X Y) ∧
    (∀ (X Y E R : ArtinRep k A) (i : Hom X E) (p : Hom E R),
      Indec X → Indec Y → LeftMesh i p →
      dim X Y + dim R Y = dim E Y + delta X Y) ∧
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (V : ι → ArtinRep k A)
      (l m : Matrix ι ι ℕ), (∀ a, Indec (V a)) →
      (∀ a b, Nonempty ((V a).V ≃ₗ[A] (V b).V) → a = b) →
      (∀ b, ∃ (i : Hom (copies V (fun a => l a b)) (copies V (fun a => m a b)))
        (p : Hom (copies V (fun a => m a b)) (V b)), RightMesh i p) →
      (Matrix.of fun a b => (dim (V a) (V b) : ℤ)) =
        ((1 : Matrix ι ι ℤ) + l.map Nat.cast - m.map Nat.cast)⁻¹) ∧
    (∀ X : ArtinRep k A, Indec X → ¬ IsSimpleModule A X.V →
      (¬ ∃ J : ArtinRep k A, ∀ T : ArtinRep k A, Indec T → dim T J = delta T X) ∧
      (¬ ∃ J : ArtinRep k A, ∀ T : ArtinRep k A, Indec T → dim J T = delta X T)) := by sorry
end
end OMA.S_mo_478120_c2
