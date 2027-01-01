-- corrects: mo-328668
import Mathlib

/-!
Dual Steenrod squares, https://mathoverflow.net/questions/328668

We compute singular cohomology on any simplicial set isomorphic to Sing X.
Over the field F₂ with finite homology we use the Kronecker identification
H_i = (H^i)*, hence H_n ⊗ H_n is the space of bilinear forms on H^n.
Only the (n,n) component contributes to pairing against x × x. A map on
this component extends by zero on all other bidegrees.

The cup product is specified on representatives by Alexander–Whitney.
Only the top square is needed, so we use its defining cup-zero formula.
The diagonal evaluation makes sense on symmetric tensors, including the
coproduct. The proposed extension to all tensors fails even for two points.
-/

namespace OMA.S_mo_328668_c2
noncomputable section

abbrev F := ZMod 2
open scoped Simplicial in
abbrev Co (S : SSet.{0}) (n : ℕ) := S _⦋n⦌ → F

def cob (S : SSet.{0}) (n : ℕ) : Co S n →ₗ[F] Co S (n+1) where
  toFun f s := ∑ i : Fin (n+2), f (S.δ i s)
  map_add' f g := by ext s; simp [Finset.sum_add_distrib]
  map_smul' c f := by ext s; simp [Finset.mul_sum]

abbrev Z (S : SSet.{0}) (n : ℕ) := LinearMap.ker (cob S n)

def B (S : SSet.{0}) : (n : ℕ) → Submodule F (Z S n)
  | 0 => ⊥
  | k+1 => (LinearMap.range (cob S k)).comap (Z S (k+1)).subtype

abbrev H (S : SSet.{0}) (n : ℕ) := (Z S n) ⧸ B S n
abbrev Homol (S : SSet.{0}) (n : ℕ) := Module.Dual F (H S n)
abbrev T (S : SSet.{0}) (n : ℕ) := H S n →ₗ[F] H S n →ₗ[F] F
abbrev Cup (S : SSet.{0}) (n : ℕ) := H S n →ₗ[F] H S n →ₗ[F] H S (n+n)

open scoped Simplicial in
def front (n : ℕ) : ⦋n⦌ ⟶ ⦋n+n⦌ :=
  SimplexCategory.mkHom ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => h⟩

open scoped Simplicial in
def rear (n : ℕ) : ⦋n⦌ ⟶ ⦋n+n⦌ :=
  SimplexCategory.mkHom ⟨fun i => ⟨n+i.val, by omega⟩,
    fun _ _ h => Nat.add_le_add_left h n⟩

variable {S : SSet.{0}} {n : ℕ}

def IsCup (m : Cup S n) : Prop :=
  (∀ x y, m x y = m y x) ∧
  ∀ x y : Z S n, ∃ z : Z S (n+n),
    (∀ s, z.val s = x.val (S.map (front n).op s) * y.val (S.map (rear n).op s)) ∧
    (B S (n+n)).mkQ z = m ((B S n).mkQ x) ((B S n).mkQ y)

def symmT (S : SSet.{0}) (n : ℕ) : Submodule F (T S n) where
  carrier := {t | ∀ x y, t x y = t y x}
  zero_mem' := by intro x y; rfl
  add_mem' := by intro a b ha hb x y; exact congrArg₂ (· + ·) (ha x y) (hb x y)
  smul_mem' := by intro c a ha x y; exact congrArg (c • ·) (ha x y)

def delta (m : Cup S n) (a : Homol S (n+n)) : T S n where
  toFun x := a.comp (m x)
  map_add' := by intro x y; ext z; simp
  map_smul' := by intro c x; ext z; simp

def cross (a b : Homol S n) : T S n where
  toFun x := a x • b
  map_add' := by intro x y; rw [map_add, add_smul]
  map_smul' := by intro c x; simp [mul_smul]

def Restricted (S : SSet.{0}) (n : ℕ) : Prop :=
  ∃ D : symmT S n →ₗ[F] Homol S n,
    (∀ t x, D t x = t.val x x) ∧
    ∀ (m : Cup S n), IsCup m →
    ∀ (Sq : H S n →ₗ[F] H S (n+n)), (∀ x, Sq x = m x x) →
    ∀ a : Homol S (n+n), ∃ t : symmT S n,
      t.val = delta m a ∧ D t = a.comp Sq

def Full (m : Cup S n) (Sq : H S n →ₗ[F] H S (n+n)) : Prop :=
  ∃ D : T S n →ₗ[F] Homol S n,
    (∀ a b : Homol S n, ∀ x, D (cross a b) x = a x * b x) ∧
    (∀ a : Homol S (n+n), D (delta m a) = a.comp Sq)

theorem main :
    (∀ (X : TopCat.{0}) (S : SSet.{0}), Nonempty (TopCat.toSSet.obj X ≅ S) →
      (∀ k, FiniteDimensional F (H S k)) → ∀ n, Restricted S n) ∧
    (∃ (X : TopCat.{0}) (S : SSet.{0}), Nonempty (TopCat.toSSet.obj X ≅ S) ∧
      (∀ k, FiniteDimensional F (H S k)) ∧
      ∃ (n : ℕ) (m : Cup S n) (Sq : H S n →ₗ[F] H S (n+n)),
        IsCup m ∧ (∀ x, Sq x = m x x) ∧ ¬ Full m Sq) := by sorry

end
end OMA.S_mo_328668_c2
