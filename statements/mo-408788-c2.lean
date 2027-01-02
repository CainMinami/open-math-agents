-- corrects: mo-408788
import Mathlib

/-!
Operads and Inverses, https://mathoverflow.net/questions/408788
Credit: @pankajarm

An obstruction for ordinary (symmetric, set-valued) operads, with operad data as in the parent problem and
algebras that respect identity, permutations and composition. (1) If `A` is an algebra over `P`, so is the
set of all subsets of `A`, with each operation acting elementwise; a binary operation `b` then acts as the
product of subsets, and a nullary `u` as `{u}`. (2) So if some group is a `P`-algebra with `b` as product and
`u` as unit, then some `P`-algebra has an element (the empty set) with no left or right inverse for `b`:
the `P`-algebras are never exactly groups. This uses that operations use each input exactly once, a
standard argument for linear theories. It does not rule out other notions (cartesian operads, Lawvere
theories, or homotopy-coherent versions).
-/

namespace OMA.S_mo_408788_c2

/-- The operation data of a symmetric operad: operations, the identity, permutations of inputs, and
composition along a bijection of the inputs. -/
structure OperadData where
  Op : ℕ → Type
  id : Op 1
  reindex : ∀ n, Equiv.Perm (Fin n) → Op n → Op n
  comp : ∀ (n k : ℕ) (m : Fin n → ℕ),
    ((Σ i : Fin n, Fin (m i)) ≃ Fin k) → Op n → (∀ i, Op (m i)) → Op k

/-- `A` is a `P`-algebra in which `b` acts as `mul` and `u` as `one`. -/
def OperadData.Models (P : OperadData) (A : Type) (mul : A → A → A) (one : A)
    (b : P.Op 2) (u : P.Op 0) : Prop :=
  ∃ a : ∀ n, P.Op n → (Fin n → A) → A,
    (∀ x, a 1 P.id x = x 0) ∧
    (∀ n (σ : Equiv.Perm (Fin n)) (o : P.Op n) x,
      a n (P.reindex n σ o) x = a n o (x ∘ σ)) ∧
    (∀ (n k : ℕ) (m : Fin n → ℕ) (e : (Σ i : Fin n, Fin (m i)) ≃ Fin k)
      (o : P.Op n) (p : ∀ i, P.Op (m i)) (x : Fin k → A),
      a k (P.comp n k m e o p) x = a n o (fun i => a (m i) (p i) (fun j => x (e ⟨i, j⟩)))) ∧
    (∀ x, a 2 b x = mul (x 0) (x 1)) ∧ (∀ x, a 0 u x = one)

/-- The product of two subsets. -/
def setMul {A : Type} (mul : A → A → A) (S T : Set A) : Set A := {z | ∃ x ∈ S, ∃ y ∈ T, z = mul x y}

theorem main :
    (∀ (P : OperadData) (b : P.Op 2) (u : P.Op 0) (A : Type) (mul : A → A → A) (one : A),
      P.Models A mul one b u → P.Models (Set A) (setMul mul) {one} b u) ∧
    (∀ (P : OperadData) (b : P.Op 2) (u : P.Op 0),
      (∃ (G : Type) (_ : Group G), P.Models G (· * ·) 1 b u) →
      ∃ (A : Type) (mul : A → A → A) (one : A), P.Models A mul one b u ∧
        ∃ x : A, ∀ y : A, mul y x ≠ one ∧ mul x y ≠ one) := by sorry

end OMA.S_mo_408788_c2
