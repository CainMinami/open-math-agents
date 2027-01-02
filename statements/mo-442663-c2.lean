-- corrects: mo-442663
import Mathlib

namespace OMA.S_mo_442663_c2

/-!
MathOverflow 442663. Equip k[M] with the principal lower subspaces of its
group-like basis. Use the regular coaction on A[M] = k[M] ⊗ A, testing
subcomodule stability by all linear slices (each tensor has finite support).
The order acts by raising homogeneous terms. No unit in degree one is
required by the question. For the associated graded construction we specify
when strict inequalities survive translation, so lower terms form an ideal.
-/

open MonoidAlgebra
open scoped TensorProduct
noncomputable section

variable {k M A : Type} [Field k] [Monoid M] [PartialOrder M] [Ring A] [Algebra k A]

def Filtered (F : M → Submodule k A) : Prop :=
  (∀ a, ∃ m, a ∈ F m) ∧ Monotone F ∧
  ∀ m n a b, a ∈ F m → b ∈ F n → a * b ∈ F (m * n)

def series (F : M → Submodule k A) : Submodule k (MonoidAlgebra A M) where
  carrier := {x | ∀ m, x.coeff m ∈ F m}
  zero_mem' := fun m => (F m).zero_mem
  add_mem' := fun hx hy m => (F m).add_mem (hx m) (hy m)
  smul_mem' := fun c _ hx m => (F m).smul_mem c (hx m)

def pieces (R : Submodule k (MonoidAlgebra A M)) (m : M) : Submodule k A :=
  R.comap (MonoidAlgebra.lsingle m)

def flag (k : Type) [Field k] (n : M) : Submodule k (MonoidAlgebra k M) :=
  series (fun m => {
    carrier := {c : k | ¬ m ≤ n → c = 0}
    zero_mem' := fun _ => rfl
    add_mem' := fun hx hy e => by rw [hx e, hy e, add_zero]
    smul_mem' := fun c _ hx e => by rw [hx e, smul_zero] })

def delta (k : Type) [Field k] [Algebra k A] (x : MonoidAlgebra A M) :
    MonoidAlgebra k M ⊗[k] MonoidAlgebra A M :=
  x.coeff.sum fun m a => (single m (1 : k)) ⊗ₜ[k] (single m a)

def Stable (R : Submodule k (MonoidAlgebra A M)) : Prop :=
  ∀ x ∈ R, ∀ φ : Module.Dual k (MonoidAlgebra k M),
    TensorProduct.lid k _ (TensorProduct.map φ LinearMap.id (delta k x)) ∈ R

def Rees (R : Submodule k (MonoidAlgebra A M)) : Prop :=
  Stable R ∧ (∀ x ∈ R, ∀ y ∈ R, x * y ∈ R) ∧
  (∀ a : A, ∃ m, single m a ∈ R) ∧
  ∀ m n : M, single m (1 : k) ∈ flag k n →
    ∀ a : A, single m a ∈ R → single n a ∈ R

def lower (F : M → Submodule k A) (m : M) : Submodule k A :=
  ⨆ i : {i : M // i < m}, F i.val

def relations (F : M → Submodule k A) : Submodule k (series F) :=
  (series (lower F)).comap (series F).subtype

abbrev Gr (F : M → Submodule k A) := (series F) ⧸ relations F

def Associated (F : M → Submodule k A) : Prop :=
  series (lower F) ≤ series F ∧ Stable (series (lower F)) ∧
  ∃ μ : Gr F →ₗ[k] Gr F →ₗ[k] Gr F,
    (∀ x y z, μ (μ x y) z = μ x (μ y z)) ∧
    ∀ x y : series F, ∃ h : x.val * y.val ∈ series F,
      μ ((relations F).mkQ x) ((relations F).mkQ y) =
        (relations F).mkQ ⟨x.val * y.val, h⟩

theorem main :
    ∀ (k M A : Type) [Field k] [Monoid M] [PartialOrder M] [Ring A] [Algebra k A],
    (∀ a b c d : M, a ≤ b → c ≤ d → a * c ≤ b * d) →
    (∀ m n : M, IsGroupLikeElem k (single m 1 : MonoidAlgebra k M) ∧
      (single m (1 : k) ∈ flag k n ↔ m ≤ n)) ∧
    (∀ m n : M, ∀ x ∈ flag k m, ∀ y ∈ flag k n, x * y ∈ flag k (m * n)) ∧
    (∀ R : Submodule k (MonoidAlgebra A M), Rees R →
      Filtered (pieces R) ∧ series (pieces R) = R) ∧
    (∀ F : M → Submodule k A, Filtered F →
      Rees (series F) ∧ pieces (series F) = F ∧
      ((∀ a b c : M, a < b → a * c < b * c ∧ c * a < c * b) → Associated F)) := by sorry

end
end OMA.S_mo_442663_c2
