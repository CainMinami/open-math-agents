-- corrects: mo-434874
import Mathlib

/-!
# Colimits of symmetric groups

Ulrich Pennig, https://mathoverflow.net/questions/434874/colimits-of-symmetric-groups

Q1. The strictly diagonal limit is the group Π of periodic block permutations
of ℤ. We specify exactly which permutations occur, including the alignment
of the blocks, and give the universal property in groups.

Q2. We compute the stabilization M∞ of the nerve M of the groupoid in the
question, as in McDuff–Segal, *Homology fibrations and the "group-completion"
theorem*, Example (iv). For n > 1 its skeleton has objects k with automorphism
groups S_(n^k). Tensoring on the left by Fin n gives the shift below. Its
simplicial colimit is ℤ × BΠ, with the comparison on every copy of M specified.
The maps are inclusions up to isomorphism, so this is the simplicial model
for the telescope used in group completion. For n = 1 the skeleton has one
object and stabilization is constant. The telescope calculation does not
identify the telescope itself with ΩBM or assert a sphere localization theorem.
-/

namespace OMA.S_mo_434874_c2

open Equiv CategoryTheory

abbrev Stage (n k : ℕ) := Perm (Fin (n ^ k))

def blocks (n k : ℕ) : Fin n × Fin (n ^ k) ≃ Fin (n ^ (k+1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ' n k).symm)

/-- Cartesian product with the identity, in coordinates given by e. -/
def copies {A B C : Type} (e : A × B ≃ C) : Perm B →* Perm C where
  toFun σ := e.permCongr (prodCongr (Equiv.refl A) σ)
  map_one' := by
    ext x
    obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective x
    simp
  map_mul' σ τ := by
    ext x
    obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective x
    simp

def phi (n k : ℕ) : Stage n k →* Stage n (k+1) := copies (blocks n k)

/-- A simplex of the nerve of a one-object groupoid. An edge i → j
is recorded also for i > j, where it is forced to be the inverse. -/
structure Simplex (G : Type) [Group G] (V : Type) where
  edge : V → V → G
  comp : ∀ i j l, edge j l * edge i j = edge i l

def Simplex.push {G H V : Type} [Group G] [Group H] (f : G →* H)
    (x : Simplex G V) : Simplex H V where
  edge i j := f (x.edge i j)
  comp i j l := by rw [← map_mul, x.comp]

abbrev Vert (d : SimplexCategoryᵒᵖ) := Fin (d.unop.len + 1)

/-- Nerve of a skeletal groupoid with isotropy groups G i. -/
def classifying {I : Type} (G : I → Type) [∀ i, Group (G i)] : SSet.{0} where
  obj d := Σ i, Simplex (G i) (Vert d)
  map f := ↾fun x ↦ ⟨x.1, fun i j ↦ x.2.edge (f.unop.toOrderHom i) (f.unop.toOrderHom j),
    fun _ _ _ ↦ x.2.comp _ _ _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def onNerve {I J : Type} {G : I → Type} {H : J → Type}
    [∀ i, Group (G i)] [∀ j, Group (H j)]
    (u : I → J) (f : ∀ i, G i →* H (u i)) : classifying G ⟶ classifying H where
  app _ := ↾fun x ↦ ⟨u x.1, x.2.push (f x.1)⟩
  naturality _ _ _ := rfl

/-- Universal property of the colimit of M → M → ... in simplicial sets. -/
def Stabilization {M T : SSet.{0}} (s : M ⟶ M) (c : ℕ → (M ⟶ T)) : Prop :=
  (∀ t, s ≫ c (t+1) = c t) ∧
  ∀ (X : SSet.{0}) (a : ℕ → (M ⟶ X)), (∀ t, s ≫ a (t+1) = a t) →
    ∃! b : T ⟶ X, ∀ t, c t ≫ b = a t

def tensorStep (n : ℕ) : classifying (Stage n) ⟶ classifying (Stage n) :=
  onNerve Nat.succ (phi n)

def compareAt {n : ℕ} {P : Type} [Group P] (ι : ∀ k, Stage n k →* P)
    (t : ℕ) : classifying (Stage n) ⟶ classifying (fun _ : ℤ ↦ P) :=
  onNerve (fun k : ℕ ↦ (k : ℤ) - t) ι

theorem main :
    ∀ (n : ℕ) [NeZero n], ∃ (P : Subgroup (Perm ℤ)) (ι : ∀ k, Stage n k →* P),
      (∀ k (σ : Stage n k) (q : ℤ) (i : Fin (n ^ k)),
        (ι k σ : Perm ℤ) (q * (n : ℤ)^k + i) = q * (n : ℤ)^k + (σ i : ℕ)) ∧
      (∀ k, Function.Injective (ι k)) ∧
      (∀ g : P, ∃ k σ, ι k σ = g) ∧
      (∀ k σ, ι (k+1) (phi n k σ) = ι k σ) ∧
      (∀ (H : Type) [Group H] (f : ∀ k, Stage n k →* H),
        (∀ k σ, f (k+1) (phi n k σ) = f k σ) →
        ∃! b : P →* H, ∀ k σ, b (ι k σ) = f k σ) ∧
      (1 < n → Stabilization (tensorStep n) (compareAt ι)) ∧
      (n = 1 → Stabilization (𝟙 (classifying (fun _ : Unit ↦ Stage n 0)))
        (fun _ ↦ onNerve (H := fun _ : Unit ↦ ↥P) id (fun _ ↦ ι 0))) := by
  sorry

end OMA.S_mo_434874_c2
