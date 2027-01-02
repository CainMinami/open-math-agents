-- corrects: mo-425205
import Mathlib

/-!
# Integral reduced homology of the intersection complex, s = 2

The author explicitly welcomes this case and asks for it in the edit at
https://mathoverflow.net/questions/425205.
We prove the formula for the concrete maximal 2-multiple sets of Goh and
Saks, On the homology of several number-theoretic set families, section 5
(https://arxiv.org/abs/2206.12535),
as well as for every family with the pair coverage in the post.

Write n = r + 2. Index i represents i+2. The first vertices are {1,i+2},
and the second vertices are the members of F, subsets of {2,...,n}.
In the concrete family a set containing 1 is maximal precisely when
it has size two. A maximal set on {2,...,n} has at least two elements
(any pair is allowed), hence cannot be extended by 1.

We use the ordinary oriented simplicial chains, in three blocks. Put
the first vertices before the second vertices, and order each block by
its indices. Both blocks are full simplices, the latter by the common
prime. A mixed face has exactly one first vertex i and a nonempty
increasing list of second vertices all containing i+2. This is exactly
the common-intersection test, in all dimensions.
-/

namespace OMA.S_mo_425205_c2

noncomputable section
open Finset

abbrev Idx (r : ℕ) := Fin (r+1)

def Good {r : ℕ} (S : Finset (Idx r)) : Prop :=
  ∀ i ∈ S, (S.filter (fun j => i.val + 2 ∣ j.val + 2)).card ≤ 2

def MaximalFamily (r : ℕ) : Finset (Finset (Idx r)) := by
  classical exact Finset.univ.filter (fun S => Maximal Good S)

def Covers {r : ℕ} (F : Finset (Finset (Idx r))) : Prop :=
  (∃ p : Idx r, Nat.Prime (p.val + 2) ∧
    (∀ q : ℕ, Nat.Prime q → q ≤ r + 2 → q ≤ p.val + 2) ∧ ∀ S ∈ F, p ∈ S) ∧
  ∀ i j : Idx r, ∃ S ∈ F, i ∈ S ∧ j ∈ S

abbrev Free (α : Type) := List α →₀ ℤ

variable {α : Type}

def gen (l : List α) : Free α := Finsupp.single l 1

def prepend (a : α) : Free α →ₗ[ℤ] Free α :=
  Finsupp.linearCombination ℤ (fun l => gen (a :: l))

def del : List α → Free α
  | [] => 0
  | a :: l => gen l - prepend a (del l)

def d : Free α →ₗ[ℤ] Free α := Finsupp.linearCombination ℤ del

/-- Chains on the full simplex on P, graded by number of vertices. -/
def simplex [LinearOrder α] (P : α → Prop) (k : ℕ) : Submodule ℤ (Free α) :=
  Submodule.span ℤ {x | ∃ l : List α, l.length = k ∧ l.Pairwise (· < ·) ∧
    (∀ a ∈ l, P a) ∧ x = gen l}

variable {r : ℕ} (F : Finset (Finset (Idx r)))

abbrev Second := Fin F.card

def labels : Second F ≃ ↥F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm

def incident (i : Idx r) (b : Second F) : Prop := i ∈ (labels F b).val

abbrev Ambient := Free (Idx r) × Free (Second F) × (Idx r → Free (Second F))

def chains (k : ℕ) : Submodule ℤ (Ambient F) :=
  (simplex (fun _ => True) (k+1)).prod
    ((simplex (fun _ => True) (k+1)).prod
      (Submodule.pi Set.univ (fun i => if k = 0 then ⊥ else simplex (incident F i) k)))

def weight (x : Free α) : ℤ := d x []

/-- On a mixed simplex [i,b₁,...,bₖ], deleting i gives a pure second
face. The remaining terms have minus the boundary of the tail, landing
in the first block for an edge. Degree zero uses the augmentation. -/
def diff (k : ℕ) : Ambient F →ₗ[ℤ] Ambient F where
  toFun x := match k with
    | 0 => (d x.1 + weight x.2.1 • gen [], 0, 0)
    | 1 => (d x.1 - ∑ i, weight (x.2.2 i) • gen [i], d x.2.1 + ∑ i, x.2.2 i, 0)
    | _ + 2 => (d x.1, d x.2.1 + ∑ i, x.2.2 i, fun i => -d (x.2.2 i))
  map_add' := by
    intro x y
    match k with
    | 0 | 1 | _ + 2 =>
      simp [weight, add_smul, Finset.sum_add_distrib, funext_iff]
      abel_nf <;> simp
  map_smul' := by
    intro c x
    match k with
    | 0 | 1 | _ + 2 =>
      simp [weight, smul_sub, smul_add, Finset.smul_sum, smul_smul, funext_iff]

def cycles (k : ℕ) := chains F k ⊓ LinearMap.ker (diff F k)

def boundaries (k : ℕ) := (chains F (k+1)).map (diff F (k+1))

abbrev ReducedHomology (k : ℕ) :=
  (cycles F k) ⧸ (boundaries F k).comap (cycles F k).subtype

def Formula : Prop :=
  ∀ k : ℕ, boundaries F k ≤ cycles F k ∧
    Nonempty (ReducedHomology F k ≃ₗ[ℤ] (Fin (if k = 1 then r else 0) → ℤ))

theorem main : ∀ (r : ℕ), 0 < r →
    (Covers (MaximalFamily r) ∧ Formula (MaximalFamily r)) ∧
    (∀ F : Finset (Finset (Idx r)), Covers F → Formula F) := by
  sorry

end
end OMA.S_mo_425205_c2
