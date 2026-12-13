import Mathlib

/-!
# The coordinate predual of the real James tree space

Source: https://mathoverflow.net/questions/458609
Credit: @czm111111

Coordinates at level k are indexed by all binary strings of length k,
including the root at level zero. A segment follows one branch on a
half-open interval of levels. Disjointness is tested at the nodes,
not just on the branch names. Energy at most one is the usual JT ball
test by finite families of pairwise disjoint segments.

Use the sequence model of B. A functional is given by its coefficients
on the tree. Its norm is the supremum of its absolute pairings with
unit tests truncated at arbitrary finite levels. Indeed the level
projections are contractions and finite vectors are dense in JT.
The closure of the coordinate functionals is precisely boundedness
of this supremum together with uniform decay of the finite tails.
This uses no arbitrary extension of a functional from a dense subspace.

The first answer gives the norm as a limit of finite convex programs.
At depth n only levels below n occur, the constraints involve only
segments ending by n, and one maximizes the signed pairing.
The second is the finite scalar criterion for a sequence equivalent
to the unit vector basis of real l2. We prove this for every
infinite dimensional linear subspace, even before closure. In a
closed subspace the equivalent sequence spans a copy of l2.
-/

namespace OMA.S_mo_458609

open Finset Filter Topology

abbrev Branch := ℕ → Bool
abbrev Word (n : ℕ) := Fin n → Bool
abbrev VectorT := ∀ n : ℕ, Word n → ℝ

def pref (b : Branch) (n : ℕ) : Word n := fun i => b i.val

structure Seg where
  path : Branch
  lo : ℕ
  hi : ℕ

def Apart {ι : Type} (s : ι → Seg) : Prop :=
  ∀ i j k, (s i).lo ≤ k → k < (s i).hi → (s j).lo ≤ k → k < (s j).hi →
    pref (s i).path k = pref (s j).path k → i = j

def total (x : VectorT) (s : Seg) : ℝ :=
  ∑ k ∈ Ico s.lo s.hi, x k (pref s.path k)

def Energy (x : VectorT) (r : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (s : ι → Seg), Apart s → ∑ i, total x (s i) ^ 2 ≤ r

def pair (y x : VectorT) (l n : ℕ) : ℝ :=
  ∑ k ∈ Ico l n, ∑ b : Word k, y k b * x k b

def values (y : VectorT) : Set ℝ :=
  {r | ∃ n x, Energy x 1 ∧ r = |pair y x 0 n|}

noncomputable def dual (y : VectorT) : ℝ := sSup (values y)

def Predual (y : VectorT) : Prop :=
  BddAbove (values y) ∧
  ∀ ε : ℝ, 0 < ε → ∃ l : ℕ, ∀ i ≥ l, ∀ n x, Energy x 1 → |pair y x i n| ≤ ε

noncomputable def program (y : VectorT) (n : ℕ) : ℝ :=
  sSup {r | ∃ x : VectorT, r = pair y x 0 n ∧
    ∀ {ι : Type} [Fintype ι] (s : ι → Seg), Apart s → (∀ i, (s i).hi ≤ n) →
      ∑ i, total x (s i) ^ 2 ≤ 1}

theorem main :
    (∀ y, Predual y → Tendsto (program y) atTop (𝓝 (dual y))) ∧
    (∀ E : Submodule ℝ VectorT, (∀ y ∈ E, Predual y) → ¬ FiniteDimensional ℝ E →
      ∃ y : ℕ → VectorT, (∀ i, y i ∈ E) ∧
        ∀ (n : ℕ) (c : ℕ → ℝ), ∑ i ∈ range n, (c i) ^ 2 = 1 →
          1 / 128 ≤ dual (∑ i ∈ range n, c i • y i) ∧
          dual (∑ i ∈ range n, c i • y i) ≤ 4) := by
  sorry

end OMA.S_mo_458609
