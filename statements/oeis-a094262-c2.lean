-- corrects: oeis-a094262
import Mathlib

/-!
# A094262: the set-labelled trees of the entry's name are counted by the parent's triangle

Source: https://oeis.org/A094262 (OEIS Foundation, CC BY-SA 4.0)
Credit: @pankajarm (former edition: statements/oeis-a094262.lean on upstream main by @xor2k; its
definitions stirling2, fwd, diag, T, u, z, P, R are copied word for word, and its theorem,
Copeland's raising operator, is kept here as conjunct (i)).

**The entry.** A094262 (André F. Labossière, Jun 01 2004; name changed by Peter Bala, Jun 16 2016,
and by Andrew Howroyd, Mar 28 2025), offset 1, read on oeis.org on 2027-01-01. Name: Triangle read
by rows: T(n,k) is the number of rooted trees with k nodes which are disjoint sets of labels with
union {1..n}. If a node has an empty set of labels then it must have at least two children.
Original name (kept in a comment): the p-th row contains T(i,p) for i = 1..2p-1, where
Sum_{i=1..2p-1} T(i,p) * C(n-p,i-1) generates S2(n, n-p+1) (Stirling numbers of the second kind).
Data: 1; 1, 2, 1; 1, 6, 12, 10, 3; 1, 14, 61, 124, 131, 70, 15; ...
Copeland (Jun 12 2015): apparently R = (u+z)^2 * z * d/dz is a raising operator for the bivariate
row polynomials P(n,u,z), with P(0,u,z) = z.

**The former edition.** It defines T(n,k) by the original name only (the coefficient of
binomial(N - 1, k - 1) in Stirling2(N + n - 1, N), as a forward difference) and says in its
docstring that the current name, the rooted trees, is not used. It proves Copeland's claim for
those coefficients. That the trees of the name are counted by this triangle is stated in the entry
(Howroyd's name and e.g.f.) but is not in that edition.

**The objects.** A tree of the name is a finite rooted tree, children unordered, each node carrying
a set of labels (possibly empty), the label sets pairwise disjoint with union {1..n}, and every node
with the empty label set having at least two children. Two such trees are the same when they are
isomorphic as rooted trees with their label sets. Such a tree is encoded here by the family of the
label sets of its subtrees (for a node v, the union of the labels at v and at all descendants of
v). This is a standard one-to-one encoding:
* every leaf carries a nonempty set (it has no children), so every subtree set is nonempty; a
  node's subtree set strictly contains the subtree set of each child (the node has labels of its
  own, or it has at least two children, whose subtree sets are disjoint and nonempty); so distinct
  nodes give distinct sets, and the family has exactly k members for a tree with k nodes;
* two subtree sets are nested or disjoint, and the root gives {1..n};
* conversely, from a family H of nonempty subsets of {1..n} that contains {1..n} and whose members
  are pairwise nested or disjoint, the tree is recovered: the nodes are the members, the parent of
  a member is the smallest member strictly containing it, and the labels at a member are its
  elements that lie in no smaller member. A member whose labels are all in smaller members is the
  union of its children, and since it differs from each child it has at least two of them.
So `IsTreeFamily n H` below says that H is the family of subtree label sets of a tree of the name,
and `treeCount n k` is the number of such families with k members, that is, the number of trees of
the name with labels {1..n} and k nodes.

**What is stated.** (i) The theorem of the former edition (Copeland's raising operator for the
coefficients T), unchanged. (ii) For every n >= 1 and every k, the number of trees of the name with
k nodes equals T n k, the coefficient of the former edition (0 outside 1 <= k <= 2n-1). (iii) The
original name's formula for the tree counts: for n >= 1 and N >= 1,
Stirling2(N + n - 1, N) = Sum_{k=1..2n-1} treeCount n k * binomial(N - 1, k - 1); with N = n' - p + 1
and n = p this is the original Sum_{i} T(i,p) * C(n'-p, i-1) = S2(n', n'-p+1). (The entry's
comment by Bala writes binomial(N - n, k - 1); the former edition explains why the data force
binomial(N - 1, k - 1).)
-/

namespace OMA.S_oeis_a094262_c2

open Polynomial

/-- Stirling numbers of the second kind. -/
def stirling2 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * stirling2 n (k + 1) + stirling2 n k

/-- `fwd k g m` is the k-th forward difference of g at m. -/
def fwd : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, g => g
  | k + 1, g => fwd k (fun m => g (m + 1) - g m)

/-- The n-th diagonal N -> Stirling2(N + n - 1, N), written as a function of m = N - 1. -/
def diag (n : ℕ) (m : ℕ) : ℤ := stirling2 (m + n) (m + 1)

/-- A094262: the coefficient of binomial(N - 1, k - 1) in Stirling2(N + n - 1, N), row n >= 1,
column 1 <= k <= 2n-1 (0 outside the row). -/
def T (n k : ℕ) : ℤ := if 1 ≤ k ∧ k ≤ 2 * n - 1 then fwd (k - 1) (diag n) 0 else 0

/-- The variable u of ℤ[u][z]. -/
noncomputable def u : Polynomial (Polynomial ℤ) := C X

/-- The variable z of ℤ[u][z]. -/
noncomputable def z : Polynomial (Polynomial ℤ) := X

/-- Copeland's P(n,u,z): the homogeneous polynomial with the coefficients of row n + 1. -/
noncomputable def P (n : ℕ) : Polynomial (Polynomial ℤ) :=
  ∑ k ∈ Finset.Icc 1 (2 * n + 1), (T (n + 1) k : Polynomial (Polynomial ℤ)) * u ^ (2 * n + 1 - k) * z ^ k

/-- Copeland's raising operator R = (u+z)^2 * z * d/dz. -/
noncomputable def R (p : Polynomial (Polynomial ℤ)) : Polynomial (Polynomial ℤ) :=
  (u + z) ^ 2 * z * derivative p

/-- H is the family of subtree label sets of a rooted tree of the entry's name with labels
{1..n}: it contains {1..n} (the root), its members are nonempty subsets of {1..n}, and any two
members are nested or disjoint (see the module docstring for the correspondence). -/
def IsTreeFamily (n : ℕ) (H : Finset (Finset ℕ)) : Prop :=
  Finset.Icc 1 n ∈ H ∧
  (∀ X ∈ H, X.Nonempty ∧ X ⊆ Finset.Icc 1 n) ∧
  (∀ X ∈ H, ∀ Y ∈ H, X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y)

/-- The number of rooted trees of the entry's name with labels {1..n} and k nodes, counted by
their families of subtree label sets (a tree with k nodes has exactly k such sets). -/
noncomputable def treeCount (n k : ℕ) : ℕ :=
  {H : Finset (Finset ℕ) | IsTreeFamily n H ∧ H.card = k}.ncard

/-- (i) Copeland's raising operator (the former edition's theorem); (ii) the tree counts of the
entry's name equal the former edition's coefficients T; (iii) the original name's Stirling
formula for the tree counts. -/
theorem main :
    (P 0 = z ∧ ∀ n : ℕ, R (P n) = P (n + 1)) ∧
    (∀ n k : ℕ, 1 ≤ n → (treeCount n k : ℤ) = T n k) ∧
    (∀ n N : ℕ, 1 ≤ n → 1 ≤ N →
      (stirling2 (N + n - 1) N : ℤ) =
        ∑ k ∈ Finset.Icc 1 (2 * n - 1), (treeCount n k : ℤ) * (Nat.choose (N - 1) (k - 1) : ℤ)) := by
  sorry

end OMA.S_oeis_a094262_c2
