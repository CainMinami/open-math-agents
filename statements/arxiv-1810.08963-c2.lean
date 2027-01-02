-- corrects: arxiv-1810.08963
import Mathlib

/-!
Semigroup-valued metric spaces, https://arxiv.org/abs/1810.08963 (Matěj Konečný).

Question (Conjecture 1): "Every primitive strong amalgamation class of complete edge-labelled graphs with finitely many labels
is in fact a class of semigroup-valued metric spaces", for an archimedean partially ordered commutative semigroup on the
set of labels (up to further forbidden cycles and Henson constraints).

Partial answer, the converse direction for linearly ordered label sets: let L be a finite non-empty set of labels
with a linear order and an operation making it a partially ordered commutative semigroup. Then
(1) the class of all finite L-valued metric spaces is a strong amalgamation class;
(2) this class is primitive if and only if L is archimedean.
So every archimedean linearly ordered semigroup does give a class of the kind the conjecture is about, and a
non-archimedean one never does. Not covered: the conjecture itself, that every primitive strong amalgamation
class arises from a semigroup; here nothing is proved about classes not given by a semigroup.
Part (1) is the shortest path completion, known for linear orders from Conant and from Hubička, Konečný, Nešetřil; (2) is
close to Section 4 of the thesis, which relates maximal archimedean subsemigroups to definable equivalences; we did not
check whether it is stated in this form in the literature.

Modelling: a space on a set B of points is a symmetric label function d on pairs of distinct points with
d x z ≤ d x y + d y z for distinct x, y, z (values d x x are ignored). Strong amalgamation: two spaces on B1 and B2 that
agree on B1 ∩ B2 extend to one space on B1 ∪ B2, with no points identified. Primitivity: in the limit structure the
invariant equivalence relations are unions of labels, so the class is primitive when no set S of labels other than the
empty and the full one makes "x = y or d x y ∈ S" transitive on every space of the class.
The parent only checked the worked example S = {1, 3, 4, 6, 7} of the thesis.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_1810_08963_c2

/-- `op` and the order of `L` form a partially ordered commutative semigroup (Definition 1.1). -/
structure IsPOSemigroup {L : Type} [LinearOrder L] (op : L → L → L) : Prop where
  comm : ∀ a b, op a b = op b a
  assoc : ∀ a b c, op (op a b) c = op a (op b c)
  le_op : ∀ a b, a ≤ op a b
  mono : ∀ a b c, b ≤ c → op a b ≤ op a c

/-- `d` is an `L`-valued metric on the point set `B` (Definition 1.2). -/
def IsMetricOn {L V : Type} [LinearOrder L] (op : L → L → L) (B : Set V) (d : V → V → L) : Prop :=
  (∀ x ∈ B, ∀ y ∈ B, x ≠ y → d x y = d y x) ∧
  ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x ≠ y → y ≠ z → x ≠ z → d x z ≤ op (d x y) (d y z)

/-- The finite `L`-valued metric spaces form a strong amalgamation class. -/
def StrongAmalgamation {L : Type} [LinearOrder L] (op : L → L → L) : Prop :=
  ∀ (V : Type) [Finite V] (B₁ B₂ : Set V) (d₁ d₂ : V → V → L), B₁ ∪ B₂ = Set.univ →
    IsMetricOn op B₁ d₁ → IsMetricOn op B₂ d₂ →
    (∀ x ∈ B₁ ∩ B₂, ∀ y ∈ B₁ ∩ B₂, x ≠ y → d₁ x y = d₂ x y) →
    ∃ d : V → V → L, IsMetricOn op Set.univ d ∧
      (∀ x ∈ B₁, ∀ y ∈ B₁, x ≠ y → d x y = d₁ x y) ∧
      (∀ x ∈ B₂, ∀ y ∈ B₂, x ≠ y → d x y = d₂ x y)

/-- The class of finite `L`-valued metric spaces is primitive. -/
def Primitive {L : Type} [LinearOrder L] (op : L → L → L) : Prop :=
  ∀ S : Set L, (∀ (V : Type) [Finite V] (d : V → V → L), IsMetricOn op Set.univ d →
      ∀ x y z, x ≠ y → y ≠ z → x ≠ z → d x y ∈ S → d y z ∈ S → d x z ∈ S) →
    S = ∅ ∨ S = Set.univ

/-- `times op a n` is the sum of `n + 1` copies of `a`. -/
def times {L : Type} (op : L → L → L) (a : L) : ℕ → L
  | 0 => a
  | n + 1 => op (times op a n) a

/-- `L` is archimedean: every label is below some multiple of every other label. -/
def Archimedean {L : Type} [LinearOrder L] (op : L → L → L) : Prop :=
  ∀ a b, ∃ n, b ≤ times op a n

theorem main : ∀ (L : Type) [LinearOrder L] [Finite L] [Nonempty L] (op : L → L → L), IsPOSemigroup op →
    StrongAmalgamation op ∧ (Primitive op ↔ Archimedean op) := by sorry

end OMA.S_arxiv_1810_08963_c2
