-- corrects: mo-80532
import Mathlib

/-!
# Maximum graph cut in directed planar graphs

Source: https://mathoverflow.net/questions/80532
Credit: @pankajarm

The source asks whether the maximum directed cut problem (given a digraph, find a vertex set S
with the largest number of arcs going from S to its complement) can be solved in polynomial time
on planar digraphs, or is NP-hard there. The answer in the literature is that it is NP-hard:
M. DeVos and K. Nurse, "A Maximum Linear Arrangement Problem on Directed Graphs",
https://arxiv.org/abs/1810.12277, prove that MaxDiCut is NP-hard for planar digraphs.

What the theorem says. Mathlib has no definition of NP-hardness, so the theorem states the
mathematical content of a hardness proof: a many-one reduction from Independent Set to Maximum
Directed Cut that keeps planarity. Given a digraph A on the vertices Fin n (think of an orientation
of the input graph of Independent Set), `gadget A` adds one pendant arc v → leaf at every vertex v
of out-degree 0 and out(v) - 1 pendant arcs leaf → v at every vertex v of out-degree at least 2.
The theorem proves:
1. if A has a straight-line plane drawing, so has `gadget A`;
2. `gadget A` has at most 2|A| + n arcs (its vertex set is a fixed set of n + n(n+1) labels);
3. for every k: `gadget A` has a directed cut with at least k + offset arcs if and only if A has
   an independent set with at least k vertices, where offset = ∑ over v of (out(v) - 1), with
   truncated subtraction inside the sum. So maxdicut(gadget A) = α(A) + offset;
4. for every set s of original vertices, the best cut of `gadget A` whose trace on the original
   vertices is s has exactly `compensated A s` arcs.

What is not covered. The theorem does not say "NP-hard" and proves nothing about Turing machines
or running times. NP-hardness of planar MaxDiCut follows from it only together with two facts that
are not formalized here: Independent Set is NP-hard on planar graphs (Garey and Johnson), and the
gadget is computable in polynomial time (clear from its definition). The degree bound 15 of DeVos
and Nurse is not treated. Arcs are unweighted.

What the former edition got wrong. It wrote `let offset := ∑ v : Fin n, out A v - 1`, which Lean
reads as (∑ v, out A v) - 1 = |A| - 1 and not as ∑ v, (out A v - 1). With that offset the
threshold equivalence is false (n = 3, arcs 0 → 1 and 2 → 1, k = 2), and the former edition was
disproved for this reason. Here the offset is a definition with the subtraction inside the sum.
The rest of the former statement is kept, except that the part about `compensated`, which does not
depend on k, is stated outside the quantifier over k.

Conventions. A digraph on Fin n is a finite set of ordered pairs. `Planar` means: there is an
injective map of the vertices into the Euclidean plane such that no vertex lies on the segment of
an arc it is not an end of, and two arcs that are neither equal nor reverse to each other meet at
most in common end points. For graphs without loops and multiple edges this is the same as
planarity by Fáry's theorem, which is not formalized here. Vertices of `gadget A` that lie on no
arc are isolated labels. An independent set of A is a set of vertices containing no arc of A with
both ends. The hypothesis that A has no loops and no pair of opposite arcs says that A is an
orientation of a simple graph; the proof uses only the absence of loops, and only in part 1.

Credits. NP-hardness of planar MaxDiCut: DeVos and Nurse, arXiv:1810.12277. The pendant-arc
reduction and its Lean shape are those of the former edition of this problem; the precedence slip
was found by the disproof in pull request 222899 of lefttosolve2/open-math-agents. Claimed here:
the corrected Lean statement and its proof.
-/

namespace OMA.S_mo_80532_c2

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def Planar {V : Type} (A : Finset (V × V)) : Prop :=
  ∃ p : V ↪ Plane,
    (∀ a b c, (a,b) ∈ A → c ≠ a → c ≠ b → p c ∉ segment ℝ (p a) (p b)) ∧
    ∀ a b c d, (a,b) ∈ A → (c,d) ∈ A →
      (a ≠ c ∨ b ≠ d) → (a ≠ d ∨ b ≠ c) →
      ∀ x, x ∈ segment ℝ (p a) (p b) → x ∈ segment ℝ (p c) (p d) →
        (x = p a ∨ x = p b) ∧ (x = p c ∨ x = p d)

def out {n : ℕ} (A : Finset (Fin n × Fin n)) (v : Fin n) : ℕ :=
  (A.filter fun e => e.1 = v).card

abbrev LeafVertex (n : ℕ) := Fin n ⊕ (Fin n × Option (Fin n))

def gadget {n : ℕ} (A : Finset (Fin n × Fin n)) :
    Finset (LeafVertex n × LeafVertex n) :=
  (A.image fun e => (Sum.inl e.1, Sum.inl e.2)) ∪
  ((Finset.univ.filter fun v : Fin n => out A v = 0).image
    fun v => (Sum.inl v, Sum.inr (v, none))) ∪
  ((Finset.univ.filter fun vk : Fin n × Fin n => vk.2.val < out A vk.1 - 1).image
    fun vk => (Sum.inr (vk.1, some vk.2), Sum.inl vk.1))

def cut {n : ℕ} (A : Finset (LeafVertex n × LeafVertex n)) (t : Finset (LeafVertex n)) : ℕ :=
  (A.filter fun e => e.1 ∈ t ∧ e.2 ∉ t).card

def projects {n : ℕ} (s : Finset (Fin n)) (t : Finset (LeafVertex n)) : Prop :=
  ∀ v, Sum.inl v ∈ t ↔ v ∈ s

def compensated {n : ℕ} (A : Finset (Fin n × Fin n)) (s : Finset (Fin n)) : ℕ :=
  (A.filter fun e => e.1 ∈ s ∧ e.2 ∉ s).card +
  (∑ v ∈ s, (1 - out A v)) +
  (∑ v ∈ Finset.univ \ s, (out A v - 1))

def offset {n : ℕ} (A : Finset (Fin n × Fin n)) : ℕ :=
  ∑ v : Fin n, (out A v - 1)

theorem main :
    ∀ (n : ℕ) (A : Finset (Fin n × Fin n)),
  (∀ e ∈ A, e.1 ≠ e.2 ∧ e.swap ∉ A) →
  (Planar A → Planar (gadget A)) ∧
  (gadget A).card ≤ 2 * A.card + n ∧
  (∀ k : ℕ,
    (∃ t : Finset (LeafVertex n), k + offset A ≤ cut (gadget A) t) ↔
     (∃ s : Finset (Fin n), k ≤ s.card ∧ ∀ e ∈ A, e.1 ∉ s ∨ e.2 ∉ s)) ∧
  (∀ s : Finset (Fin n),
    (∃ t : Finset (LeafVertex n), projects s t ∧ cut (gadget A) t = compensated A s) ∧
    (∀ t : Finset (LeafVertex n), projects s t → cut (gadget A) t ≤ compensated A s)) := by
  sorry

end OMA.S_mo_80532_c2
