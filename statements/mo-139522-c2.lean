-- corrects: mo-139522
import Mathlib

/-!
# An interruptible grouping algorithm for graph bijections
https://mathoverflow.net/questions/139522

Label both graphs on V. Put the nonisolated source vertices in an ordered work
list (extra vertices are fine). Start with any bijection p. At a node, p is
frozen off s. For the next vertex a the possible images are p x for x in s.
Try a list of cheap permutation recipes, e.g. [Equiv.swap] for
isolated vertices or twins, then swaps of isomorphic components. A recipe
need not be trusted. Check adjacency and the frozen images before pruning.
Merge successful choices into the branch a. Use one recipe list per depth.
Appending levels to the plan keeps earlier choices and coarsens the partition.
The remaining isolated source vertices cost one leaf for all completions.

The executable part is walk. Its callback receives one representative and
its multiplicity per leaf. Neither the specification's sum over permutations
nor its fiber counts are used by the traversal. The budget is the number of
levels prepared so far. For a level with k recipes there are at most
2 |V| k candidate checks per internal node. Each check uses at most |V|
fixed-image and |V|² adjacency tests, apart from recipe and permutation
evaluation. We bound both the total candidate checks and the number of
tree nodes in terms of actual outputs. No optimal classification is required.

For n vertices, m active sources and c targets covering all edge endpoints,
the empty plan emits n!/(n-m)! representatives. Arrange p so that the first b
active sources point to distinct isolated targets. Just trying a swap at
each of these b levels gives at most (c+1)^b (n-b)!/(n-m)! representatives.
In particular, for b=m this bound is independent of the total vertex count.
-/
namespace OMA.S_mo_139522_c2
open Equiv Finset
variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Recipe (V : Type) := V → V → Perm V

def Related (A B : SimpleGraph V) (q r : Perm V) : Prop :=
  ∃ u v : Perm V, (∀ i j, A.Adj (u i) (u j) ↔ A.Adj i j) ∧
    (∀ i j, B.Adj (v i) (v j) ↔ B.Adj i j) ∧ r = v * q * u

variable (B : SimpleGraph V) [DecidableRel B.Adj]

def pick (s : Finset V) (p : Perm V) (a x : V) :
    List (Recipe V) → Option (Perm V) × ℕ
  | [] => (none, 0)
  | d :: ds =>
    let g := d (p x) (p a)
    if g (p x) = p a ∧ (∀ i, i ∉ s → g (p i) = p i) ∧
        (∀ i j, B.Adj (g i) (g j) ↔ B.Adj i j) then (some g, 1)
    else
      let r := pick s p a x ds
      (r.1, r.2 + 1)

abbrev Plan (V : Type) := List (List (Recipe V))
variable (L : Plan V)
def hit (s : Finset V) (p : Perm V) (a x : V) :=
  if x = a then none else (pick B s p a x (L.headD [])).1

def dest (s : Finset V) (p : Perm V) (a x : V) :=
  if (hit B L s p a x).isSome then a else x

def branches (s : Finset V) (p : Perm V) (a : V) :=
  s.filter fun x => dest B L s p a x = x

def mult (s : Finset V) (p : Perm V) (a y : V) :=
  if y = a then (s.filter fun x => dest B L s p a x = a).card else 1

def child (p : Perm V) (a x : V) := p * swap a x

def reprOf (L : Plan V) : List V → Finset V → Perm V → Perm V → Perm V
  | [], _, p, _ => p
  | a :: t, s, p, q =>
    let x := p.symm (q a)
    reprOf L.tail t (s.erase a) (child p a (dest B L s p a x))
      ((hit B L s p a x).getD 1 * q)

def mass (L : Plan V) : List V → Finset V → Perm V → Perm V → ℕ
  | [], s, _, _ => s.card.factorial
  | a :: t, s, p, r =>
    let x := p.symm (r a)
    mult B L s p a x * mass L.tail t (s.erase a) (child p a x) r

def walk (L : Plan V) {M : Type} [AddCommMonoid M] (emit : Perm V → ℕ → M) :
    List V → Finset V → Perm V → ℕ → M
  | [], s, p, w => emit p (w * s.card.factorial)
  | a :: t, s, p, w =>
    ∑ x ∈ branches B L s p a,
      walk L.tail emit t (s.erase a) (child p a x) (w * mult B L s p a x)

def nodes (L : Plan V) : List V → Finset V → Perm V → ℕ
  | [], _, _ => 1
  | a :: t, s, p => 1 + ∑ x ∈ branches B L s p a, nodes L.tail t (s.erase a) (child p a x)

/- One scan for branches and one for the multiplicity of the center.
   No candidate is tried for the center itself. -/
def checks (L : Plan V) : List V → Finset V → Perm V → ℕ
  | [], _, _ => 0
  | a :: t, s, p =>
    2 * (∑ x ∈ s.erase a, (pick B s p a x (L.headD [])).2) +
      ∑ x ∈ branches B L s p a, checks L.tail t (s.erase a) (child p a x)

def reps (t : List V) (p : Perm V) :=
  univ.filter fun q => reprOf B L t univ p q = q

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (A B : SimpleGraph V)
    [DecidableRel B.Adj] (t : List V) (_ : t.Nodup)
    (_ : ∀ i, i ∉ t → ∀ j, ¬ A.Adj i j) (p : Perm V) (L K : Plan V),
    let R := reprOf B L t univ p
    let W := mass B L t univ p
    let P := reps B L t p
    (∀ q, R q ∈ P ∧ Related A B q (R q)) ∧
    (∀ r ∈ P, 0 < W r ∧ W r = (univ.filter fun q => R q = r).card) ∧
    (∀ (M : Type) [AddCommMonoid M] (emit : Perm V → ℕ → M),
      walk B L emit t univ p 1 = ∑ r ∈ P, emit r (W r)) ∧
    (∑ r ∈ P, W r) = (Fintype.card V).factorial ∧
    (∀ (M : Type) [AddCommMonoid M] (f : Perm V → M),
      (∀ q r, Related A B q r → f q = f r) →
      (∑ q, f q) = walk B L (fun r n => n • f r) t univ p 1) ∧
    nodes B L t univ p ≤ (t.length + 1) * P.card ∧
    checks B L t univ p ≤ 2 * Fintype.card V * (L.map List.length).sum * P.card ∧
    (reps B [] t p).card * (Fintype.card V - t.length).factorial =
      (Fintype.card V).factorial ∧
    (∀ (C : Finset V), (∀ i, i ∉ C → ∀ j, ¬ B.Adj i j) →
      ∀ u v : List V, t = u ++ v → (∀ i ∈ u, p i ∉ C) →
        (reps B (List.replicate u.length [swap]) t p).card *
          (Fintype.card V - t.length).factorial ≤
        (C.card + 1) ^ u.length * (Fintype.card V - u.length).factorial) ∧
    (let T := reprOf B (L ++ K) t univ p
     let Q := reps B (L ++ K) t p
     (∀ q, T (R q) = T q) ∧ Q ⊆ P ∧ Q.card ≤ P.card ∧
     (R ≠ T → Q.card < P.card) ∧
     (∀ a tail, t = a :: tail → ∀ x ∈ branches B L univ p a,
       x ∉ branches B (L ++ K) univ p a → Q.card < P.card)) := by sorry
end OMA.S_mo_139522_c2
