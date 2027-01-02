-- corrects: mo-301381-c2
import Mathlib

/-!
# Output-polynomial enumeration of klatsches

Source: https://mathoverflow.net/questions/301381

The counts in the question use neither the all-singleton partition nor the
one-block partition. The follow-up under the answer permits the all-singleton
partition. The pair condition alone permits both. Two Boolean parameters select
which partitions are allowed. This gives the enumeration for the examples, the
follow-up, and the literal pair condition. The empty set has no one-block
partition. On a singleton the two partitions coincide, so the unique partition
is allowed only if both parameters permit it.

As in mo-301381-c2, a partition is encoded by the off-diagonal part of its
equivalence relation. The search assigns a round to each unordered pair and
tests isomorphism by all vertex permutations. The count charges one unit per
candidate and one per attempted permutation comparison. Each such operation
takes polynomial time in the number of vertices. The search tree for assigning
rounds has depth at most n², every branch reaches a candidate, and lookup and
extension of a color table take polynomial time per node. The same polynomial
bound per generated permutation applies to the permutation search. The theorem
bounds total work by a polynomial in the input size and number of output
representatives.
-/
namespace OMA.S_mo_301381_c3

abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Round (n : ℕ) := Finset (Edge n)
abbrev Schedule (n : ℕ) := Finset (Round n)
abbrev Code (n : ℕ) := Bool × (Edge n → Edge n)

variable {n : ℕ}

def Meets (r : Round n) (i j : Fin n) : Prop := i = j ∨ (i,j) ∈ r

instance (r : Round n) (i j : Fin n) : Decidable (Meets r i j) := by
  unfold Meets
  infer_instance

def ValidRound (r : Round n) : Prop :=
  (∀ i : Fin n, (i,i) ∉ r) ∧
  (∀ i j : Fin n, Meets r i j → Meets r j i) ∧
  (∀ i j k : Fin n, Meets r i j → Meets r j k → Meets r i k)

instance (r : Round n) : Decidable (ValidRound r) := by
  unfold ValidRound
  infer_instance

def Once (K : Schedule n) (i j : Fin n) : Prop :=
  ∃ r ∈ K, (i,j) ∈ r ∧ ∀ s ∈ K, (i,j) ∈ s → s = r

instance (K : Schedule n) (i j : Fin n) : Decidable (Once K i j) := by
  unfold Once
  refine @Finset.decidableExistsAndFinset _ K _ (fun r => ?_)
  exact @instDecidableAnd _ _ inferInstance Finset.decidableDforallFinset

def IsKlatsch (K : Schedule n) : Prop :=
  (∀ r ∈ K, ValidRound r) ∧ ∀ i j : Fin n, i ≠ j → Once K i j

instance (K : Schedule n) : Decidable (IsKlatsch K) := by
  unfold IsKlatsch
  exact @instDecidableAnd _ _ Finset.decidableDforallFinset inferInstance

def relabel (σ : Equiv.Perm (Fin n)) (K : Schedule n) : Schedule n :=
  K.image fun r => r.image fun e => (σ e.1, σ e.2)

def Iso (K L : Schedule n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), relabel σ K = L

def key (i j : Fin n) : Edge n := (min i j, max i j)

def edges (n : ℕ) : Round n := Finset.univ.filter fun e => e.1 ≠ e.2

def Admissible (allowDiscrete allowSingleBlock : Bool) (K : Schedule n) : Prop :=
  IsKlatsch K ∧
    (allowDiscrete = false → ∅ ∉ K) ∧
    (allowSingleBlock = false → n ≠ 0 → edges n ∉ K)

instance (d b : Bool) (K : Schedule n) : Decidable (Admissible d b K) := by
  unfold Admissible
  infer_instance

def row (c : Edge n → Edge n) (e : Edge n) : Round n :=
  (edges n).filter fun p => c (key p.1 p.2) = c (key e.1 e.2)

def decode (x : Code n) : Schedule n :=
  let K := (edges n).image (row x.2)
  if x.1 then insert ∅ K else K

def positions (n : ℕ) : List (Edge n) :=
  ((List.finRange (n*n)).map finProdFinEquiv.symm).filter fun p => p.1 < p.2

def tables : List (Edge n) → List (Edge n → Edge n)
  | [] => [id]
  | e :: es => (tables es).flatMap fun f =>
      (e :: (es.map f).dedup).map fun t => Function.update f e t

def inputs (n : ℕ) : List (Code n) :=
  (tables (positions n)).flatMap fun f => [(false, f), (true, f)]

def tests (K : Schedule n) (rs : List (Schedule n)) : List Bool :=
  rs.flatMap fun L => (permsOfList (List.finRange n)).map fun σ => decide (relabel σ K = L)

/-- Count candidate checks and all permutation comparisons, including failures. -/
def scan (d b : Bool) : List (Code n) → List (Schedule n) × ℕ
  | [] => ([], 0)
  | x :: xs =>
    let (rs, w) := scan d b xs
    let K := decode x
    if Admissible d b K then
      let bs := tests K rs
      (if true ∈ bs then rs else K :: rs, w + 1 + bs.length)
    else (rs, w + 1)

def generate (d b : Bool) (n : ℕ) := scan d b (inputs n)

theorem main : ∀ allowDiscrete allowSingleBlock : Bool,
    (∀ n : ℕ,
      (∀ K ∈ (generate allowDiscrete allowSingleBlock n).1,
        Admissible allowDiscrete allowSingleBlock K) ∧
      (generate allowDiscrete allowSingleBlock n).1.Pairwise (fun K L => ¬ Iso K L) ∧
      (∀ K : Schedule n, Admissible allowDiscrete allowSingleBlock K →
        ∃! L, L ∈ (generate allowDiscrete allowSingleBlock n).1 ∧ Iso K L)) ∧
    (∀ n : ℕ, 128 ≤ n →
      (generate allowDiscrete allowSingleBlock n).2 ≤
        (generate allowDiscrete allowSingleBlock n).1.length ^ 256) := by
  sorry

end OMA.S_mo_301381_c3
