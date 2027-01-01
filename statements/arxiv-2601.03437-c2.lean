-- corrects: arxiv-2601.03437
import Mathlib

/-!
# Colmenarejo–Mayers quantum k-Bruhat equivalences: degree 2, n = 2, and n = 3

Source: https://arxiv.org/abs/2601.03437

Laura Colmenarejo and Nicholas Mayers, *The quantum k-Bruhat order* (v1),
Theorem 6.3, Proposition 6.4, Theorem 7.1, Conjecture 7.7, and Figure 15.

Credit: @kumagi
Credit: @yhay81

The parent statement `arxiv-2601.03437` reproduces Figure 15 literally as
`shortRelations`, which omits two degree-2 zero relation orbits from
Theorem 6.3 (namely `[(2,1), (1,0)]` from Theorem 6.3(v) and `[(1,0), (3,2)]`
from Theorem 6.3(vi)). This corrected edition retains all parent definitions
verbatim, introduces `shortRelationsC2`, `BaseRelationC2`, and `GeneratedC2`
adding those two missing Theorem 6.3 generators, and states:

- Theorem 6.3 in full for all `n ≥ 2` and `a, b, c, d < n` with `a ≠ b, c ≠ d`:
  `Equivalent n (some [(c, d), (a, b)]) none ↔ IsDeg2Zero a b c d`, together
  with derivability in `GeneratedC2 n`.
- Proposition 6.4 in full for all `n ≥ 4` and `a < b < c < d < n`: all six
  degree-2 commutation equivalences in both `Equivalent n` and `GeneratedC2 n`.
- Full completeness of `GeneratedC2 n` (Conjecture 7.7 with the two omitted
  Theorem 6.3 generators included) for `n = 2` and `n = 3`, across all valid
  operators `u, v : Operator` of arbitrary length.
- Both omitted Figure 15 witnesses (`[(2,1), (1,0)]` at `n = 3` and
  `[(1,0), (3,2)]` at `n = 4`) are equivalent to `none` yet not derivable in
  the original `Generated`.

Not covered: completeness and soundness of `GeneratedC2 n` for `n ≥ 4`
(including the arbitrary-degree families `longZero` and `longNonzero` of
Theorem 7.1 for `d ≥ 0`) and the remaining degree-3 and degree-4
characterizations in Section 6.
-/

namespace OMA.S_arxiv_2601_03437_c2

abbrev Word := List (ℕ × ℕ)
abbrev Operator := Option Word
abbrev State (n : ℕ) := Equiv.Perm (Fin n) × (Fin n → ℕ)

def Word.Valid (n : ℕ) (w : Word) : Prop :=
  ∀ g ∈ w, g.1 < n ∧ g.2 < n ∧ g.1 ≠ g.2

def Operator.Valid (n : ℕ) : Operator → Prop
  | none => True
  | some w => w.Valid n

def actLetter {n : ℕ} (k : ℕ) (letter : ℕ × ℕ) (state : State n) : Option (State n) :=
  if ha : letter.1 < n then
    if hb : letter.2 < n then
      let a : Fin n := ⟨letter.1, ha⟩
      let b : Fin n := ⟨letter.2, hb⟩
      let (w, exponent) := state
      let i := w.symm a
      let j := w.symm b
      let next := Equiv.swap a b * w
      if i.val < k ∧ k ≤ j.val then
        if a < b ∧ (∀ t : Fin n, i < t → t < j → ¬ (a < w t ∧ w t < b)) then
          some (next, exponent)
        else if b < a ∧ (∀ t : Fin n, i < t → t < j → b < w t ∧ w t < a) then
          some (next, fun t => exponent t + if i ≤ t ∧ t < j then 1 else 0)
        else none
      else none
    else none
  else none

def act {n : ℕ} (k : ℕ) : Operator → State n → Option (State n)
  | none, _ => none
  | some w, s => w.foldr (fun letter value => value.bind (actLetter k letter)) (some s)

def Equivalent (n : ℕ) (w v : Operator) : Prop :=
  ∀ (k : ℕ), 0 < k → k < n → ∀ state : State n, act k w state = act k v state

def shortRelations : List (ℕ × Word × Operator) :=
  [ (4, [(0,1),(2,3)], some [(2,3),(0,1)]),
    (4, [(0,3),(1,2)], some [(1,2),(0,3)]),
    (4, [(0,2),(2,3),(1,2)], some [(1,2),(0,1),(1,3)]),
    (3, [(1,2),(0,1),(1,0)], some [(0,2),(2,0),(1,2)]),
    (4, [(1,3),(0,2)], none),
    (3, [(0,2),(0,1)], none),
    (2, [(0,1),(0,1)], none),
    (3, [(1,2),(0,1),(1,2)], none),
    (4, [(1,3),(0,1),(2,0)], none) ]

def shortRelationsC2 : List (ℕ × Word × Operator) :=
  shortRelations ++
  [ (3, [(2,1),(1,0)], none),
    (4, [(1,0),(3,2)], none) ]

def adjacent (start count : ℕ) : Word :=
  ((List.range' start count).map (fun i => (i, i + 1))).reverse

inductive BaseRelation : ℕ → Word → Operator → Prop
  | short {m l r} : (m, l, r) ∈ shortRelations → BaseRelation m l r
  | longZero (d : ℕ) :
      BaseRelation (d + 4) ([(d + 1, d + 3)] ++ adjacent 0 (d + 1) ++ [(d + 2, 0)]) none
  | longNonzero (d : ℕ) :
      BaseRelation (d + 4)
        ([(d + 2, 0)] ++ adjacent 0 (d + 2) ++ [(d + 3, 0)])
        (some ([(d + 3, 0)] ++ adjacent 1 (d + 2) ++ [(d + 3, 1)]))

inductive BaseRelationC2 : ℕ → Word → Operator → Prop
  | short {m l r} : (m, l, r) ∈ shortRelationsC2 → BaseRelationC2 m l r
  | longZero (d : ℕ) :
      BaseRelationC2 (d + 4) ([(d + 1, d + 3)] ++ adjacent 0 (d + 1) ++ [(d + 2, 0)]) none
  | longNonzero (d : ℕ) :
      BaseRelationC2 (d + 4)
        ([(d + 2, 0)] ++ adjacent 0 (d + 2) ++ [(d + 3, 0)])
        (some ([(d + 3, 0)] ++ adjacent 1 (d + 2) ++ [(d + 3, 1)]))

def transform (m shift : ℕ) (horizontal vertical : Bool)
    (embed : ℕ → ℕ) (w : Word) : Word :=
  let rotate (i : ℕ) := (i + shift) % m
  let label (i : ℕ) := embed (if horizontal then m - 1 - rotate i else rotate i)
  let word := w.map (fun g =>
    if horizontal then (label g.2, label g.1) else (label g.1, label g.2))
  if vertical then word.reverse else word

def inContext (before after : Word) (word : Operator) : Operator :=
  word.map (fun w => before ++ w ++ after)

inductive Generated (n : ℕ) : Operator → Operator → Prop
  | refl (w : Operator) : Generated n w w
  | symm {u v : Operator} : Generated n u v → Generated n v u
  | trans {u v w : Operator} : Generated n u v → Generated n v w → Generated n u w
  | context {u v : Operator} (before after : Word) :
      before.Valid n → after.Valid n → Generated n u v →
      Generated n (inContext before after u) (inContext before after v)
  | relation {m l r} (h : BaseRelation m l r) (shift : ℕ) (horizontal vertical : Bool)
      (embed : ℕ → ℕ) :
      StrictMonoOn embed (Set.Iio m) → (∀ i < m, embed i < n) →
      Generated n (some (transform m shift horizontal vertical embed l))
        (r.map (transform m shift horizontal vertical embed))

inductive GeneratedC2 (n : ℕ) : Operator → Operator → Prop
  | refl (w : Operator) : GeneratedC2 n w w
  | symm {u v : Operator} : GeneratedC2 n u v → GeneratedC2 n v u
  | trans {u v w : Operator} : GeneratedC2 n u v → GeneratedC2 n v w → GeneratedC2 n u w
  | context {u v : Operator} (before after : Word) :
      before.Valid n → after.Valid n → GeneratedC2 n u v →
      GeneratedC2 n (inContext before after u) (inContext before after v)
  | relation {m l r} (h : BaseRelationC2 m l r) (shift : ℕ) (horizontal vertical : Bool)
      (embed : ℕ → ℕ) :
      StrictMonoOn embed (Set.Iio m) → (∀ i < m, embed i < n) →
      GeneratedC2 n (some (transform m shift horizontal vertical embed l))
        (r.map (transform m shift horizontal vertical embed))

def IsDeg2Zero (a b c d : ℕ) : Prop :=
  (a = c ∧ c < b ∧ b = d) ∨ (b = d ∧ d < a ∧ a = c) ∨
  (a < d ∧ d < c ∧ c < b) ∨ (c < b ∧ b < a ∧ a < d) ∨
  (a < c ∧ c < b ∧ b = d) ∨ (a < d ∧ d < b ∧ b = c) ∨
  (a = c ∧ c < d ∧ d < b) ∨ (a = d ∧ d < c ∧ c < b) ∨
  (c < a ∧ a < b ∧ b = d) ∨ (c < b ∧ b < a ∧ a = d) ∨
  (a = c ∧ c < b ∧ b < d) ∨ (b = c ∧ c < a ∧ a < d) ∨
  (b = d ∧ d < c ∧ c < a) ∨ (d < b ∧ b < a ∧ a = c) ∨
  (d = b ∧ b < a ∧ a < c) ∨ (b < d ∧ d < c ∧ c = a) ∨
  (a < c ∧ c < b ∧ b < d) ∨ (b < c ∧ c < a ∧ a < d) ∨
  (a < d ∧ d < b ∧ b < c) ∨ (b < d ∧ d < a ∧ a < c) ∨
  (c < a ∧ a < d ∧ d < b) ∨ (c < b ∧ b < d ∧ d < a) ∨
  (d < a ∧ a < c ∧ c < b) ∨ (d < b ∧ b < c ∧ c < a) ∨
  (a < b ∧ b = d ∧ d < c) ∨ (b < a ∧ a = c ∧ c < d) ∨
  (b < a ∧ a = d ∧ d < c) ∨ (d < c ∧ c = a ∧ a < b) ∨
  (c < d ∧ d = b ∧ b < a) ∨ (d < c ∧ c = b ∧ b < a) ∨
  (d < c ∧ c < b ∧ b < a) ∨ (b < a ∧ a < d ∧ d < c)

theorem main :
    (∀ n : ℕ, 2 ≤ n → ∀ a b c d : ℕ, a < n → b < n → c < n → d < n → a ≠ b → c ≠ d →
      (Equivalent n (some [(c, d), (a, b)]) none ↔ IsDeg2Zero a b c d) ∧
      (IsDeg2Zero a b c d → GeneratedC2 n (some [(c, d), (a, b)]) none)) ∧
    (∀ n : ℕ, 4 ≤ n → ∀ a b c d : ℕ, a < b → b < c → c < d → d < n →
      (Equivalent n (some [(d, c), (a, b)]) (some [(a, b), (d, c)]) ∧
       GeneratedC2 n (some [(d, c), (a, b)]) (some [(a, b), (d, c)])) ∧
      (Equivalent n (some [(d, a), (c, b)]) (some [(c, b), (d, a)]) ∧
       GeneratedC2 n (some [(d, a), (c, b)]) (some [(c, b), (d, a)])) ∧
      (Equivalent n (some [(d, a), (b, c)]) (some [(b, c), (d, a)]) ∧
       GeneratedC2 n (some [(d, a), (b, c)]) (some [(b, c), (d, a)])) ∧
      (Equivalent n (some [(c, d), (b, a)]) (some [(b, a), (c, d)]) ∧
       GeneratedC2 n (some [(c, d), (b, a)]) (some [(b, a), (c, d)])) ∧
      (Equivalent n (some [(a, b), (c, d)]) (some [(c, d), (a, b)]) ∧
       GeneratedC2 n (some [(a, b), (c, d)]) (some [(c, d), (a, b)])) ∧
      (Equivalent n (some [(a, d), (b, c)]) (some [(b, c), (a, d)]) ∧
       GeneratedC2 n (some [(a, d), (b, c)]) (some [(b, c), (a, d)]))) ∧
    (∀ u v : Operator, u.Valid 2 → v.Valid 2 → (Equivalent 2 u v ↔ GeneratedC2 2 u v)) ∧
    (∀ u v : Operator, u.Valid 3 → v.Valid 3 → (Equivalent 3 u v ↔ GeneratedC2 3 u v)) ∧
    (Equivalent 3 (some [(2, 1), (1, 0)]) none ∧ ¬ Generated 3 (some [(2, 1), (1, 0)]) none) ∧
    (Equivalent 4 (some [(1, 0), (3, 2)]) none ∧ ¬ Generated 4 (some [(1, 0), (3, 2)]) none) := by
  sorry

end OMA.S_arxiv_2601_03437_c2
