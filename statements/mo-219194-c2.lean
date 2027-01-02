-- corrects: mo-219194
import Mathlib

/-!
# Construction of Large Irregular LDPC Matrices via Cyclic Protograph Lifting

Given prescribed row weights `r : Fin m0 → ℕ` and column weights `c : Fin n0 → ℕ`
with balanced total weight `E = ∑ i, r i = ∑ j, c j`, we construct a base bipartite
multigraph (protograph) with `E` edges and lift it by an arbitrary factor `L ≥ 1`
using cyclic shifts `a : Fin E → ZMod L` to form an `(m0 * L) × (n0 * L)` binary
matrix `liftedMatrix r c hbal L a`.

We establish:
1. Exact weight-fraction preservation and column-overlap bound (≤ 1, i.e. no 4-cycles)
   whenever `a` satisfies the algebraic admissibility condition `ShiftAdmissible`.
2. A uniform randomized construction guarantee: a uniformly random shift assignment
   `a : Fin E → ZMod L` is admissible with probability at least `1 - K / L`, tending
   to `1` as `L → ∞`.
3. A computable sequential greedy construction `greedyShifts` (with at most `B`
   forbidden shifts at each step, so a sequential randomized version also has at
   least `L - B` valid choices per edge) that produces an admissible shift vector
   for every `L > B`.
4. Direct instantiation to the question's irregular distribution
   (`v_2 = 7/10, v_3 = 3/10, h_4 = 2/5, h_5 = 3/5`), including `n = 10^5, m = n/2`
   (`L = 10000`), where uniform random lifting succeeds with probability `> 95%` and
   greedy lifting works for every `L ≥ 29`.

Source: https://mathoverflow.net/questions/219194
-/

namespace OMA.S_mo_219194_c2

open Matrix

/-- Cumulative sum of weights up to index `i` (inclusive). -/
def prefixSum {k : ℕ} (f : Fin k → ℕ) (i : Fin k) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j => j ≤ i), f j

/-- Assign each half-edge `e : Fin (∑ i, f i)` to its vertex in `Fin k`. -/
def assignIndex {k : ℕ} (f : Fin k → ℕ) (e : Fin (∑ i, f i)) : Fin k :=
  match (List.finRange k).find? (fun i => e.val < prefixSum f i) with
  | some i => i
  | none =>
      ⟨0, Nat.pos_of_ne_zero fun hk => by
        subst hk
        exact Fin.elim0 e⟩

/-- Row endpoint of base edge `e` in the protograph. -/
def baseRow {m0 : ℕ} (r : Fin m0 → ℕ) (e : Fin (∑ i, r i)) : Fin m0 :=
  assignIndex r e

/-- Column endpoint of base edge `e` in the protograph. -/
def baseCol {m0 n0 : ℕ} (r : Fin m0 → ℕ) (c : Fin n0 → ℕ)
    (hbal : ∑ i, r i = ∑ j, c j) (e : Fin (∑ i, r i)) : Fin n0 :=
  assignIndex c (Fin.cast hbal e)

/-- The `(m0 * L) × (n0 * L)` binary matrix obtained by `L`-fold cyclic shift lifting
of the protograph `(baseRow r, baseCol r c hbal)` with shifts `a`. -/
def liftedMatrix {m0 n0 : ℕ} (r : Fin m0 → ℕ) (c : Fin n0 → ℕ)
    (hbal : ∑ i, r i = ∑ j, c j) (L : ℕ) [NeZero L]
    (a : Fin (∑ i, r i) → ZMod L) :
    Matrix (Fin m0 × ZMod L) (Fin n0 × ZMod L) ℕ :=
  fun p q =>
    if ∃ e : Fin (∑ i, r i),
        baseRow r e = p.1 ∧ baseCol r c hbal e = q.1 ∧ p.2 = q.2 + a e
    then 1 else 0

/-- Algebraic admissibility condition on cyclic shifts ensuring no parallel-edge
collisions (exact degree preservation) and no 4-cycles (column overlap ≤ 1). -/
def ShiftAdmissible {m0 n0 : ℕ} (r : Fin m0 → ℕ) (c : Fin n0 → ℕ)
    (hbal : ∑ i, r i = ∑ j, c j) (L : ℕ) [NeZero L]
    (a : Fin (∑ i, r i) → ZMod L) : Prop :=
  (∀ e1 e2 : Fin (∑ i, r i),
      e1 ≠ e2 →
      baseRow r e1 = baseRow r e2 →
      baseCol r c hbal e1 = baseCol r c hbal e2 →
      a e1 ≠ a e2) ∧
  (∀ e1 e2 e3 e4 : Fin (∑ i, r i),
      baseRow r e1 = baseRow r e2 →
      baseRow r e3 = baseRow r e4 →
      baseCol r c hbal e1 = baseCol r c hbal e3 →
      baseCol r c hbal e2 = baseCol r c hbal e4 →
      e1 ≠ e2 → e1 ≠ e3 → e4 ≠ e2 → e4 ≠ e3 →
      a e1 + a e4 ≠ a e2 + a e3)

/-- Maximum row weight of the base profile. -/
def maxRowWeight {m0 : ℕ} (r : Fin m0 → ℕ) : ℕ :=
  Finset.univ.sup r

/-- Maximum column weight of the base profile. -/
def maxColWeight {n0 : ℕ} (c : Fin n0 → ℕ) : ℕ :=
  Finset.univ.sup c

/-- Failure-rate numerator bound `K` for uniform random cyclic lifting. -/
def uniformFailureBound {m0 n0 : ℕ} (r : Fin m0 → ℕ) (c : Fin n0 → ℕ) : ℕ :=
  let rmax := maxRowWeight r
  let cmax := maxColWeight c
  let dmin := min rmax cmax
  (∑ i, r i) * (dmin - 1) * (1 + (rmax - 1) * (cmax - 1))

/-- Per-step forbidden-shift bound `B` for sequential greedy / random lifting. -/
def sequentialForbiddenBound {m0 n0 : ℕ} (r : Fin m0 → ℕ) (c : Fin n0 → ℕ) : ℕ :=
  let rmax := maxRowWeight r
  let cmax := maxColWeight c
  let dmin := min rmax cmax
  2 * (dmin - 1) + 2 * (dmin - 1) ^ 2 + (rmax - 1) * (cmax - 1) * (dmin - 1)

/-- Shifts forbidden for edge `k` given already chosen shifts `prev` on edges `< k`. -/
def forbiddenShifts {m0 n0 : ℕ} (r : Fin m0 → ℕ) (c : Fin n0 → ℕ)
    (hbal : ∑ i, r i = ∑ j, c j) (L : ℕ) [NeZero L]
    {k : ℕ} (hk : k < ∑ i, r i) (prev : Fin k → ZMod L) : Finset (ZMod L) :=
  let ek : Fin (∑ i, r i) := ⟨k, hk⟩
  let parallel : Finset (Fin k) :=
    Finset.univ.filter (fun e =>
      baseRow r ⟨e.val, lt_trans e.isLt hk⟩ = baseRow r ek ∧
      baseCol r c hbal ⟨e.val, lt_trans e.isLt hk⟩ = baseCol r c hbal ek)
  let bad1 : Finset (ZMod L) :=
    Finset.univ.filter (fun x => ∃ e ∈ parallel, 2 * x = 2 * prev e)
  let bad2 : Finset (ZMod L) :=
    Finset.univ.filter (fun x =>
      ∃ e2 ∈ parallel, ∃ e3 ∈ parallel, e2 ≠ e3 ∧ 2 * x = prev e2 + prev e3)
  let bad3 : Finset (ZMod L) :=
    Finset.univ.filter (fun x =>
      ∃ e2 e3 e4 : Fin k,
        baseRow r ⟨e2.val, lt_trans e2.isLt hk⟩ = baseRow r ek ∧
        baseCol r c hbal ⟨e3.val, lt_trans e3.isLt hk⟩ = baseCol r c hbal ek ∧
        baseRow r ⟨e4.val, lt_trans e4.isLt hk⟩ = baseRow r ⟨e3.val, lt_trans e3.isLt hk⟩ ∧
        baseCol r c hbal ⟨e4.val, lt_trans e4.isLt hk⟩ = baseCol r c hbal ⟨e2.val, lt_trans e2.isLt hk⟩ ∧
        e4 ≠ e2 ∧ e4 ≠ e3 ∧
        x = prev e2 + prev e3 - prev e4)
  bad1 ∪ bad2 ∪ bad3

/-- Select the first shift in `ZMod L` outside `bad` (defaulting to `0` if none exists). -/
def firstAllowed (L : ℕ) [NeZero L] (bad : Finset (ZMod L)) : ZMod L :=
  match (List.finRange L).find? (fun i : Fin L => (i.val : ZMod L) ∉ bad) with
  | some i => (i.val : ZMod L)
  | none => 0

/-- Sequential greedy construction of shifts on the first `k` edges. -/
def greedyPrefix {m0 n0 : ℕ} (r : Fin m0 → ℕ) (c : Fin n0 → ℕ)
    (hbal : ∑ i, r i = ∑ j, c j) (L : ℕ) [NeZero L] :
    (k : ℕ) → k ≤ ∑ i, r i → (Fin k → ZMod L)
  | 0, _ => Fin.elim0
  | k + 1, hk =>
      let prev := greedyPrefix r c hbal L k (Nat.le_of_succ_le hk)
      let x := firstAllowed L (forbiddenShifts r c hbal L hk prev)
      Fin.snoc prev x

/-- Complete sequential greedy shift assignment for all `E = ∑ i, r i` edges. -/
def greedyShifts {m0 n0 : ℕ} (r : Fin m0 → ℕ) (c : Fin n0 → ℕ)
    (hbal : ∑ i, r i = ∑ j, c j) (L : ℕ) [NeZero L] :
    Fin (∑ i, r i) → ZMod L :=
  greedyPrefix r c hbal L (∑ i, r i) le_rfl

/-- Row weight profile from the question example: `h_4 = 2/5, h_5 = 3/5`. -/
def exampleRows : Fin 5 → ℕ := ![4, 4, 5, 5, 5]

/-- Column weight profile from the question example: `v_2 = 7/10, v_3 = 3/10`. -/
def exampleCols : Fin 10 → ℕ := ![2, 2, 2, 2, 2, 2, 2, 3, 3, 3]

/-- Validity of a binary matrix with prescribed row/column weight distributions
and column overlap at most 1. -/
def IsValidLiftedLDPC {m0 n0 : ℕ} (r : Fin m0 → ℕ) (c : Fin n0 → ℕ)
    (L : ℕ) [NeZero L]
    (H : Matrix (Fin m0 × ZMod L) (Fin n0 × ZMod L) ℕ) : Prop :=
  (∀ p q, H p q = 0 ∨ H p q = 1) ∧
  (∀ p, (∑ q, H p q) = r p.1) ∧
  (∀ q, (∑ p, H p q) = c q.1) ∧
  (∀ w : ℕ,
      (Finset.univ.filter (fun p : Fin m0 × ZMod L => (∑ q, H p q) = w)).card =
        L * (Finset.univ.filter (fun i : Fin m0 => r i = w)).card) ∧
  (∀ w : ℕ,
      (Finset.univ.filter (fun q : Fin n0 × ZMod L => (∑ p, H p q) = w)).card =
        L * (Finset.univ.filter (fun j : Fin n0 => c j = w)).card) ∧
  (∀ q1 q2 : Fin n0 × ZMod L, q1 ≠ q2 → (∑ p, H p q1 * H p q2) ≤ 1)

open Classical in
theorem main :
    (∀ {m0 n0 : ℕ} (r : Fin m0 → ℕ) (c : Fin n0 → ℕ)
        (hbal : ∑ i, r i = ∑ j, c j) (L : ℕ) [NeZero L]
        (a : Fin (∑ i, r i) → ZMod L),
        ShiftAdmissible r c hbal L a →
        IsValidLiftedLDPC r c L (liftedMatrix r c hbal L a)) ∧
    (∀ {m0 n0 : ℕ} (r : Fin m0 → ℕ) (c : Fin n0 → ℕ)
        (hbal : ∑ i, r i = ∑ j, c j) (L : ℕ) [NeZero L],
        ((Finset.univ.filter (ShiftAdmissible r c hbal L)).card : ℝ) /
            (Fintype.card (Fin (∑ i, r i) → ZMod L) : ℝ) ≥
          1 - (uniformFailureBound r c : ℝ) / (L : ℝ)) ∧
    (∀ {m0 n0 : ℕ} (r : Fin m0 → ℕ) (c : Fin n0 → ℕ)
        (hbal : ∑ i, r i = ∑ j, c j) (L : ℕ) [NeZero L]
        {k : ℕ} (hk : k < ∑ i, r i) (prev : Fin k → ZMod L),
        (forbiddenShifts r c hbal L hk prev).card ≤ sequentialForbiddenBound r c) ∧
    (∀ {m0 n0 : ℕ} (r : Fin m0 → ℕ) (c : Fin n0 → ℕ)
        (hbal : ∑ i, r i = ∑ j, c j) (L : ℕ) [NeZero L],
        sequentialForbiddenBound r c < L →
        ShiftAdmissible r c hbal L (greedyShifts r c hbal L) ∧
        IsValidLiftedLDPC r c L (liftedMatrix r c hbal L (greedyShifts r c hbal L))) ∧
    (∃ hbal : ∑ i, exampleRows i = ∑ j, exampleCols j,
      (∀ (L : ℕ) [NeZero L], 29 ≤ L →
        IsValidLiftedLDPC exampleRows exampleCols L
          (liftedMatrix exampleRows exampleCols hbal L
            (greedyShifts exampleRows exampleCols hbal L))) ∧
      ((Finset.univ.filter (ShiftAdmissible exampleRows exampleCols hbal 10000)).card : ℝ) /
          (Fintype.card (Fin (∑ i, exampleRows i) → ZMod 10000) : ℝ) > 95 / 100) := by
  sorry

end OMA.S_mo_219194_c2
