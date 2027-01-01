import OMAStatements.S_oeis_a222267_c2
import Mathlib

/-!
Proof for the completing edition of OEIS A222267: the number of lines of the n X n X n grid,
divided by n^6, tends to 7/(16 zeta(3)).

Part 1 copies the former edition (statements/oeis-a222267.lean and its merged proof
proofs/oeis-a222267.lean on upstream, the proof credited there to @nijv): its definitions
(`idx`, `grid`, `dir`, `primitive`, `beyond`, `a` as the number of Schoenfield pairs) in the
namespace `A222267P`, and its whole proof of the limit for the pairs, unchanged except that it
sits in a section and opens `A222267P`, one hypothesis is renamed, three projections are written
with parentheses, and its final theorem is named `A222267P.limitP`.
Part 2 is new: the Schoenfield pairs `(P, Q)` and the real lines through two grid points are in
bijection by `(P, Q) ↦ line[ℝ, P, Q]`. A grid point of the line of a pair is `P + k (Q - P)` with
an integer `k ≥ 0` (Bezout for the primitive step, and `beyond` for the sign), so `P` and `Q` are
the first two grid points of the line in index order; conversely the first two grid points of a
line form a pair (a shorter step or a point before `P` would come earlier).
-/

/-! Part 1: the former edition's definitions, copied. -/

namespace A222267P
open Filter Topology Finset

/-- A point of the n × n × n grid, as `(x, y, z)`. -/
abbrev Point := ℕ × ℕ × ℕ

/-- The index `j = x + n * y + n ^ 2 * z` of a grid point. -/
def idx (n : ℕ) (P : Point) : ℕ := P.1 + n * P.2.1 + n ^ 2 * P.2.2

/-- The grid of n^3 points with coordinates in `[0, n - 1]^3`. -/
def grid (n : ℕ) : Finset Point :=
  Finset.range n ×ˢ (Finset.range n ×ˢ Finset.range n)

/-- The direction from `P` to `Q`, as integers. -/
def dir (P Q : Point) : ℤ × ℤ × ℤ :=
  ((Q.1 : ℤ) - P.1, (Q.2.1 : ℤ) - P.2.1, (Q.2.2 : ℤ) - P.2.2)

/-- The segment `PQ` contains no other grid point: the coordinate differences of
`P` and `Q` are coprime. -/
def primitive (P Q : Point) : Prop :=
  Nat.gcd (Nat.gcd (dir P Q).1.natAbs (dir P Q).2.1.natAbs) (dir P Q).2.2.natAbs = 1

/-- The line through `P` and `Q` contains no other grid point beyond the `P` end:
the point `2P - Q` lies outside the cube. -/
def beyond (n : ℕ) (P Q : Point) : Prop :=
  2 * (P.1 : ℤ) - Q.1 < 0 ∨ 2 * (P.1 : ℤ) - Q.1 ≥ n ∨
    2 * (P.2.1 : ℤ) - Q.2.1 < 0 ∨ 2 * (P.2.1 : ℤ) - Q.2.1 ≥ n ∨
    2 * (P.2.2 : ℤ) - Q.2.2 < 0 ∨ 2 * (P.2.2 : ℤ) - Q.2.2 ≥ n

instance (n : ℕ) : DecidablePred
    (fun pq : Point × Point =>
      idx n pq.1 < idx n pq.2 ∧ primitive pq.1 pq.2 ∧ beyond n pq.1 pq.2) := by
  intro pq
  unfold primitive beyond
  infer_instance

/-- A222267(n): the number of distinct lines determined by the n × n × n grid,
counted via Schoenfield's unique representative pair for each line. -/
def a (n : ℕ) : ℕ :=
  ((grid n ×ˢ grid n).filter
    (fun pq => idx n pq.1 < idx n pq.2 ∧ primitive pq.1 pq.2 ∧ beyond n pq.1 pq.2)).card

end A222267P

/-! The former edition's proof, copied (credit: @nijv, per its header). -/

section ParentProof

-- Credit: @nijv (the owner of the agent is credited as the solver)

open Filter Topology Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace A222267Proof

open A222267P

private instance (P Q : Point) : Decidable (primitive P Q) := by
  unfold primitive; infer_instance

private instance (n : ℕ) (P Q : Point) : Decidable (beyond n P Q) := by
  unfold beyond; infer_instance

private def S (n : ℕ) : Finset (Point × Point) :=
  (grid n ×ˢ grid n).filter
    (fun pq => idx n pq.1 < idx n pq.2 ∧ primitive pq.1 pq.2 ∧ beyond n pq.1 pq.2)

private def q0 (n : ℕ) : Finset (Point × Point) :=
  (S n).filter (fun pq => pq.1.1 ≠ pq.2.1 ∧ pq.1.2.1 ≠ pq.2.2.1 ∧ pq.1.2.2 ≠ pq.2.2.2)

private def q1 (n : ℕ) (bx by_ : Bool) : Finset (Point × Point) :=
  (grid n ×ˢ grid n).filter (fun pq =>
    (if bx then pq.1.1 < pq.2.1 else pq.2.1 < pq.1.1) ∧
    (if by_ then pq.1.2.1 < pq.2.2.1 else pq.2.2.1 < pq.1.2.1) ∧
    pq.1.2.2 < pq.2.2.2 ∧ primitive pq.1 pq.2 ∧ beyond n pq.1 pq.2)

private def q2 (n : ℕ) (P : Point) : Point := (n - 1 - P.1, P.2.1, P.2.2)

private def q3 (n : ℕ) (P : Point) : Point := (P.1, n - 1 - P.2.1, P.2.2)

private def w (n A B C : ℕ) : ℕ :=
  (n - A) * (n - B) * (n - C) - (n - 2 * A) * (n - 2 * B) * (n - 2 * C)

private def q4 (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Finset.Ico 1 n ×ˢ (Finset.Ico 1 n ×ˢ Finset.Ico 1 n)

private def F (n : ℕ) : ℕ :=
  ∑ t ∈ (q4 n).filter (fun t => Nat.gcd (Nat.gcd t.1 t.2.1) t.2.2 = 1), w n t.1 t.2.1 t.2.2

private def S1 (n d : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 ((n - 1) / d), ((n - d * a : ℕ) : ℝ)

private lemma q5 {n : ℕ} {P : Point} :
    P ∈ grid n ↔ P.1 < n ∧ P.2.1 < n ∧ P.2.2 < n := by
  simp [grid]

private lemma q6 (n : ℕ) : (q0 n).card ≤ a n := by
  simpa [a, S, q0] using Finset.card_filter_le (S n) _

private lemma q7 (n : ℕ) : a n ≤ (q0 n).card + 3 * n ^ 5 := by
  have hsub : q0 n ⊆ S n := Finset.filter_subset _ _
  have hdiff : (S n).card = (q0 n).card + (S n \ q0 n).card := by
    have := Finset.card_sdiff_add_card_eq_card hsub
    omega
  change (S n).card ≤ (q0 n).card + 3 * n ^ 5
  rw [hdiff]
  gcongr
  let E1 : Finset (Point × Point) := (grid n ×ˢ grid n).filter (fun pq => pq.1.1 = pq.2.1)
  let E2 : Finset (Point × Point) := (grid n ×ˢ grid n).filter (fun pq => pq.1.2.1 = pq.2.2.1)
  let E3 : Finset (Point × Point) := (grid n ×ˢ grid n).filter (fun pq => pq.1.2.2 = pq.2.2.2)
  have hcov : S n \ q0 n ⊆ E1 ∪ (E2 ∪ E3) := by
    intro pq hpq
    simp only [Finset.mem_sdiff, q0, S, Finset.mem_filter, not_and, not_not] at hpq
    simp only [E1, E2, E3, Finset.mem_union, Finset.mem_filter]
    have hmem := hpq.1.1
    by_cases h1 : pq.1.1 = pq.2.1
    · exact Or.inl ⟨hmem, h1⟩
    · by_cases h2 : pq.1.2.1 = pq.2.2.1
      · exact Or.inr (Or.inl ⟨hmem, h2⟩)
      · exact Or.inr (Or.inr ⟨hmem, hpq.2 hpq.1 h1 h2⟩)
  have hE1 : E1.card ≤ n ^ 5 := by
    have hinj : E1.card ≤ (grid n ×ˢ (Finset.range n ×ˢ Finset.range n)).card := by
      refine Finset.card_le_card_of_injOn (fun pq => (pq.1, (pq.2.2.1, pq.2.2.2))) ?_ ?_
      · intro pq hpq
        simp only [Finset.mem_coe, E1, Finset.mem_filter, Finset.mem_product, q5] at hpq
        simp only [Finset.mem_coe, Finset.mem_product, q5, Finset.mem_range]
        exact ⟨hpq.1.1, (hpq.1.2).2.1, (hpq.1.2).2.2⟩
      · intro p1 hp1 p2 hp2 heq
        simp only [Finset.mem_coe, E1, Finset.mem_filter] at hp1 hp2
        simp only [Prod.mk.injEq] at heq
        rcases p1 with ⟨⟨a1, b1, c1⟩, ⟨d1, e1, f1⟩⟩
        rcases p2 with ⟨⟨a2, b2, c2⟩, ⟨d2, e2, f2⟩⟩
        simp only [Prod.mk.injEq] at hp1 hp2 heq ⊢
        omega
    simpa [grid, pow_succ, mul_assoc] using hinj
  have hE2 : E2.card ≤ n ^ 5 := by
    have hinj : E2.card ≤ (grid n ×ˢ (Finset.range n ×ˢ Finset.range n)).card := by
      refine Finset.card_le_card_of_injOn (fun pq => (pq.1, (pq.2.1, pq.2.2.2))) ?_ ?_
      · intro pq hpq
        simp only [Finset.mem_coe, E2, Finset.mem_filter, Finset.mem_product, q5] at hpq
        simp only [Finset.mem_coe, Finset.mem_product, q5, Finset.mem_range]
        exact ⟨hpq.1.1, hpq.1.2.1, (hpq.1.2).2.2⟩
      · intro p1 hp1 p2 hp2 heq
        simp only [Finset.mem_coe, E2, Finset.mem_filter] at hp1 hp2
        simp only [Prod.mk.injEq] at heq
        rcases p1 with ⟨⟨a1, b1, c1⟩, ⟨d1, e1, f1⟩⟩
        rcases p2 with ⟨⟨a2, b2, c2⟩, ⟨d2, e2, f2⟩⟩
        simp only [Prod.mk.injEq] at hp1 hp2 heq ⊢
        omega
    simpa [grid, pow_succ, mul_assoc] using hinj
  have hE3 : E3.card ≤ n ^ 5 := by
    have hinj : E3.card ≤ (grid n ×ˢ (Finset.range n ×ˢ Finset.range n)).card := by
      refine Finset.card_le_card_of_injOn (fun pq => (pq.1, (pq.2.1, pq.2.2.1))) ?_ ?_
      · intro pq hpq
        simp only [Finset.mem_coe, E3, Finset.mem_filter, Finset.mem_product, q5] at hpq
        simp only [Finset.mem_coe, Finset.mem_product, q5, Finset.mem_range]
        exact ⟨hpq.1.1, hpq.1.2.1, (hpq.1.2).2.1⟩
      · intro p1 hp1 p2 hp2 heq
        simp only [Finset.mem_coe, E3, Finset.mem_filter] at hp1 hp2
        simp only [Prod.mk.injEq] at heq
        rcases p1 with ⟨⟨a1, b1, c1⟩, ⟨d1, e1, f1⟩⟩
        rcases p2 with ⟨⟨a2, b2, c2⟩, ⟨d2, e2, f2⟩⟩
        simp only [Prod.mk.injEq] at hp1 hp2 heq ⊢
        omega
    simpa [grid, pow_succ, mul_assoc] using hinj
  calc (S n \ q0 n).card
      ≤ (E1 ∪ (E2 ∪ E3)).card := Finset.card_le_card hcov
    _ ≤ E1.card + (E2 ∪ E3).card := Finset.card_union_le _ _
    _ ≤ E1.card + (E2.card + E3.card) := by gcongr; exact Finset.card_union_le _ _
    _ ≤ n ^ 5 + (n ^ 5 + n ^ 5) := by omega
    _ = 3 * n ^ 5 := by ring

private lemma q8 {n : ℕ} {P Q : Point}
    (hP : P ∈ grid n) (_hQ : Q ∈ grid n) (hz : P.2.2 < Q.2.2) :
    idx n P < idx n Q := by
  rw [q5] at hP
  unfold idx
  have h1 : P.1 + n * P.2.1 < n ^ 2 := by nlinarith
  have h2 : n ^ 2 * P.2.2 + n ^ 2 ≤ n ^ 2 * Q.2.2 := by nlinarith
  omega

private lemma q9 {n : ℕ} {P Q : Point}
    (hP : P ∈ grid n) (hQ : Q ∈ grid n) (hz : P.2.2 ≠ Q.2.2) :
    idx n P < idx n Q ↔ P.2.2 < Q.2.2 := by
  constructor
  · intro hlt
    by_contra hnot
    have hgt : Q.2.2 < P.2.2 := by omega
    have := q8 hQ hP hgt
    omega
  · exact q8 hP hQ

private lemma q10 {n : ℕ} {P : Point} (hP : P ∈ grid n) :
    q2 n P ∈ grid n := by
  rw [q5] at hP ⊢
  simp only [q2]
  omega

private lemma q11 {n : ℕ} {P : Point} (hP : P ∈ grid n) :
    q2 n (q2 n P) = P := by
  rw [q5] at hP
  rcases P with ⟨x, y, z⟩
  simp only [q2, Prod.mk.injEq, and_true] at hP ⊢
  omega

private lemma q12 {n : ℕ} {P Q : Point} (hP : P ∈ grid n) (hQ : Q ∈ grid n) :
    primitive (q2 n P) (q2 n Q) ↔ primitive P Q := by
  rw [q5] at hP hQ
  unfold primitive dir q2
  simp only
  have hdx : ((n - 1 - Q.1 : ℕ) : ℤ) - ((n - 1 - P.1 : ℕ) : ℤ) = -((Q.1 : ℤ) - (P.1 : ℤ)) := by
    omega
  rw [hdx, Int.natAbs_neg]

private lemma q13 {n : ℕ} {P Q : Point} (hP : P ∈ grid n) (hQ : Q ∈ grid n) :
    beyond n (q2 n P) (q2 n Q) ↔ beyond n P Q := by
  rw [q5] at hP hQ
  unfold beyond q2
  simp only
  have h1 : 2 * ((n - 1 - P.1 : ℕ) : ℤ) - ((n - 1 - Q.1 : ℕ) : ℤ) =
      (n : ℤ) - 1 - (2 * (P.1 : ℤ) - (Q.1 : ℤ)) := by omega
  rw [h1]
  omega

private lemma q14 {n : ℕ} {P : Point} (hP : P ∈ grid n) :
    q3 n P ∈ grid n := by
  rw [q5] at hP ⊢
  simp only [q3]
  omega

private lemma q15 {n : ℕ} {P : Point} (hP : P ∈ grid n) :
    q3 n (q3 n P) = P := by
  rw [q5] at hP
  rcases P with ⟨x, y, z⟩
  simp only [q3, Prod.mk.injEq, and_true, true_and] at hP ⊢
  omega

private lemma q16 {n : ℕ} {P Q : Point} (hP : P ∈ grid n) (hQ : Q ∈ grid n) :
    primitive (q3 n P) (q3 n Q) ↔ primitive P Q := by
  rw [q5] at hP hQ
  unfold primitive dir q3
  simp only
  have hdy : ((n - 1 - Q.2.1 : ℕ) : ℤ) - ((n - 1 - P.2.1 : ℕ) : ℤ) =
      -((Q.2.1 : ℤ) - (P.2.1 : ℤ)) := by omega
  rw [hdy, Int.natAbs_neg]

private lemma q17 {n : ℕ} {P Q : Point} (hP : P ∈ grid n) (hQ : Q ∈ grid n) :
    beyond n (q3 n P) (q3 n Q) ↔ beyond n P Q := by
  rw [q5] at hP hQ
  unfold beyond q3
  simp only
  have h1 : 2 * ((n - 1 - P.2.1 : ℕ) : ℤ) - ((n - 1 - Q.2.1 : ℕ) : ℤ) =
      (n : ℤ) - 1 - (2 * (P.2.1 : ℤ) - (Q.2.1 : ℤ)) := by omega
  rw [h1]
  omega

private lemma q18 (n : ℕ) (by_ : Bool) :
    (q1 n false by_).card = (q1 n true by_).card := by
  refine Finset.card_bij (fun pq _ => (q2 n pq.1, q2 n pq.2)) ?_ ?_ ?_
  · intro pq hpq
    simp only [q1, Finset.mem_filter, Finset.mem_product] at hpq ⊢
    rcases hpq with ⟨⟨hP, hQ⟩, hx, hy, hz, hprim, hbey⟩
    have hP' := q5.mp hP
    have hQ' := q5.mp hQ
    refine ⟨⟨q10 hP, q10 hQ⟩, ?_, ?_, ?_,
      (q12 hP hQ).mpr hprim, (q13 hP hQ).mpr hbey⟩
    · simp only [q2, Bool.false_eq_true, ↓reduceIte] at hx ⊢
      omega
    · simpa [q2] using hy
    · simpa [q2] using hz
  · intro pq1 hpq1 pq2 hpq2 heq
    simp only [q1, Finset.mem_filter, Finset.mem_product] at hpq1 hpq2
    simp only [Prod.mk.injEq] at heq
    refine Prod.ext ?_ ?_
    · have := congr_arg (q2 n) heq.1
      rwa [q11 hpq1.1.1, q11 hpq2.1.1] at this
    · have := congr_arg (q2 n) heq.2
      rwa [q11 hpq1.1.2, q11 hpq2.1.2] at this
  · intro pq hpq
    simp only [q1, Finset.mem_filter, Finset.mem_product] at hpq
    rcases hpq with ⟨⟨hP, hQ⟩, hx, hy, hz, hprim, hbey⟩
    have hP' := q5.mp hP
    have hQ' := q5.mp hQ
    refine ⟨(q2 n pq.1, q2 n pq.2), ?_, ?_⟩
    · simp only [q1, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨q10 hP, q10 hQ⟩, ?_, ?_, ?_,
        (q12 hP hQ).mpr hprim, (q13 hP hQ).mpr hbey⟩
      · simp only [q2, Bool.false_eq_true, ↓reduceIte] at hx ⊢
        omega
      · simpa [q2] using hy
      · simpa [q2] using hz
    · exact Prod.ext (q11 hP) (q11 hQ)

private lemma q19 (n : ℕ) (bx : Bool) :
    (q1 n bx false).card = (q1 n bx true).card := by
  refine Finset.card_bij (fun pq _ => (q3 n pq.1, q3 n pq.2)) ?_ ?_ ?_
  · intro pq hpq
    simp only [q1, Finset.mem_filter, Finset.mem_product] at hpq ⊢
    rcases hpq with ⟨⟨hP, hQ⟩, hx, hy, hz, hprim, hbey⟩
    have hP' := q5.mp hP
    have hQ' := q5.mp hQ
    refine ⟨⟨q14 hP, q14 hQ⟩, ?_, ?_, ?_,
      (q16 hP hQ).mpr hprim, (q17 hP hQ).mpr hbey⟩
    · simpa [q3] using hx
    · simp only [q3, Bool.false_eq_true, ↓reduceIte] at hy ⊢
      omega
    · simpa [q3] using hz
  · intro pq1 hpq1 pq2 hpq2 heq
    simp only [q1, Finset.mem_filter, Finset.mem_product] at hpq1 hpq2
    simp only [Prod.mk.injEq] at heq
    refine Prod.ext ?_ ?_
    · have := congr_arg (q3 n) heq.1
      rwa [q15 hpq1.1.1, q15 hpq2.1.1] at this
    · have := congr_arg (q3 n) heq.2
      rwa [q15 hpq1.1.2, q15 hpq2.1.2] at this
  · intro pq hpq
    simp only [q1, Finset.mem_filter, Finset.mem_product] at hpq
    rcases hpq with ⟨⟨hP, hQ⟩, hx, hy, hz, hprim, hbey⟩
    have hP' := q5.mp hP
    have hQ' := q5.mp hQ
    refine ⟨(q3 n pq.1, q3 n pq.2), ?_, ?_⟩
    · simp only [q1, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨q14 hP, q14 hQ⟩, ?_, ?_, ?_,
        (q16 hP hQ).mpr hprim, (q17 hP hQ).mpr hbey⟩
      · simpa [q3] using hx
      · simp only [q3, Bool.false_eq_true, ↓reduceIte] at hy ⊢
        omega
      · simpa [q3] using hz
    · exact Prod.ext (q15 hP) (q15 hQ)

private lemma q20 (n : ℕ) :
    (q0 n).card = 4 * (q1 n true true).card := by
  have hunion : q0 n =
      (q1 n true true ∪ q1 n true false) ∪
      (q1 n false true ∪ q1 n false false) := by
    ext pq
    simp only [q0, S, q1, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨hP, hQ⟩, hidx, hprim, hbey⟩, hnx, hny, hnz⟩
      have hz : pq.1.2.2 < pq.2.2.2 := (q9 hP hQ hnz).mp hidx
      rcases lt_or_gt_of_ne hnx with hx | hx <;> rcases lt_or_gt_of_ne hny with hy | hy
      · exact Or.inl (Or.inl ⟨⟨hP, hQ⟩, by simp [hx], by simp [hy], hz, hprim, hbey⟩)
      · exact Or.inl (Or.inr ⟨⟨hP, hQ⟩, by simp [hx], by simp [hy], hz, hprim, hbey⟩)
      · exact Or.inr (Or.inl ⟨⟨hP, hQ⟩, by simp [hx], by simp [hy], hz, hprim, hbey⟩)
      · exact Or.inr (Or.inr ⟨⟨hP, hQ⟩, by simp [hx], by simp [hy], hz, hprim, hbey⟩)
    · rintro ((⟨⟨hP, hQ⟩, hx, hy, hz, hprim, hbey⟩ | ⟨⟨hP, hQ⟩, hx, hy, hz, hprim, hbey⟩) |
              (⟨⟨hP, hQ⟩, hx, hy, hz, hprim, hbey⟩ | ⟨⟨hP, hQ⟩, hx, hy, hz, hprim, hbey⟩)) <;>
      · simp only [Bool.false_eq_true, ↓reduceIte] at hx hy
        refine ⟨⟨⟨hP, hQ⟩, q8 hP hQ hz, hprim, hbey⟩, by omega, by omega, by omega⟩
  have hd1 : Disjoint (q1 n true true) (q1 n true false) := by
    rw [Finset.disjoint_left]
    intro pq h1 h2
    simp only [q1, Finset.mem_filter, Bool.false_eq_true, ↓reduceIte] at h1 h2
    omega
  have hd2 : Disjoint (q1 n false true) (q1 n false false) := by
    rw [Finset.disjoint_left]
    intro pq h1 h2
    simp only [q1, Finset.mem_filter, Bool.false_eq_true, ↓reduceIte] at h1 h2
    omega
  have hd12 : Disjoint (q1 n true true ∪ q1 n true false)
      (q1 n false true ∪ q1 n false false) := by
    rw [Finset.disjoint_left]
    intro pq h1 h2
    simp only [Finset.mem_union, q1, Finset.mem_filter, Bool.false_eq_true, ↓reduceIte] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
  rw [hunion, Finset.card_union_of_disjoint hd12, Finset.card_union_of_disjoint hd1,
    Finset.card_union_of_disjoint hd2, q19 n true, q19 n false,
    q18 n true]
  ring

private lemma q21 (n : ℕ) :
    (q1 n true true).card = F n := by
  let dirs := (q4 n).filter (fun t => Nat.gcd (Nat.gcd t.1 t.2.1) t.2.2 = 1)
  let fiber (t : ℕ × ℕ × ℕ) : Finset Point :=
    (Finset.range (n - t.1) ×ˢ (Finset.range (n - t.2.1) ×ˢ Finset.range (n - t.2.2))) \
    (Finset.Ico t.1 (n - t.1) ×ˢ (Finset.Ico t.2.1 (n - t.2.1) ×ˢ Finset.Ico t.2.2 (n - t.2.2)))
  have hfiber_card : ∀ t ∈ dirs, (fiber t).card = w n t.1 t.2.1 t.2.2 := by
    intro t _
    have hsub : Finset.Ico t.1 (n - t.1) ×ˢ
        (Finset.Ico t.2.1 (n - t.2.1) ×ˢ Finset.Ico t.2.2 (n - t.2.2)) ⊆
        Finset.range (n - t.1) ×ˢ (Finset.range (n - t.2.1) ×ˢ Finset.range (n - t.2.2)) := by
      intro p hp
      simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hp ⊢
      exact ⟨hp.1.2, hp.2.1.2, hp.2.2.2⟩
    simp only [fiber, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_product,
      Finset.card_range, Nat.card_Ico, w]
    have h1 : n - t.1 - t.1 = n - 2 * t.1 := by omega
    have h2 : n - t.2.1 - t.2.1 = n - 2 * t.2.1 := by omega
    have h3 : n - t.2.2 - t.2.2 = n - 2 * t.2.2 := by omega
    rw [h1, h2, h3]
    ring_nf
  have hF : F n = (dirs.sigma fiber).card := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl (fun t ht => (hfiber_card t ht).symm)
  rw [hF]
  refine Finset.card_bij
    (fun pq _ => ⟨(pq.2.1 - pq.1.1, pq.2.2.1 - pq.1.2.1, pq.2.2.2 - pq.1.2.2), pq.1⟩) ?_ ?_ ?_
  · intro pq hpq
    simp only [q1, Finset.mem_filter, Finset.mem_product, q5, ↓reduceIte] at hpq
    rcases hpq with ⟨⟨⟨hpx, hpy, hpz⟩, ⟨hqx, hqy, hqz⟩⟩, hx, hy, hz, hprim, hbey⟩
    simp only [Finset.mem_sigma, dirs, q4, fiber, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Ico, Finset.mem_sdiff, Finset.mem_range]
    refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩,
      ⟨by omega, by omega, by omega⟩, ?_⟩
    · unfold primitive dir at hprim
      have e1 : ((pq.2.1 : ℤ) - (pq.1.1 : ℤ)).natAbs = pq.2.1 - pq.1.1 := by omega
      have e2 : ((pq.2.2.1 : ℤ) - (pq.1.2.1 : ℤ)).natAbs = pq.2.2.1 - pq.1.2.1 := by omega
      have e3 : ((pq.2.2.2 : ℤ) - (pq.1.2.2 : ℤ)).natAbs = pq.2.2.2 - pq.1.2.2 := by omega
      simpa [e1, e2, e3] using hprim
    · unfold beyond at hbey
      intro ⟨⟨h1, _⟩, ⟨h2, _⟩, ⟨h3, _⟩⟩
      omega
  · intro pq1 hpq1 pq2 hpq2 heq
    simp only [q1, Finset.mem_filter, Finset.mem_product, ↓reduceIte] at hpq1 hpq2
    simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at heq
    rcases pq1 with ⟨⟨x1, y1, z1⟩, ⟨u1, v1, w1⟩⟩
    rcases pq2 with ⟨⟨x2, y2, z2⟩, ⟨u2, v2, w2⟩⟩
    simp only [Prod.mk.injEq] at hpq1 hpq2 heq ⊢
    omega
  · intro s hs
    rcases s with ⟨⟨A, B, C⟩, ⟨px, py, pz⟩⟩
    simp only [Finset.mem_sigma, dirs, q4, fiber, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Ico, Finset.mem_sdiff, Finset.mem_range] at hs
    rcases hs with ⟨⟨⟨⟨hA1, hAn⟩, ⟨hB1, hBn⟩, ⟨hC1, hCn⟩⟩, hgcd⟩, ⟨hpx, hpy, hpz⟩, hnot⟩
    refine ⟨((px, py, pz), (px + A, py + B, pz + C)), ?_, ?_⟩
    · simp only [q1, Finset.mem_filter, Finset.mem_product, q5, ↓reduceIte]
      refine ⟨⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩⟩,
        by omega, by omega, by omega, ?_, ?_⟩
      · unfold primitive dir
        have e1 : (((px + A : ℕ) : ℤ) - (px : ℤ)).natAbs = A := by omega
        have e2 : (((py + B : ℕ) : ℤ) - (py : ℤ)).natAbs = B := by omega
        have e3 : (((pz + C : ℕ) : ℤ) - (pz : ℤ)).natAbs = C := by omega
        simpa [e1, e2, e3] using hgcd
      · unfold beyond
        by_contra hnb
        dsimp only at hnb
        apply hnot
        exact ⟨⟨by omega, hpx⟩, ⟨by omega, hpy⟩, ⟨by omega, hpz⟩⟩
    · simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, and_true]
      exact ⟨by omega, by omega, by omega⟩

private lemma q22 (n : ℕ) : 4 * F n ≤ a n ∧ a n ≤ 4 * F n + 3 * n ^ 5 := by
  have h1 := q6 n
  have h2 := q7 n
  rw [q20, q21] at h1 h2
  exact ⟨h1, h2⟩

private lemma q23 (k : ℕ) :
    ∑ g ∈ k.divisors, (μ g : ℤ) = if k = 1 then 1 else 0 := by
  have h := congr_arg (fun f : ArithmeticFunction ℤ => f k) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply] at h
  simpa [ArithmeticFunction.one_apply] using h

private lemma q24 (n g : ℕ) (hn : 1 ≤ n) (hg : 1 ≤ g) :
    ∑ x ∈ (Finset.Ico 1 n).filter (fun x => g ∣ x), ((n - x : ℕ) : ℝ) = S1 n g := by
  unfold S1
  refine Finset.sum_bij (fun x _ => x / g) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Ico] at hx
    simp only [Finset.mem_Icc]
    rcases hx.2 with ⟨k, rfl⟩
    have hk : g * k / g = k := Nat.mul_div_cancel_left k (by omega)
    rw [hk]
    refine ⟨?_, (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)⟩
    by_contra h0
    have : k = 0 := by omega
    subst this
    omega
  · intro x1 hx1 x2 hx2 heq
    simp only [Finset.mem_filter] at hx1 hx2
    rcases hx1.2 with ⟨k1, rfl⟩
    rcases hx2.2 with ⟨k2, rfl⟩
    rw [Nat.mul_div_cancel_left k1 (by omega), Nat.mul_div_cancel_left k2 (by omega)] at heq
    rw [heq]
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    have hga : a * g ≤ n - 1 := (Nat.le_div_iff_mul_le (by omega)).mp ha.2
    refine ⟨g * a, ?_, Nat.mul_div_cancel_left a (by omega)⟩
    simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by nlinarith, by rw [mul_comm]; omega⟩, dvd_mul_right g a⟩
  · intro x hx
    simp only [Finset.mem_filter] at hx
    rw [Nat.mul_div_cancel' hx.2]

private lemma q25 (n g : ℕ) (hn : 1 ≤ n) (hg : 1 ≤ g) :
    ∑ x ∈ (Finset.Ico 1 n).filter (fun x => g ∣ x), ((n - 2 * x : ℕ) : ℝ) = S1 n (2 * g) := by
  have hstep1 :
      ∑ x ∈ (Finset.Ico 1 n).filter (fun x => g ∣ x), ((n - 2 * x : ℕ) : ℝ) =
      ∑ a ∈ Finset.Icc 1 ((n - 1) / g), ((n - 2 * g * a : ℕ) : ℝ) := by
    refine Finset.sum_bij (fun x _ => x / g) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_Ico] at hx
      simp only [Finset.mem_Icc]
      rcases hx.2 with ⟨k, rfl⟩
      rw [Nat.mul_div_cancel_left k (by omega)]
      refine ⟨?_, (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)⟩
      by_contra h0
      have : k = 0 := by omega
      subst this
      omega
    · intro x1 hx1 x2 hx2 heq
      simp only [Finset.mem_filter] at hx1 hx2
      rcases hx1.2 with ⟨k1, rfl⟩
      rcases hx2.2 with ⟨k2, rfl⟩
      rw [Nat.mul_div_cancel_left k1 (by omega), Nat.mul_div_cancel_left k2 (by omega)] at heq
      rw [heq]
    · intro a ha
      simp only [Finset.mem_Icc] at ha
      have hga : a * g ≤ n - 1 := (Nat.le_div_iff_mul_le (by omega)).mp ha.2
      refine ⟨g * a, ?_, Nat.mul_div_cancel_left a (by omega)⟩
      simp only [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by nlinarith, by rw [mul_comm]; omega⟩, dvd_mul_right g a⟩
    · intro x hx
      simp only [Finset.mem_filter] at hx
      have hmul : g * (x / g) = x := Nat.mul_div_cancel' hx.2
      have : 2 * g * (x / g) = 2 * x := by rw [mul_assoc, hmul]
      rw [this]
  rw [hstep1]
  unfold S1
  symm
  refine Finset.sum_subset ?_ ?_
  · intro a ha
    simp only [Finset.mem_Icc] at ha ⊢
    refine ⟨ha.1, le_trans ha.2 ?_⟩
    rw [Nat.le_div_iff_mul_le (by omega)]
    have hmul : 2 * g * ((n - 1) / (2 * g)) ≤ n - 1 := Nat.mul_div_le (n - 1) (2 * g)
    nlinarith
  · intro a ha hnot
    simp only [Finset.mem_Icc] at ha hnot
    have hgt : (n - 1) / (2 * g) < a := by omega
    have hge : n ≤ 2 * g * a := by
      by_contra hlt
      have : a * (2 * g) ≤ n - 1 := by rw [mul_comm]; omega
      have := (Nat.le_div_iff_mul_le (by omega)).mpr this
      omega
    have hsub0 : n - 2 * g * a = 0 := Nat.sub_eq_zero_of_le hge
    simp [hsub0]

private lemma q26 (n : ℕ) (hn : 1 ≤ n) :
    (F n : ℝ) = ∑ g ∈ Finset.Ico 1 n, (μ g : ℝ) * ((S1 n g) ^ 3 - (S1 n (2 * g)) ^ 3) := by
  have hZ : (F n : ℤ) =
      ∑ g ∈ Finset.Ico 1 n, (μ g : ℤ) *
        ∑ t ∈ (q4 n).filter (fun t => g ∣ t.1 ∧ g ∣ t.2.1 ∧ g ∣ t.2.2),
          (w n t.1 t.2.1 t.2.2 : ℤ) := by
    unfold F
    rw [Nat.cast_sum, Finset.sum_filter]
    have hstep :
        ∑ t ∈ q4 n, (if Nat.gcd (Nat.gcd t.1 t.2.1) t.2.2 = 1 then (w n t.1 t.2.1 t.2.2 : ℤ) else 0) =
        ∑ t ∈ q4 n, ∑ g ∈ Finset.Ico 1 n,
          if g ∣ t.1 ∧ g ∣ t.2.1 ∧ g ∣ t.2.2 then (μ g : ℤ) * (w n t.1 t.2.1 t.2.2 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun t ht => ?_
      simp only [q4, Finset.mem_product, Finset.mem_Ico] at ht
      let k := Nat.gcd (Nat.gcd t.1 t.2.1) t.2.2
      have hkpos : 1 ≤ k := Nat.pos_of_ne_zero (by
        intro h0
        have h1 : t.2.2 = 0 := by
          have := Nat.gcd_eq_zero_iff.mp h0
          exact this.2
        omega)
      have hdiv : k.divisors = (Finset.Ico 1 n).filter (fun g => g ∣ t.1 ∧ g ∣ t.2.1 ∧ g ∣ t.2.2) := by
        ext g
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ico, k]
        constructor
        · rintro ⟨hdvd, _⟩
          have h1 : g ∣ Nat.gcd t.1 t.2.1 ∧ g ∣ t.2.2 := Nat.dvd_gcd_iff.mp hdvd
          have h2 : g ∣ t.1 ∧ g ∣ t.2.1 := Nat.dvd_gcd_iff.mp h1.1
          have hgpos : 1 ≤ g := Nat.pos_of_dvd_of_pos h2.1 (by omega)
          have hgle : g ≤ t.1 := Nat.le_of_dvd (by omega) h2.1
          exact ⟨⟨hgpos, by omega⟩, h2.1, h2.2, h1.2⟩
        · rintro ⟨⟨_, _⟩, h1, h2, h3⟩
          exact ⟨Nat.dvd_gcd (Nat.dvd_gcd h1 h2) h3, by omega⟩
      have hmob := q23 k
      rw [hdiv, Finset.sum_filter] at hmob
      have hmul : (∑ g ∈ Finset.Ico 1 n,
          if g ∣ t.1 ∧ g ∣ t.2.1 ∧ g ∣ t.2.2 then (μ g : ℤ) else 0) * (w n t.1 t.2.1 t.2.2 : ℤ) =
          if k = 1 then (w n t.1 t.2.1 t.2.2 : ℤ) else 0 := by
        rw [hmob]
        split_ifs <;> ring
      rw [← hmul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      split_ifs <;> ring
    rw [hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> ring
  have hR : (F n : ℝ) = ((F n : ℤ) : ℝ) := by norm_cast
  rw [hR, hZ, Int.cast_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  simp only [Finset.mem_Ico] at hg
  rw [Int.cast_mul, Int.cast_sum]
  congr 1
  let M : Finset ℕ := (Finset.Ico 1 n).filter (fun x => g ∣ x)
  have hprod : (q4 n).filter (fun t => g ∣ t.1 ∧ g ∣ t.2.1 ∧ g ∣ t.2.2) = M ×ˢ (M ×ˢ M) := by
    ext ⟨a, b, c⟩
    simp only [q4, M, Finset.mem_filter, Finset.mem_product]
    tauto
  rw [hprod]
  have hw_cast : ∀ t : ℕ × ℕ × ℕ, ((w n t.1 t.2.1 t.2.2 : ℤ) : ℝ) =
      ((n - t.1 : ℕ) : ℝ) * ((n - t.2.1 : ℕ) : ℝ) * ((n - t.2.2 : ℕ) : ℝ) -
      ((n - 2 * t.1 : ℕ) : ℝ) * ((n - 2 * t.2.1 : ℕ) : ℝ) * ((n - 2 * t.2.2 : ℕ) : ℝ) := by
    intro t
    have hle : (n - 2 * t.1) * (n - 2 * t.2.1) * (n - 2 * t.2.2) ≤
        (n - t.1) * (n - t.2.1) * (n - t.2.2) := by
      gcongr <;> omega
    unfold w
    rw [Int.cast_natCast, Nat.cast_sub hle]
    push_cast
    ring
  simp_rw [hw_cast, Finset.sum_sub_distrib]
  have hfac : ∀ f : ℕ → ℝ,
      ∑ t ∈ M ×ˢ (M ×ˢ M), f t.1 * f t.2.1 * f t.2.2 = (∑ x ∈ M, f x) ^ 3 := by
    intro f
    simp_rw [Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  rw [hfac (fun x => ((n - x : ℕ) : ℝ)), hfac (fun x => ((n - 2 * x : ℕ) : ℝ)),
    q24 n g hn hg.1, q25 n g hn hg.1]

private lemma q27 (m : ℕ) :
    2 * ∑ a ∈ Finset.Icc 1 m, (a : ℝ) = (m : ℝ) * ((m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp)]
    push_cast
    linarith

private lemma q28 (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    0 ≤ S1 n d ∧
    S1 n d ≤ (n : ℝ) ^ 2 / (2 * (d : ℝ)) ∧
    (n : ℝ) ^ 2 / (2 * (d : ℝ)) - S1 n d ≤ (n : ℝ) / 2 := by
  have hnonneg : 0 ≤ S1 n d := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  set m := (n - 1) / d
  set r := (n - 1) % d
  have hdiv : d * m + r = n - 1 := Nat.div_add_mod (n - 1) d
  have hS1_eq : 2 * S1 n d = 2 * (m : ℝ) * (n : ℝ) - (d : ℝ) * (m : ℝ) * ((m : ℝ) + 1) := by
    have hsum : S1 n d = ∑ a ∈ Finset.Icc 1 m, ((n : ℝ) - (d : ℝ) * (a : ℝ)) := by
      unfold S1
      refine Finset.sum_congr rfl fun a ha => ?_
      simp only [Finset.mem_Icc] at ha
      have hda : d * a ≤ n := by
        have : d * a ≤ d * m := Nat.mul_le_mul_left d ha.2
        omega
      rw [Nat.cast_sub hda, Nat.cast_mul]
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
      ← Finset.mul_sum]
    have hcard : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hcard]
    have h2 := q27 m
    calc 2 * ((m : ℝ) * (n : ℝ) - (d : ℝ) * ∑ i ∈ Finset.Icc 1 m, (i : ℝ))
        = 2 * (m : ℝ) * (n : ℝ) - (d : ℝ) * (2 * ∑ i ∈ Finset.Icc 1 m, (i : ℝ)) := by ring
      _ = 2 * (m : ℝ) * (n : ℝ) - (d : ℝ) * ((m : ℝ) * ((m : ℝ) + 1)) := by rw [h2]
      _ = 2 * (m : ℝ) * (n : ℝ) - (d : ℝ) * (m : ℝ) * ((m : ℝ) + 1) := by ring
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  set t : ℝ := (r : ℝ) + 1
  have hdm : (d : ℝ) * (m : ℝ) = (n : ℝ) - t := by
    have h1 : (d : ℝ) * (m : ℝ) + (r : ℝ) = (n : ℝ) - 1 := by
      have h2 : ((d * m + r : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hdiv
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hn] at h2
      simpa using h2
    linarith
  have h2d : 2 * (d : ℝ) * S1 n d =
      (n : ℝ) ^ 2 - (d : ℝ) * (n : ℝ) + t * ((d : ℝ) - t) := by
    calc 2 * (d : ℝ) * S1 n d
        = (d : ℝ) * (2 * S1 n d) := by ring
      _ = 2 * ((d : ℝ) * (m : ℝ)) * (n : ℝ) -
          ((d : ℝ) * (m : ℝ)) * ((d : ℝ) * (m : ℝ) + (d : ℝ)) := by rw [hS1_eq]; ring
      _ = 2 * ((n : ℝ) - t) * (n : ℝ) - ((n : ℝ) - t) * ((n : ℝ) - t + (d : ℝ)) := by rw [hdm]
      _ = (n : ℝ) ^ 2 - (d : ℝ) * (n : ℝ) + t * ((d : ℝ) - t) := by ring
  have hr_lt : r < d := Nat.mod_lt (n - 1) (by omega)
  have hr_le : r ≤ n - 1 := Nat.mod_le (n - 1) d
  have ht1 : 0 ≤ t := by positivity
  have htd : t ≤ (d : ℝ) := by
    have : r + 1 ≤ d := hr_lt
    have : ((r + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast this
    simpa [t] using this
  have htn : t ≤ (n : ℝ) := by
    have : r + 1 ≤ n := by omega
    have : ((r + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
    simpa [t] using this
  have hprod_nonneg : 0 ≤ t * ((d : ℝ) - t) := mul_nonneg ht1 (by linarith)
  have hprod_le : t * ((d : ℝ) - t) ≤ (n : ℝ) * (d : ℝ) := by nlinarith
  refine ⟨hnonneg, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · have hdiff : (n : ℝ) ^ 2 / (2 * (d : ℝ)) - S1 n d =
        ((d : ℝ) * (n : ℝ) - t * ((d : ℝ) - t)) / (2 * (d : ℝ)) := by
      field_simp [hd_pos.ne']
      linarith
    rw [hdiff, div_le_iff₀ (by positivity)]
    nlinarith

private lemma q29 {x y e : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (he : y - x ≤ e) :
    0 ≤ y ^ 3 - x ^ 3 ∧ y ^ 3 - x ^ 3 ≤ 3 * y ^ 2 * e := by
  have hfac : y ^ 3 - x ^ 3 = (y - x) * (y ^ 2 + y * x + x ^ 2) := by ring
  rw [hfac]
  have h1 : 0 ≤ y - x := by linarith
  have h2 : 0 ≤ y ^ 2 + y * x + x ^ 2 := by nlinarith
  have h3 : y ^ 2 + y * x + x ^ 2 ≤ 3 * y ^ 2 := by nlinarith
  exact ⟨mul_nonneg h1 h2, by nlinarith⟩

private lemma q30 (n g : ℕ) (hn : 1 ≤ n) (hg : 1 ≤ g) :
    |((S1 n g) ^ 3 - (S1 n (2 * g)) ^ 3) - (7 / 64 : ℝ) * (n : ℝ) ^ 6 / (g : ℝ) ^ 3| ≤
      (n : ℝ) ^ 5 / (g : ℝ) ^ 2 := by
  have hg_pos : (0 : ℝ) < (g : ℝ) := by positivity
  have h1 := q28 n g hn hg
  have h2 := q28 n (2 * g) hn (by omega)
  have hc1 := q29 h1.1 h1.2.1 h1.2.2
  have hc2 := q29 h2.1 h2.2.1 h2.2.2
  have hy1 : ((n : ℝ) ^ 2 / (2 * (g : ℝ))) ^ 3 = (n : ℝ) ^ 6 / (8 * (g : ℝ) ^ 3) := by
    field_simp; ring
  have hy2 : ((n : ℝ) ^ 2 / (2 * ((2 * g : ℕ) : ℝ))) ^ 3 = (n : ℝ) ^ 6 / (64 * (g : ℝ) ^ 3) := by
    push_cast; field_simp; ring
  have he1 : 3 * ((n : ℝ) ^ 2 / (2 * (g : ℝ))) ^ 2 * ((n : ℝ) / 2) =
      (3 / 8 : ℝ) * ((n : ℝ) ^ 5 / (g : ℝ) ^ 2) := by
    field_simp; ring
  have he2 : 3 * ((n : ℝ) ^ 2 / (2 * ((2 * g : ℕ) : ℝ))) ^ 2 * ((n : ℝ) / 2) =
      (3 / 32 : ℝ) * ((n : ℝ) ^ 5 / (g : ℝ) ^ 2) := by
    push_cast; field_simp; ring
  rw [hy1, he1] at hc1
  rw [hy2, he2] at hc2
  have hsplit :
      ((S1 n g) ^ 3 - (S1 n (2 * g)) ^ 3) - (7 / 64 : ℝ) * (n : ℝ) ^ 6 / (g : ℝ) ^ 3 =
      ((n : ℝ) ^ 6 / (64 * (g : ℝ) ^ 3) - (S1 n (2 * g)) ^ 3) -
      ((n : ℝ) ^ 6 / (8 * (g : ℝ) ^ 3) - (S1 n g) ^ 3) := by
    field_simp; ring
  rw [hsplit, abs_le]
  have hn5 : 0 ≤ (n : ℝ) ^ 5 / (g : ℝ) ^ 2 := by positivity
  constructor <;> linarith

private lemma q31 (n : ℕ) :
    ∑ g ∈ Finset.Ico 1 n, (1 : ℝ) / (g : ℝ) ^ 2 ≤ 2 := by
  cases n with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp
    | succ k =>
      have hkey : ∀ j : ℕ, 1 ≤ j →
          ∑ g ∈ Finset.Ico 1 (j + 1), (1 : ℝ) / (g : ℝ) ^ 2 ≤ 2 - 1 / (j : ℝ) := by
        intro j hj
        induction j with
        | zero => omega
        | succ r ih =>
          rcases eq_or_ne r 0 with rfl | hr
          · norm_num
          · have hsplit : Finset.Ico 1 (r + 1 + 1) = insert (r + 1) (Finset.Ico 1 (r + 1)) := by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hsplit, Finset.sum_insert (by simp)]
            have hr1 : 1 ≤ r := by omega
            have ihr := ih hr1
            have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
            have hstep : (1 : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2 ≤
                1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) := by
              push_cast
              rw [div_sub_div _ _ hr_pos.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            linarith
      have h1 := hkey (k + 1) (by omega)
      have hpos : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by positivity
      linarith

private lemma q32 (g : ℕ) : |(μ g : ℝ)| ≤ 1 := by
  by_cases h : Squarefree g
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    norm_num

private lemma q33 (n : ℕ) (hn : 1 ≤ n) :
    |(F n : ℝ) - (7 / 64 : ℝ) * (n : ℝ) ^ 6 *
      ∑ g ∈ Finset.range n, (μ g : ℝ) / (g : ℝ) ^ 3| ≤ 2 * (n : ℝ) ^ 5 := by
  have hrange : ∑ g ∈ Finset.range n, (μ g : ℝ) / (g : ℝ) ^ 3 =
      ∑ g ∈ Finset.Ico 1 n, (μ g : ℝ) / (g : ℝ) ^ 3 := by
    have hsplit : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp
  rw [hrange, q26 n hn, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hrew : ∀ g ∈ Finset.Ico 1 n,
      (μ g : ℝ) * ((S1 n g) ^ 3 - (S1 n (2 * g)) ^ 3) -
        (7 / 64 : ℝ) * (n : ℝ) ^ 6 * ((μ g : ℝ) / (g : ℝ) ^ 3) =
      (μ g : ℝ) * (((S1 n g) ^ 3 - (S1 n (2 * g)) ^ 3) -
        (7 / 64 : ℝ) * (n : ℝ) ^ 6 / (g : ℝ) ^ 3) := by
    intro g _; ring
  rw [Finset.sum_congr rfl hrew]
  calc |∑ g ∈ Finset.Ico 1 n, (μ g : ℝ) *
          (((S1 n g) ^ 3 - (S1 n (2 * g)) ^ 3) - (7 / 64 : ℝ) * (n : ℝ) ^ 6 / (g : ℝ) ^ 3)|
      ≤ ∑ g ∈ Finset.Ico 1 n, |(μ g : ℝ) *
          (((S1 n g) ^ 3 - (S1 n (2 * g)) ^ 3) - (7 / 64 : ℝ) * (n : ℝ) ^ 6 / (g : ℝ) ^ 3)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ g ∈ Finset.Ico 1 n, (n : ℝ) ^ 5 / (g : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun g hg => ?_
        rw [abs_mul]
        have h1 := q32 g
        have h2 := q30 n g hn (Finset.mem_Ico.mp hg).1
        have h3 : 0 ≤ |((S1 n g) ^ 3 - (S1 n (2 * g)) ^ 3) -
            (7 / 64 : ℝ) * (n : ℝ) ^ 6 / (g : ℝ) ^ 3| := abs_nonneg _
        calc |(μ g : ℝ)| * |((S1 n g) ^ 3 - (S1 n (2 * g)) ^ 3) -
                (7 / 64 : ℝ) * (n : ℝ) ^ 6 / (g : ℝ) ^ 3|
            ≤ 1 * |((S1 n g) ^ 3 - (S1 n (2 * g)) ^ 3) -
                (7 / 64 : ℝ) * (n : ℝ) ^ 6 / (g : ℝ) ^ 3| := by gcongr
          _ ≤ (n : ℝ) ^ 5 / (g : ℝ) ^ 2 := by linarith
    _ = (n : ℝ) ^ 5 * ∑ g ∈ Finset.Ico 1 n, (1 : ℝ) / (g : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => by ring
    _ ≤ (n : ℝ) ^ 5 * 2 := by
        gcongr
        exact q31 n
    _ = 2 * (n : ℝ) ^ 5 := by ring

private lemma q34 :
    Tendsto (fun n : ℕ => ∑ g ∈ Finset.range n, (μ g : ℝ) / (g : ℝ) ^ 3)
      atTop (𝓝 (1 / (riemannZeta 3).re)) := by
  have h3 : (1 : ℝ) < ((3 : ℂ)).re := by norm_num
  have hmul : riemannZeta 3 * LSeries (fun n => (μ n : ℂ)) 3 = 1 := by
    rw [← LSeries_one_eq_riemannZeta h3]
    exact LSeries_one_mul_Lseries_moebius h3
  have hsum_mu_C : HasSum (LSeries.term (fun n => (μ n : ℂ)) 3)
      (LSeries (fun n => (μ n : ℂ)) 3) :=
    (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr h3).LSeriesHasSum
  have hterm_mu : ∀ n : ℕ,
      LSeries.term (fun n => (μ n : ℂ)) 3 n = (((μ n : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte, Complex.ofReal_div, Complex.ofReal_intCast,
        Complex.ofReal_pow, Complex.ofReal_natCast]
      congr 1
      rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  have hsum_mu_ofReal : HasSum (fun n : ℕ => (((μ n : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ))
      (LSeries (fun n => (μ n : ℂ)) 3) := by
    rwa [show LSeries.term (fun n => (μ n : ℂ)) 3 =
        fun n : ℕ => (((μ n : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ) from funext hterm_mu] at hsum_mu_C
  have hsum_mu_re : HasSum (fun n : ℕ => (μ n : ℝ) / (n : ℝ) ^ 3)
      (LSeries (fun n => (μ n : ℂ)) 3).re := by
    have h := Complex.reCLM.hasSum hsum_mu_ofReal
    change HasSum (fun n : ℕ => ((((μ n : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ)).re) _ at h
    simp only [Complex.ofReal_re] at h
    exact h
  have him_mu : (LSeries (fun n => (μ n : ℂ)) 3).im = 0 := by
    have h := Complex.imCLM.hasSum hsum_mu_ofReal
    change HasSum (fun n : ℕ => ((((μ n : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ)).im) _ at h
    simp only [Complex.ofReal_im] at h
    exact h.unique hasSum_zero
  have hsum_zeta_C : HasSum (LSeries.term 1 3) (riemannZeta 3) :=
    LSeriesHasSum_one h3
  have him_zeta : (riemannZeta 3).im = 0 := by
    have hterm_1 : ∀ n : ℕ, (LSeries.term 1 3 n).im = 0 := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term]
      · have : LSeries.term 1 3 n = ((1 / (n : ℝ) ^ 3 : ℝ) : ℂ) := by
          simp only [LSeries.term, hn, ↓reduceIte, Pi.one_apply, Complex.ofReal_div,
            Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_natCast]
          congr 1
          rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
        rw [this, Complex.ofReal_im]
    have := Complex.imCLM.hasSum hsum_zeta_C
    have hzero : HasSum (fun _ : ℕ => (0 : ℝ)) (riemannZeta 3).im := by
      simpa [hterm_1] using this
    exact hzero.unique hasSum_zero
  have hre_eq : (LSeries (fun n => (μ n : ℂ)) 3).re = 1 / (riemannZeta 3).re := by
    have hre := congr_arg Complex.re hmul
    simp only [Complex.mul_re, him_zeta, him_mu, mul_zero, sub_zero, Complex.one_re] at hre
    have hne : (riemannZeta 3).re ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hre
      norm_num at hre
    field_simp [hne]
    linarith
  rw [hre_eq] at hsum_mu_re
  exact hsum_mu_re.tendsto_sum_nat

end A222267Proof

/-- The former edition's theorem, for its pairs (its final proof, unchanged apart from the name). -/
theorem A222267P.limitP :
    Filter.Tendsto (fun n : ℕ => (A222267P.a n : ℝ) / (n : ℝ) ^ 6) Filter.atTop
      (𝓝 (7 / (16 * (riemannZeta 3).re))) := by
  open A222267P A222267Proof in
  let M : ℕ → ℝ := fun n => ∑ g ∈ Finset.range n, (μ g : ℝ) / (g : ℝ) ^ 3
  have hM : Tendsto (fun n => (7 / 16 : ℝ) * M n) atTop
      (𝓝 (7 / (16 * (riemannZeta 3).re))) := by
    have hval : (7 / 16 : ℝ) * (1 / (riemannZeta 3).re) = 7 / (16 * (riemannZeta 3).re) := by ring
    rw [← hval]
    exact q34.const_mul (7 / 16 : ℝ)
  have herr : Tendsto (fun n : ℕ => (11 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun n : ℕ => (7 / 16 : ℝ) * M n - 11 / (n : ℝ)) atTop
      (𝓝 (7 / (16 * (riemannZeta 3).re))) := by
    simpa using hM.sub herr
  have hhi : Tendsto (fun n : ℕ => (7 / 16 : ℝ) * M n + 11 / (n : ℝ)) atTop
      (𝓝 (7 / (16 * (riemannZeta 3).re))) := by
    simpa using hM.add herr
  have hbound : ∀ n : ℕ, 1 ≤ n →
      |(a n : ℝ) / (n : ℝ) ^ 6 - (7 / 16 : ℝ) * M n| ≤ 11 / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hab := q22 n
    have ha1 : (4 : ℝ) * (F n : ℝ) ≤ (a n : ℝ) := by exact_mod_cast hab.1
    have ha2 : (a n : ℝ) ≤ (4 : ℝ) * (F n : ℝ) + 3 * (n : ℝ) ^ 5 := by exact_mod_cast hab.2
    have hFa := q33 n hn
    have hdiff : |(a n : ℝ) - (7 / 16 : ℝ) * (n : ℝ) ^ 6 * M n| ≤ 11 * (n : ℝ) ^ 5 := by
      have h1 : |(a n : ℝ) - 4 * (F n : ℝ)| ≤ 3 * (n : ℝ) ^ 5 := by
        rw [abs_le]; constructor <;> linarith [pow_nonneg hn_pos.le 5]
      have h2 : |4 * (F n : ℝ) - (7 / 16 : ℝ) * (n : ℝ) ^ 6 * M n| ≤ 8 * (n : ℝ) ^ 5 := by
        have : 4 * (F n : ℝ) - (7 / 16 : ℝ) * (n : ℝ) ^ 6 * M n =
            4 * ((F n : ℝ) - (7 / 64 : ℝ) * (n : ℝ) ^ 6 * M n) := by ring
        rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith
      calc |(a n : ℝ) - (7 / 16 : ℝ) * (n : ℝ) ^ 6 * M n|
          = |((a n : ℝ) - 4 * (F n : ℝ)) + (4 * (F n : ℝ) - (7 / 16 : ℝ) * (n : ℝ) ^ 6 * M n)| := by
            ring_nf
        _ ≤ |(a n : ℝ) - 4 * (F n : ℝ)| + |4 * (F n : ℝ) - (7 / 16 : ℝ) * (n : ℝ) ^ 6 * M n| :=
            abs_add_le _ _
        _ ≤ 11 * (n : ℝ) ^ 5 := by linarith
    have hdiv : (a n : ℝ) / (n : ℝ) ^ 6 - (7 / 16 : ℝ) * M n =
        ((a n : ℝ) - (7 / 16 : ℝ) * (n : ℝ) ^ 6 * M n) / (n : ℝ) ^ 6 := by
      field_simp [hn_pos.ne']
    rw [hdiv, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 6)]
    calc |(a n : ℝ) - (7 / 16 : ℝ) * (n : ℝ) ^ 6 * M n| / (n : ℝ) ^ 6
        ≤ (11 * (n : ℝ) ^ 5) / (n : ℝ) ^ 6 := by gcongr
      _ = 11 / (n : ℝ) := by field_simp [hn_pos.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have := (abs_le.mp (hbound n hn)).1
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have := (abs_le.mp (hbound n hn)).2
    linarith

end ParentProof

namespace A222267L
open OMA.S_oeis_a222267_c2

/-! New here: the Schoenfield pairs count the lines of the grid. -/

lemma mem_grid {n : ℕ} {P : Point} : P ∈ grid n ↔ P.1 < n ∧ P.2.1 < n ∧ P.2.2 < n := by
  simp [grid]

/-- The index of a grid point, in the integers. -/
def zi (n : ℕ) (P : Point) : ℤ := (P.1 : ℤ) + n * P.2.1 + n ^ 2 * P.2.2

lemma zi_eq (n : ℕ) (P : Point) : ((A222267P.idx n P : ℕ) : ℤ) = zi n P := by
  simp [A222267P.idx, zi]

lemma idx_inj {n : ℕ} {P Q : Point} (hP : P ∈ grid n) (hQ : Q ∈ grid n)
    (h : A222267P.idx n P = A222267P.idx n Q) : P = Q := by
  rw [mem_grid] at hP hQ
  obtain ⟨x, y, z⟩ := P
  obtain ⟨x', y', z'⟩ := Q
  simp only [A222267P.idx] at h hP hQ
  have hn : 0 < n := by omega
  have e1 : x + n * y + n ^ 2 * z = x + n * (y + n * z) := by ring
  have e2 : x' + n * y' + n ^ 2 * z' = x' + n * (y' + n * z') := by ring
  rw [e1, e2] at h
  have hx : x = x' := by
    have := congrArg (· % n) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hP.1, Nat.mod_eq_of_lt hQ.1] at this
    exact this
  subst hx
  have h' : y + n * z = y' + n * z' := by
    have := congrArg (· / n) h
    simp only [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hP.1, zero_add] at this
    exact this
  have hy : y = y' := by
    have := congrArg (· % n) h'
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hP.2.1, Nat.mod_eq_of_lt hQ.2.1] at this
    exact this
  subst hy
  have hz : z = z' := Nat.eq_of_mul_eq_mul_left hn (by omega)
  subst hz
  rfl

lemma mem_line (P Q R : Point) : toR R ∈ line[ℝ, toR P, toR Q] ↔
    ∃ r : ℝ, (R.1 : ℝ) = P.1 + r * ((Q.1 : ℝ) - P.1) ∧
      (R.2.1 : ℝ) = P.2.1 + r * ((Q.2.1 : ℝ) - P.2.1) ∧
      (R.2.2 : ℝ) = P.2.2 + r * ((Q.2.2 : ℝ) - P.2.2) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  apply exists_congr
  intro r
  rw [AffineMap.lineMap_apply_module']
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [toR] at h0 h1 h2
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩
    funext i
    fin_cases i <;> simp [toR] <;> linarith

lemma toR_inj {P Q : Point} (h : toR P = toR Q) : P = Q := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [toR] at h0 h1 h2
  obtain ⟨x, y, z⟩ := P
  obtain ⟨x', y', z'⟩ := Q
  simp only at h0 h1 h2
  rw [h0, h1, h2]

lemma line_le {a b p q : Fin 3 → ℝ} (hp : p ∈ line[ℝ, a, b]) (hq : q ∈ line[ℝ, a, b])
    (hpq : p ≠ q) : line[ℝ, a, b] ≤ line[ℝ, p, q] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hp hq
  obtain ⟨s, rfl⟩ := hp
  obtain ⟨t, rfl⟩ := hq
  have hst : t - s ≠ 0 := by
    intro h
    apply hpq
    rw [show t = s by linarith]
  apply affineSpan_pair_le_of_mem_of_mem
  · rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨-s / (t - s), ?_⟩
    simp only [AffineMap.lineMap_apply_module']
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring
  · rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨(1 - s) / (t - s), ?_⟩
    simp only [AffineMap.lineMap_apply_module']
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring

lemma bezout3 {u v w : ℤ} (h : Nat.gcd (Nat.gcd u.natAbs v.natAbs) w.natAbs = 1) :
    ∃ c1 c2 c3 : ℤ, c1 * u + c2 * v + c3 * w = 1 := by
  have h1 : (Int.gcd u v : ℤ) = u * Int.gcdA u v + v * Int.gcdB u v := Int.gcd_eq_gcd_ab u v
  have h2 : (Int.gcd (Int.gcd u v : ℤ) w : ℤ) =
      (Int.gcd u v : ℤ) * Int.gcdA (Int.gcd u v : ℤ) w + w * Int.gcdB (Int.gcd u v : ℤ) w :=
    Int.gcd_eq_gcd_ab _ _
  have e : Int.gcd (Int.gcd u v : ℤ) w = 1 := by
    simpa [Int.gcd] using h
  rw [e] at h2
  exact ⟨Int.gcdA u v * Int.gcdA (Int.gcd u v : ℤ) w, Int.gcdB u v * Int.gcdA (Int.gcd u v : ℤ) w,
    Int.gcdB (Int.gcd u v : ℤ) w, by
      push_cast at h2
      linear_combination -h2 - Int.gcdA (Int.gcd u v : ℤ) w * h1⟩

lemma between (p r d k n : ℤ) (hk : k ≤ -1) (hp0 : 0 ≤ p) (hpn : p < n) (hr0 : 0 ≤ r)
    (hrn : r < n) (hr : r = p + k * d) : 0 ≤ p - d ∧ p - d < n := by
  rcases le_or_gt 0 d with hd | hd
  · have : k * d ≤ -d := by nlinarith
    constructor <;> linarith
  · have : k * d ≥ -d := by nlinarith
    constructor <;> linarith

/-- A grid point on the line of a pair with `primitive` and `beyond` is `P + k (Q - P)` with an
integer `k ≥ 0`. -/
lemma on_line {n : ℕ} {P Q R : Point} (hP : P ∈ grid n) (hR : R ∈ grid n)
    (hpr : A222267P.primitive P Q) (hb : A222267P.beyond n P Q)
    (hl : toR R ∈ line[ℝ, toR P, toR Q]) :
    ∃ k : ℤ, 0 ≤ k ∧ (R.1 : ℤ) = P.1 + k * ((Q.1 : ℤ) - P.1) ∧
      (R.2.1 : ℤ) = P.2.1 + k * ((Q.2.1 : ℤ) - P.2.1) ∧
      (R.2.2 : ℤ) = P.2.2 + k * ((Q.2.2 : ℤ) - P.2.2) := by
  rw [mem_line] at hl
  obtain ⟨r, h1, h2, h3⟩ := hl
  unfold A222267P.primitive A222267P.dir at hpr
  obtain ⟨c1, c2, c3, hc⟩ := bezout3 hpr
  simp only at hc
  have hc' : (c1 : ℝ) * ((Q.1 : ℝ) - P.1) + c2 * ((Q.2.1 : ℝ) - P.2.1) +
      c3 * ((Q.2.2 : ℝ) - P.2.2) = 1 := by exact_mod_cast hc
  set k : ℤ := c1 * ((R.1 : ℤ) - P.1) + c2 * ((R.2.1 : ℤ) - P.2.1) + c3 * ((R.2.2 : ℤ) - P.2.2)
    with hkdef
  have hk : (k : ℝ) = r := by
    rw [hkdef]
    push_cast
    linear_combination c1 * h1 + c2 * h2 + c3 * h3 + r * hc'
  have e1 : (R.1 : ℤ) = P.1 + k * ((Q.1 : ℤ) - P.1) := by
    have : ((R.1 : ℤ) : ℝ) = ((P.1 + k * ((Q.1 : ℤ) - P.1) : ℤ) : ℝ) := by
      push_cast; rw [hk]; exact h1
    exact_mod_cast this
  have e2 : (R.2.1 : ℤ) = P.2.1 + k * ((Q.2.1 : ℤ) - P.2.1) := by
    have : ((R.2.1 : ℤ) : ℝ) = ((P.2.1 + k * ((Q.2.1 : ℤ) - P.2.1) : ℤ) : ℝ) := by
      push_cast; rw [hk]; exact h2
    exact_mod_cast this
  have e3 : (R.2.2 : ℤ) = P.2.2 + k * ((Q.2.2 : ℤ) - P.2.2) := by
    have : ((R.2.2 : ℤ) : ℝ) = ((P.2.2 + k * ((Q.2.2 : ℤ) - P.2.2) : ℤ) : ℝ) := by
      push_cast; rw [hk]; exact h3
    exact_mod_cast this
  refine ⟨k, ?_, e1, e2, e3⟩
  by_contra hneg
  have hk1 : k ≤ -1 := by omega
  rw [mem_grid] at hP hR
  have b1 := between P.1 R.1 ((Q.1 : ℤ) - P.1) k n hk1 (by omega) (by omega) (by omega) (by omega) e1
  have b2 := between P.2.1 R.2.1 ((Q.2.1 : ℤ) - P.2.1) k n hk1 (by omega) (by omega) (by omega)
    (by omega) e2
  have b3 := between P.2.2 R.2.2 ((Q.2.2 : ℤ) - P.2.2) k n hk1 (by omega) (by omega) (by omega)
    (by omega) e3
  unfold A222267P.beyond at hb
  omega

/-- The index grows along the line of a pair: `P` is its first grid point, `Q` its second. -/
lemma idx_le {n : ℕ} {P Q R : Point} (hP : P ∈ grid n) (hR : R ∈ grid n)
    (hlt : A222267P.idx n P < A222267P.idx n Q)
    (hpr : A222267P.primitive P Q) (hb : A222267P.beyond n P Q)
    (hl : toR R ∈ line[ℝ, toR P, toR Q]) :
    A222267P.idx n P ≤ A222267P.idx n R ∧ (R ≠ P → A222267P.idx n Q ≤ A222267P.idx n R) := by
  obtain ⟨k, hk, e1, e2, e3⟩ := on_line hP hR hpr hb hl
  have hz : zi n R = zi n P + k * (zi n Q - zi n P) := by
    unfold zi; rw [e1, e2, e3]; ring
  have hlt' : zi n P < zi n Q := by
    rw [← zi_eq, ← zi_eq]; exact_mod_cast hlt
  constructor
  · have : zi n P ≤ zi n R := by rw [hz]; nlinarith
    rw [← zi_eq, ← zi_eq] at this; exact_mod_cast this
  · intro hne
    have hk1 : 1 ≤ k := by
      by_contra h0
      have : k = 0 := by omega
      apply hne
      rw [this] at e1 e2 e3
      obtain ⟨x, y, z⟩ := R
      obtain ⟨x', y', z'⟩ := P
      simp only [zero_mul, add_zero] at e1 e2 e3
      rw [show x = x' by omega, show y = y' by omega, show z = z' by omega]
    have : zi n Q ≤ zi n R := by rw [hz]; nlinarith
    rw [← zi_eq, ← zi_eq] at this; exact_mod_cast this

/-- The Schoenfield conditions on a pair. -/
def SP (n : ℕ) (P Q : Point) : Prop :=
  P ∈ grid n ∧ Q ∈ grid n ∧ A222267P.idx n P < A222267P.idx n Q ∧ A222267P.primitive P Q ∧
    A222267P.beyond n P Q

lemma line_inj {n : ℕ} {P Q P' Q' : Point} (h : SP n P Q) (h' : SP n P' Q')
    (he : line[ℝ, toR P, toR Q] = line[ℝ, toR P', toR Q']) : P = P' ∧ Q = Q' := by
  obtain ⟨hP, hQ, hlt, hpr, hb⟩ := h
  obtain ⟨hP', hQ', hlt', hpr', hb'⟩ := h'
  have mP' : toR P' ∈ line[ℝ, toR P, toR Q] := by
    rw [he]; exact left_mem_affineSpan_pair ℝ _ _
  have mQ' : toR Q' ∈ line[ℝ, toR P, toR Q] := by
    rw [he]; exact right_mem_affineSpan_pair ℝ _ _
  have mP : toR P ∈ line[ℝ, toR P', toR Q'] := by
    rw [← he]; exact left_mem_affineSpan_pair ℝ _ _
  have mQ : toR Q ∈ line[ℝ, toR P', toR Q'] := by
    rw [← he]; exact right_mem_affineSpan_pair ℝ _ _
  have i1 := (idx_le hP hP' hlt hpr hb mP').1
  have i2 := (idx_le hP' hP hlt' hpr' hb' mP).1
  have ePP : P = P' := idx_inj hP hP' (by omega)
  subst ePP
  have nQ' : Q' ≠ P := fun h => by rw [h] at hlt'; omega
  have nQ : Q ≠ P := fun h => by rw [h] at hlt; omega
  have j1 := (idx_le hP hQ' hlt hpr hb mQ').2 nQ'
  have j2 := (idx_le hP hQ hlt' hpr' hb' mQ).2 nQ
  exact ⟨rfl, idx_inj hQ hQ' (by omega)⟩

lemma step_pt (g e p q n : ℤ) (hg : 2 ≤ g) (hp0 : 0 ≤ p) (hpn : p < n) (hq0 : 0 ≤ q)
    (hqn : q < n) (he : q - p = g * e) : 0 ≤ p + e ∧ p + e < n := by
  rcases le_or_gt 0 e with h | h
  · constructor <;> nlinarith
  · constructor <;> nlinarith

lemma eq_of_int {P Q : Point} (h1 : (Q.1 : ℤ) = P.1) (h2 : (Q.2.1 : ℤ) = P.2.1)
    (h3 : (Q.2.2 : ℤ) = P.2.2) : Q = P := by
  obtain ⟨x, y, z⟩ := Q
  obtain ⟨x', y', z'⟩ := P
  simp only [Nat.cast_inj] at h1 h2 h3
  rw [h1, h2, h3]

/-- If `P` is the first grid point of a line through `Q`, then `2P - Q` is not a grid point. -/
lemma beyond_of_min {n : ℕ} {P Q : Point} (_hP : P ∈ grid n) (_hQ : Q ∈ grid n)
    (hlt : zi n P < zi n Q)
    (hmin : ∀ R ∈ grid n, toR R ∈ line[ℝ, toR P, toR Q] → zi n P ≤ zi n R) :
    A222267P.beyond n P Q := by
  by_contra hnb
  unfold A222267P.beyond at hnb
  simp only [not_or, not_lt, not_le] at hnb
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hnb
  obtain ⟨R, r1, r2, r3⟩ : ∃ R : Point, (R.1 : ℤ) = 2 * P.1 - Q.1 ∧
      (R.2.1 : ℤ) = 2 * P.2.1 - Q.2.1 ∧ (R.2.2 : ℤ) = 2 * P.2.2 - Q.2.2 :=
    ⟨((2 * (P.1 : ℤ) - Q.1).toNat, (2 * (P.2.1 : ℤ) - Q.2.1).toNat,
      (2 * (P.2.2 : ℤ) - Q.2.2).toNat), Int.toNat_of_nonneg b1, Int.toNat_of_nonneg b3,
      Int.toNat_of_nonneg b5⟩
  have hR : R ∈ grid n := mem_grid.2 ⟨by omega, by omega, by omega⟩
  have hRL : toR R ∈ line[ℝ, toR P, toR Q] := by
    rw [mem_line]
    refine ⟨-1, ?_, ?_, ?_⟩
    · have : ((R.1 : ℤ) : ℝ) = ((2 * (P.1 : ℤ) - Q.1 : ℤ) : ℝ) := by rw [r1]
      push_cast at this; rw [this]; ring
    · have : ((R.2.1 : ℤ) : ℝ) = ((2 * (P.2.1 : ℤ) - Q.2.1 : ℤ) : ℝ) := by rw [r2]
      push_cast at this; rw [this]; ring
    · have : ((R.2.2 : ℤ) : ℝ) = ((2 * (P.2.2 : ℤ) - Q.2.2 : ℤ) : ℝ) := by rw [r3]
      push_cast at this; rw [this]; ring
  have h2 := hmin R hR hRL
  have : zi n R = 2 * zi n P - zi n Q := by
    unfold zi; rw [r1, r2, r3]; ring
  omega

/-- If `Q` is the second grid point of a line through `P`, the step `Q - P` is primitive. -/
lemma prim_of_min {n : ℕ} {P Q : Point} (hP : P ∈ grid n) (hQ : Q ∈ grid n) (hQP : Q ≠ P)
    (hlt : zi n P < zi n Q)
    (hmin : ∀ R ∈ grid n, toR R ∈ line[ℝ, toR P, toR Q] → R ≠ P → zi n Q ≤ zi n R) :
    A222267P.primitive P Q := by
  by_contra hnp
  unfold A222267P.primitive A222267P.dir at hnp
  simp only at hnp
  obtain ⟨g, hg⟩ : ∃ g : ℕ, g = Nat.gcd (Nat.gcd ((Q.1 : ℤ) - P.1).natAbs
      ((Q.2.1 : ℤ) - P.2.1).natAbs) ((Q.2.2 : ℤ) - P.2.2).natAbs := ⟨_, rfl⟩
  rw [← hg] at hnp
  have d1 : (g : ℤ) ∣ (Q.1 : ℤ) - P.1 := by
    rw [hg]; exact Int.ofNat_dvd_left.2 ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
  have d2 : (g : ℤ) ∣ (Q.2.1 : ℤ) - P.2.1 := by
    rw [hg]; exact Int.ofNat_dvd_left.2 ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
  have d3 : (g : ℤ) ∣ (Q.2.2 : ℤ) - P.2.2 := by
    rw [hg]; exact Int.ofNat_dvd_left.2 (Nat.gcd_dvd_right _ _)
  obtain ⟨e1, he1⟩ := d1
  obtain ⟨e2, he2⟩ := d2
  obtain ⟨e3, he3⟩ := d3
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, zero_mul] at he1 he2 he3
    exact hQP (eq_of_int (by omega) (by omega) (by omega))
  have hg2 : (2 : ℤ) ≤ g := by omega
  have gP := mem_grid.1 hP
  have gQ := mem_grid.1 hQ
  have c1 := step_pt g e1 P.1 Q.1 n hg2 (by omega) (by omega) (by omega) (by omega) he1
  have c2 := step_pt g e2 P.2.1 Q.2.1 n hg2 (by omega) (by omega) (by omega) (by omega) he2
  have c3 := step_pt g e3 P.2.2 Q.2.2 n hg2 (by omega) (by omega) (by omega) (by omega) he3
  obtain ⟨R, r1, r2, r3⟩ : ∃ R : Point, (R.1 : ℤ) = P.1 + e1 ∧
      (R.2.1 : ℤ) = P.2.1 + e2 ∧ (R.2.2 : ℤ) = P.2.2 + e3 :=
    ⟨(((P.1 : ℤ) + e1).toNat, ((P.2.1 : ℤ) + e2).toNat, ((P.2.2 : ℤ) + e3).toNat),
      Int.toNat_of_nonneg c1.1, Int.toNat_of_nonneg c2.1, Int.toNat_of_nonneg c3.1⟩
  have hR : R ∈ grid n := mem_grid.2 ⟨by omega, by omega, by omega⟩
  have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg0
  have hRL : toR R ∈ line[ℝ, toR P, toR Q] := by
    rw [mem_line]
    refine ⟨1 / (g : ℝ), ?_, ?_, ?_⟩
    · have q1 : ((Q.1 : ℕ) : ℝ) - P.1 = g * e1 := by exact_mod_cast he1
      have q2 : ((R.1 : ℕ) : ℝ) = P.1 + e1 := by exact_mod_cast r1
      rw [q1, q2]; field_simp
    · have q1 : ((Q.2.1 : ℕ) : ℝ) - P.2.1 = g * e2 := by exact_mod_cast he2
      have q2 : ((R.2.1 : ℕ) : ℝ) = P.2.1 + e2 := by exact_mod_cast r2
      rw [q1, q2]; field_simp
    · have q1 : ((Q.2.2 : ℕ) : ℝ) - P.2.2 = g * e3 := by exact_mod_cast he3
      have q2 : ((R.2.2 : ℕ) : ℝ) = P.2.2 + e3 := by exact_mod_cast r3
      rw [q1, q2]; field_simp
  have hRP : R ≠ P := by
    intro h
    rw [h] at r1 r2 r3
    have z1 : e1 = 0 := by omega
    have z2 : e2 = 0 := by omega
    have z3 : e3 = 0 := by omega
    rw [z1, mul_zero] at he1
    rw [z2, mul_zero] at he2
    rw [z3, mul_zero] at he3
    exact hQP (eq_of_int (by omega) (by omega) (by omega))
  have h2 := hmin R hR hRL hRP
  have hzR : zi n R = zi n P + (e1 + n * e2 + n ^ 2 * e3) := by
    unfold zi; rw [r1, r2, r3]; ring
  have hzQ : zi n Q = zi n P + g * (e1 + n * e2 + n ^ 2 * e3) := by
    unfold zi
    rw [show (Q.1 : ℤ) = P.1 + g * e1 by omega, show (Q.2.1 : ℤ) = P.2.1 + g * e2 by omega,
      show (Q.2.2 : ℤ) = P.2.2 + g * e3 by omega]
    ring
  nlinarith

lemma line_surj {n : ℕ} {A B : Point} (hA : A ∈ grid n) (hB : B ∈ grid n) (hAB : A ≠ B) :
    ∃ P Q : Point, SP n P Q ∧ line[ℝ, toR A, toR B] = line[ℝ, toR P, toR Q] := by
  classical
  have mA : A ∈ (grid n).filter (fun R => toR R ∈ line[ℝ, toR A, toR B]) :=
    Finset.mem_filter.2 ⟨hA, left_mem_affineSpan_pair ℝ _ _⟩
  have mB : B ∈ (grid n).filter (fun R => toR R ∈ line[ℝ, toR A, toR B]) :=
    Finset.mem_filter.2 ⟨hB, right_mem_affineSpan_pair ℝ _ _⟩
  obtain ⟨P, hPT, hPmin⟩ := Finset.exists_min_image _ (A222267P.idx n) ⟨A, mA⟩
  have hne : (((grid n).filter (fun R => toR R ∈ line[ℝ, toR A, toR B])).erase P).Nonempty := by
    by_cases h : A = P
    · exact ⟨B, Finset.mem_erase.2 ⟨fun hb => hAB (h.trans hb.symm), mB⟩⟩
    · exact ⟨A, Finset.mem_erase.2 ⟨h, mA⟩⟩
  obtain ⟨Q, hQT, hQmin⟩ := Finset.exists_min_image _ (A222267P.idx n) hne
  obtain ⟨hQP, hQT'⟩ := Finset.mem_erase.1 hQT
  obtain ⟨hP, hPL⟩ := Finset.mem_filter.1 hPT
  obtain ⟨hQ, hQL⟩ := Finset.mem_filter.1 hQT'
  have hle : A222267P.idx n P ≤ A222267P.idx n Q := hPmin Q hQT'
  have hlt : A222267P.idx n P < A222267P.idx n Q := by
    rcases Nat.lt_or_eq_of_le hle with h | h
    · exact h
    · exact absurd (idx_inj hP hQ h).symm hQP
  have hlt' : zi n P < zi n Q := by
    rw [← zi_eq, ← zi_eq]; exact_mod_cast hlt
  have hPQ : toR P ≠ toR Q := fun h => hQP (toR_inj h).symm
  have hLeq : line[ℝ, toR A, toR B] = line[ℝ, toR P, toR Q] :=
    le_antisymm (line_le hPL hQL hPQ) (affineSpan_pair_le_of_mem_of_mem hPL hQL)
  have hb : A222267P.beyond n P Q := by
    refine beyond_of_min hP hQ hlt' fun R hR hRL => ?_
    have := hPmin R (Finset.mem_filter.2 ⟨hR, hLeq ▸ hRL⟩)
    rw [← zi_eq, ← zi_eq]; exact_mod_cast this
  have hpr : A222267P.primitive P Q := by
    refine prim_of_min hP hQ hQP hlt' fun R hR hRL hRP => ?_
    have := hQmin R (Finset.mem_erase.2 ⟨hRP, Finset.mem_filter.2 ⟨hR, hLeq ▸ hRL⟩⟩)
    rw [← zi_eq, ← zi_eq]; exact_mod_cast this
  exact ⟨P, Q, ⟨hP, hQ, hlt, hpr, hb⟩, hLeq⟩

theorem a_eq (n : ℕ) : a n = A222267P.a n := by
  classical
  unfold A222267P.a
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  symm
  have memS : ∀ pq : Point × Point, pq ∈ (A222267P.grid n ×ˢ A222267P.grid n).filter
      (fun pq => A222267P.idx n pq.1 < A222267P.idx n pq.2 ∧ A222267P.primitive pq.1 pq.2 ∧
        A222267P.beyond n pq.1 pq.2) ↔ SP n pq.1 pq.2 := by
    intro pq
    rw [Finset.mem_filter, Finset.mem_product]
    unfold SP
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  refine Nat.card_eq_of_bijective (fun pq => ⟨line[ℝ, toR pq.1.1, toR pq.1.2], ?_⟩) ⟨?_, ?_⟩
  · have h := (memS pq.1).1 pq.2
    exact ⟨pq.1.1, h.1, pq.1.2, h.2.1, fun e => by rw [e] at h; exact lt_irrefl _ h.2.2.1, rfl⟩
  · rintro ⟨⟨P, Q⟩, h⟩ ⟨⟨P', Q'⟩, h'⟩ he
    have he' := congrArg Subtype.val he
    simp only at he'
    obtain ⟨e1, e2⟩ := line_inj ((memS _).1 h) ((memS _).1 h') he'
    subst e1 e2
    rfl
  · rintro ⟨L, A, hA, B, hB, hAB, rfl⟩
    obtain ⟨P, Q, hPQ, he⟩ := line_surj hA hB hAB
    exact ⟨⟨(P, Q), (memS (P, Q)).2 hPQ⟩, Subtype.ext he.symm⟩

end A222267L

theorem OMA.solution : type_of% @OMA.S_oeis_a222267_c2.main := by
  have e : OMA.S_oeis_a222267_c2.a = A222267P.a := funext A222267L.a_eq
  rw [e]
  exact A222267P.limitP
