import OMAStatements.S_oeis_a228797_c2
import Mathlib

/-!
Proof for A228797 on two-row binary arrays with no two ones adjacent horizontally or nw-se.

Credit: completing edition by @pankajarm (former edition by @ecirak42).

Plan. `Lw L` is the finite set of arrays with L columns and `card_cons` splits a count over it
on the first column. `N L c` is the number of column lists w of length L for which c followed by
w has every consecutive pair allowed; `N_succ` is its transfer recurrence and `a_succ` writes
a(n + 1) as N n (1, 0) + N n (1, 1) (a first column with a one on top). The former edition's
`extend` is adjoint to this transfer (`adj`, for the pairing `pair` of a state with a weight on
columns), so by induction (`key`) its `a (n + 1)` = total of `state n` equals the count
(`a_cast`). The former edition's proof (on upstream main, proofs/oeis-a228797.lean, by
@justusklocke-cloud and later provers; kept below word for word inside the namespace
`P228797`, access modifiers dropped, its final theorem renamed `pmain`) gives both conjuncts.
-/

namespace P228797
/-- Counts indexed by the last column, listed as (top bit, bottom bit). -/
structure Columns where
  bothZero : Int
  bottomOnly : Int
  topOnly : Int
  bothOne : Int

def Columns.total (v : Columns) : Int :=
  v.bothZero + v.bottomOnly + v.topOnly + v.bothOne

/-- End in 00 after any column. End in 01 or 11 only after 00 since a
bottom one conflicts with either one in the preceding column. End in 10
after 00 or 01 since a top one conflicts with a preceding top one. -/
def extend (v : Columns) : Columns :=
  ⟨v.total, v.bothZero, v.bothZero + v.bottomOnly, v.bothZero⟩

/-- Counts for n+1 columns. The first column is 10 or 11. -/
def state : Nat → Columns
  | 0 => ⟨0, 0, 1, 1⟩
  | n + 1 => extend (state n)

/-- The sequence starts at index one; the generating function has
constant coefficient zero. -/
def a : Nat → Int
  | 0 => 0
  | n + 1 => (state n).total

/-- Coefficients of (1+x)(1−2x−x²) A(x) = (1−x−3x²−x³) A(x). -/
def productCoeff : Nat → Int
  | 0 => a 0
  | 1 => a 1 - a 0
  | 2 => a 2 - a 1 - 3 * a 0
  | n + 3 => a (n + 3) - a (n + 2) - 3 * a (n + 1) - a n

noncomputable def closedForm (n : Nat) : ℝ :=
  (-2 * (-1 : ℝ) ^ n + (1 - Real.sqrt 2) ^ n + (1 + Real.sqrt 2) ^ n) / 2

lemma rec_a (n : ℕ) : a (n + 4) = a (n + 3) + 3 * a (n + 2) + a (n + 1) := by
  simp [a, state, extend, Columns.total]; ring

lemma p2 : ∀ n, (a (n + 1) : ℝ) = closedForm (n + 1)
  | 0 => by simp [a, state, Columns.total, closedForm]; ring
  | 1 => by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp [a, state, extend, Columns.total, closedForm]; linear_combination -h2
  | 2 => by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp [a, state, extend, Columns.total, closedForm]; linear_combination -3 * h2
  | m + 3 => by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hr : (a (m + 4) : ℝ) = a (m + 3) + 3 * a (m + 2) + a (m + 1) := by exact_mod_cast rec_a m
    rw [hr, p2 m, p2 (m + 1), p2 (m + 2)]
    unfold closedForm
    linear_combination
      -((1 - Real.sqrt 2) ^ (m + 1) * (2 - Real.sqrt 2) +
        (1 + Real.sqrt 2) ^ (m + 1) * (2 + Real.sqrt 2)) / 2 * h2

lemma p1 : ∀ n, productCoeff n = if n = 1 then 2 else 0
  | 0 | 1 | 2 | 3 => by decide
  | m + 4 => by have := rec_a m; show a (m + 4) - a (m + 3) - 3 * a (m + 2) - a (m + 1) = 0; omega

theorem pmain :
    (∀ n : Nat, productCoeff n = (if n = 1 then 2 else 0)) ∧
    (∀ n : Nat, 1 ≤ n → (a n : ℝ) = closedForm n) :=
  ⟨p1, fun n hn => by obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; exact p2 m⟩

end P228797


namespace Q228797
open OMA.S_oeis_a228797_c2
open Classical

/-- All arrays (lists of columns) with `L` columns. -/
def Lw : ℕ → Finset (List Col)
  | 0 => {[]}
  | L + 1 => (Finset.univ ×ˢ Lw L).image (fun p => p.1 :: p.2)

lemma mem_Lw : ∀ (L : ℕ) (l : List Col), l ∈ Lw L ↔ l.length = L
  | 0, l => by simp [Lw, List.length_eq_zero_iff]
  | L + 1, l => by
    simp only [Lw, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and, mem_Lw L]
    constructor
    · rintro ⟨⟨c, t⟩, h, rfl⟩
      simp [h]
    · intro h
      match l, h with
      | x :: t, h =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h
        exact ⟨(x, t), h, rfl⟩

lemma inj : Function.Injective (fun p : Col × List Col => p.1 :: p.2) := by
  rintro ⟨c, t⟩ ⟨d, s⟩ h
  simp only [List.cons.injEq] at h
  rw [h.1, h.2]

lemma card_cons (L : ℕ) (P : List Col → Prop) [DecidablePred P] :
    ((Lw (L + 1)).filter P).card = ∑ c : Col, ((Lw L).filter (fun w => P (c :: w))).card := by
  rw [Lw, Finset.filter_image, Finset.card_image_of_injective _ inj, Finset.card_filter,
    Finset.sum_product]
  exact Finset.sum_congr rfl fun c _ => (Finset.card_filter _ _).symm

/-- Arrays with `L` more columns after a first column `c`, counted with the pair conditions. -/
noncomputable def N (L : ℕ) (c : Col) : ℕ :=
  ((Lw L).filter (fun w => (c :: w).IsChain okPair)).card

lemma N_zero (c : Col) : N 0 c = 1 := by
  rw [N, Lw, Finset.filter_singleton, if_pos (List.isChain_singleton c)]
  rfl

lemma N_succ (L : ℕ) (c : Col) : N (L + 1) c = ∑ d : Col, if okPair c d then N L d else 0 := by
  rw [N, card_cons]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [List.isChain_cons_cons]
  by_cases h : okPair c d
  · simp [h, N]
  · simp [h]

lemma a_zero : a 0 = 0 := by
  rw [a]
  convert Set.ncard_empty (List Col)
  ext l
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro h
  rw [List.length_eq_zero_iff] at h
  subst h
  simp [Valid]

lemma a_succ (n : ℕ) : a (n + 1) = N n (true, false) + N n (true, true) := by
  have e : {l : List Col | l.length = n + 1 ∧ Valid l} = ((Lw (n + 1)).filter Valid : Set _) := by
    ext l
    simp [mem_Lw]
  rw [a, e, Set.ncard_coe_finset, card_cons, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.sum_bool, Fintype.sum_bool]
  simp [Valid, N, add_comm]

/-- The former edition's state paired with a weight on the last column. -/
def pair (v : P228797.Columns) (w : Col → ℤ) : ℤ :=
  v.bothZero * w (false, false) + v.bottomOnly * w (false, true) +
    v.topOnly * w (true, false) + v.bothOne * w (true, true)

noncomputable def T (w : Col → ℤ) (c : Col) : ℤ := ∑ d : Col, if okPair c d then w d else 0

lemma adj (v : P228797.Columns) (w : Col → ℤ) : pair (P228797.extend v) w = pair v (T w) := by
  simp [pair, T, P228797.extend, P228797.Columns.total, Fintype.sum_prod_type, okPair]
  ring

noncomputable def Nz (L : ℕ) (c : Col) : ℤ := N L c

lemma Nz_succ (L : ℕ) : Nz (L + 1) = T (Nz L) := by
  funext c
  simp only [Nz, T, N_succ]
  push_cast
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

lemma key : ∀ n L : ℕ, pair (P228797.state n) (Nz L) = pair (P228797.state 0) (Nz (n + L))
  | 0, L => by simp
  | n + 1, L => by
    show pair (P228797.extend (P228797.state n)) (Nz L) = _
    rw [adj, ← Nz_succ, key n (L + 1), show n + (L + 1) = n + 1 + L by omega]

lemma a_cast (n : ℕ) : (a n : ℤ) = P228797.a n := by
  cases n with
  | zero => simp [a_zero, P228797.a]
  | succ n =>
    have h := key n 0
    have h1 : Nz 0 = fun _ => 1 := funext fun c => by simp [Nz, N_zero]
    rw [h1] at h
    simp only [pair, P228797.state, mul_one, add_zero] at h
    rw [P228797.a, P228797.Columns.total, h, a_succ]
    simp [Nz]

end Q228797

theorem OMA.solution : type_of% @OMA.S_oeis_a228797_c2.main := by
  obtain ⟨h1, h2⟩ := P228797.pmain
  refine ⟨fun n => ?_, fun n hn => ?_⟩
  · have e := h1 n
    rcases n with _ | _ | _ | n
    all_goals
      simp only [OMA.S_oeis_a228797_c2.productCoeff, Q228797.a_cast]
      exact e
  · have e := h2 n hn
    rw [← Q228797.a_cast] at e
    exact_mod_cast e
