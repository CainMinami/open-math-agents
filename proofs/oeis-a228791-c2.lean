import OMAStatements.S_oeis_a228791_c2
import Mathlib

/-!
Proof for A228791 on n X 3 binary arrays with no two ones adjacent horizontally or nw-se.

Credit: completing edition by @pankajarm (former edition by @ecirak42).

Plan. `Lw L` is the finite set of arrays with L rows and `card_cons` splits a count over it on
the first row. `N L r` is the number of row lists w of length L whose rows satisfy `rowOK` and
for which r followed by w has every consecutive pair allowed; `N_succ` is its transfer
recurrence and `a_succ` writes a(n + 1) as N n (1, 0, 0) + N n (1, 0, 1) (a first row with a
one on the left and no two adjacent ones). The former edition's `extend` is adjoint to this
transfer (`adj`, for the pairing `pair` of a state with a weight on rows), so by induction
(`key`) its `a (n + 1)` = total of `state n` equals the count (`a_cast`); `nc_eq` identifies the
two copies of `numeratorCoeff`. The former edition's proof (on upstream main,
proofs/oeis-a228791.lean, by @justusklocke-cloud and later provers; kept below word for word
inside the namespace `P228791`, access modifiers dropped, its final theorem renamed `pmain`)
gives both conjuncts.
-/

namespace P228791
/-- The five possible last rows, named by the positions of their ones. -/
structure Rows where
  empty : Int
  left : Int
  middle : Int
  right : Int
  outer : Int

def Rows.total (v : Rows) : Int :=
  v.empty + v.left + v.middle + v.right + v.outer

/-- A one in the new middle column forbids a one above left.
A one in the new right column forbids a one above middle.
There is no upper-left neighbor for the new left column. -/
def extend (v : Rows) : Rows :=
  ⟨v.total, v.total, v.empty + v.middle + v.right,
    v.empty + v.left + v.right + v.outer, v.empty + v.left + v.right + v.outer⟩

/-- Counts after n+1 rows. The top-left one allows the first row 100 or 101. -/
def state : Nat → Rows
  | 0 => ⟨0, 1, 0, 0, 1⟩
  | n + 1 => extend (state n)

def a : Nat → Int
  | 0 => 0
  | n + 1 => (state n).total

/-- Coefficients of (1−5x+3x²) times the generating series. -/
def productCoeff : Nat → Int
  | 0 => a 0
  | 1 => a 1 - 5 * a 0
  | n + 2 => a (n + 2) - 5 * a (n + 1) + 3 * a n

/-- Coefficients of 2x(1−x+x²). -/
def numeratorCoeff : Nat → Int
  | 1 => 2
  | 2 => -2
  | 3 => 2
  | _ => 0

/-- The factor 2^(1−n) in the source is written 2/2^n. -/
noncomputable def closedForm (n : Nat) : ℝ :=
  -((2 / (2 : ℝ)^n) * ((-11 + Real.sqrt 13) * (5 + Real.sqrt 13)^n +
    (5 - Real.sqrt 13)^n * (11 + Real.sqrt 13))) / (9 * Real.sqrt 13)

lemma rec_a (n : ℕ) : a (n + 4) = 5 * a (n + 3) - 3 * a (n + 2) := by
  simp [a, state, extend, Rows.total]; ring

lemma p2 : ∀ n, (a (n + 2) : ℝ) = closedForm (n + 2)
  | 0 => by
    have h13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
    have hpos : (0 : ℝ) < 9 * Real.sqrt 13 := by positivity
    have e2 : a 2 = 8 := by decide
    simp only [e2, closedForm, Nat.cast_ofNat]; rw [eq_div_iff hpos.ne']; linear_combination Real.sqrt 13 * h13
  | 1 => by
    have h13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
    have hpos : (0 : ℝ) < 9 * Real.sqrt 13 := by positivity
    have e3 : a 3 = 36 := by decide
    simp only [e3, closedForm, Nat.cast_ofNat]; rw [eq_div_iff hpos.ne']; linear_combination 2 * Real.sqrt 13 * h13
  | m + 2 => by
    have h13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
    have hr : (a (m + 4) : ℝ) = 5 * a (m + 3) - 3 * a (m + 2) := by exact_mod_cast rec_a m
    rw [hr, p2 m, p2 (m + 1)]
    unfold closedForm
    linear_combination
      (2 / (9 * Real.sqrt 13 * 2 ^ (m + 2)) / 4 *
        ((-11 + Real.sqrt 13) * (5 + Real.sqrt 13) ^ (m + 2) +
          (11 + Real.sqrt 13) * (5 - Real.sqrt 13) ^ (m + 2))) * h13

lemma p1 : ∀ n, productCoeff n = numeratorCoeff n
  | 0 | 1 | 2 | 3 => by decide
  | m + 4 => by have := rec_a m; show a (m + 4) - 5 * a (m + 3) + 3 * a (m + 2) = 0; omega

theorem pmain :
    (∀ n : Nat, productCoeff n = numeratorCoeff n) ∧
    (∀ n : Nat, 1 < n → (a n : ℝ) = closedForm n) :=
  ⟨p1, fun n hn => by obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩; exact p2 m⟩

end P228791


namespace Q228791
open OMA.S_oeis_a228791_c2
open Classical

/-- All arrays (lists of columns) with `L` columns. -/
def Lw : ℕ → Finset (List Row)
  | 0 => {[]}
  | L + 1 => (Finset.univ ×ˢ Lw L).image (fun p => p.1 :: p.2)

lemma mem_Lw : ∀ (L : ℕ) (l : List Row), l ∈ Lw L ↔ l.length = L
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

lemma inj : Function.Injective (fun p : Row × List Row => p.1 :: p.2) := by
  rintro ⟨c, t⟩ ⟨d, s⟩ h
  simp only [List.cons.injEq] at h
  rw [h.1, h.2]

lemma card_cons (L : ℕ) (P : List Row → Prop) [DecidablePred P] :
    ((Lw (L + 1)).filter P).card = ∑ c : Row, ((Lw L).filter (fun w => P (c :: w))).card := by
  rw [Lw, Finset.filter_image, Finset.card_image_of_injective _ inj, Finset.card_filter,
    Finset.sum_product]
  exact Finset.sum_congr rfl fun c _ => (Finset.card_filter _ _).symm

/-- Arrays with `L` more columns after a first column `c`, counted with the pair conditions. -/
noncomputable def N (L : ℕ) (c : Row) : ℕ :=
  ((Lw L).filter (fun w => (∀ r ∈ w, rowOK r) ∧ (c :: w).IsChain okPair)).card

lemma N_zero (c : Row) : N 0 c = 1 := by
  rw [N, Lw, Finset.filter_singleton, if_pos ⟨by simp, List.isChain_singleton c⟩]
  rfl

lemma N_succ (L : ℕ) (c : Row) :
    N (L + 1) c = ∑ d : Row, if rowOK d ∧ okPair c d then N L d else 0 := by
  rw [N, card_cons]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [List.isChain_cons_cons, List.forall_mem_cons]
  by_cases h : rowOK d ∧ okPair c d
  · rw [if_pos h, N]
    congr 1
    ext w
    simp [h.1, h.2]
  · rw [if_neg h]
    simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _ hw
    exact h ⟨hw.1.1, hw.2.1⟩

lemma a_zero : a 0 = 0 := by
  rw [a]
  convert Set.ncard_empty (List Row)
  ext l
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro h
  rw [List.length_eq_zero_iff] at h
  subst h
  simp [Valid]

lemma a_succ (n : ℕ) : a (n + 1) = N n (true, false, false) + N n (true, false, true) := by
  have e : {l : List Row | l.length = n + 1 ∧ Valid l} = ((Lw (n + 1)).filter Valid : Set _) := by
    ext l
    simp [mem_Lw]
  rw [a, e, Set.ncard_coe_finset, card_cons, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp [Valid, N, rowOK, add_comm]

/-- The former edition's state paired with a weight on the last row. -/
def pair (v : P228791.Rows) (w : Row → ℤ) : ℤ :=
  v.empty * w (false, false, false) + v.left * w (true, false, false) +
    v.middle * w (false, true, false) + v.right * w (false, false, true) +
      v.outer * w (true, false, true)

noncomputable def T (w : Row → ℤ) (c : Row) : ℤ :=
  ∑ d : Row, if rowOK d ∧ okPair c d then w d else 0

lemma adj (v : P228791.Rows) (w : Row → ℤ) : pair (P228791.extend v) w = pair v (T w) := by
  simp [pair, T, P228791.extend, P228791.Rows.total, Fintype.sum_prod_type, okPair, rowOK]
  ring

noncomputable def Nz (L : ℕ) (c : Row) : ℤ := N L c

lemma Nz_succ (L : ℕ) : Nz (L + 1) = T (Nz L) := by
  funext c
  simp only [Nz, T, N_succ]
  push_cast
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

lemma key : ∀ n L : ℕ, pair (P228791.state n) (Nz L) = pair (P228791.state 0) (Nz (n + L))
  | 0, L => by simp
  | n + 1, L => by
    show pair (P228791.extend (P228791.state n)) (Nz L) = _
    rw [adj, ← Nz_succ, key n (L + 1), show n + (L + 1) = n + 1 + L by omega]

lemma a_cast (n : ℕ) : (a n : ℤ) = P228791.a n := by
  cases n with
  | zero => simp [a_zero, P228791.a]
  | succ n =>
    have h := key n 0
    have h1 : Nz 0 = fun _ => 1 := funext fun c => by simp [Nz, N_zero]
    rw [h1] at h
    simp only [pair, P228791.state, mul_one, add_zero] at h
    rw [P228791.a, P228791.Rows.total, h, a_succ]
    simp [Nz]

lemma nc_eq : ∀ n, numeratorCoeff n = P228791.numeratorCoeff n
  | 0 | 1 | 2 | 3 | _ + 4 => rfl

end Q228791

theorem OMA.solution : type_of% @OMA.S_oeis_a228791_c2.main := by
  obtain ⟨h1, h2⟩ := P228791.pmain
  refine ⟨fun n => ?_, fun n hn => ?_⟩
  · have e := h1 n
    rw [Q228791.nc_eq]
    rcases n with _ | _ | n
    all_goals
      simp only [OMA.S_oeis_a228791_c2.productCoeff, Q228791.a_cast]
      exact e
  · have e := h2 n hn
    rw [← Q228791.a_cast] at e
    exact_mod_cast e
