import OMAStatements.S_oeis_a202440_c2
import Mathlib

/-!
Proof for A202440 on (n+2) X 3 binary arrays avoiding 001 and 110 in rows, columns and
nw-to-se diagonals.

Credit: completing edition by @pankajarm (former edition by @ecirak42).

Plan. `Lw L` is the finite set of row lists of length L and `card_cons` splits a count over it
on the first row. `C L u v` is the number of row lists w of length L such that u, v, w is an
array counted by the entry; `C_zero` and `C_succ` give its transfer recurrence. `enc2 u v` is
the former edition's state number of two rows (`e` numbers a row by its bits, left entry as
bit 0), and `E8`, `E64` are the bijections of rows and row pairs with `Fin 8` and `Fin 64`.
The facts `fact_ok0`, `fact_comp`, `fact_next` (the former edition's row check, triple check
and shift on the encoded rows) are checked by `decide +kernel` over the 64 or 512 cases, so
its `step` is the transfer of `C` (`step_eq`) and its `count n (enc2 u v)` is `C n u v`
(`count_eq`); summing over the 64 states gives `a_cast`. The former edition's proof (on
upstream main, proofs/oeis-a202440.lean, by @justusklocke-cloud and later provers; kept below
word for word inside the namespace `P202440`, its final theorem renamed `pmain`) gives both
conjuncts; `num_eq` identifies the two copies of `numerator`.
-/

namespace P202440
/-- Bits are numbered from the left-hand edge of a row. -/
def bit (w j : Nat) : Bool := w.testBit j

/-- A triple avoids 001 and 110 exactly when equal first and second bits
force the third to be equal as well. -/
def allowed (x y z : Bool) : Bool := (x != y) || (y == z)

def rowOK (w : Nat) : Bool := allowed (bit w 0) (bit w 1) (bit w 2)

/-- Append row c below the two rows stored in s. Check the new row,
three vertical triples and the unique northwest-to-southeast triple. -/
def compatible (s : Fin 64) (c : Fin 8) : Bool :=
  let u := s.val / 8
  let v := s.val % 8
  rowOK u && rowOK v && rowOK c.val &&
    allowed (bit u 0) (bit v 0) (bit c.val 0) &&
    allowed (bit u 1) (bit v 1) (bit c.val 1) &&
    allowed (bit u 2) (bit v 2) (bit c.val 2) &&
    allowed (bit u 0) (bit v 1) (bit c.val 2)

def targets (s : Fin 64) : Finset (Fin 8) :=
  Finset.univ.filter (fun c => compatible s c = true)

def nextPair (s : Fin 64) (c : Fin 8) : Fin 64 :=
  ⟨(8 * s.val + c.val) % 64, Nat.mod_lt _ (by decide)⟩

def step (f : Fin 64 → Int) (s : Fin 64) : Int :=
  ∑ c ∈ targets s, f (nextPair s c)

/-- The number of ways to append n rows to a particular initial pair. -/
def count : Nat → Fin 64 → Int
  | 0, s => if rowOK (s.val / 8) && rowOK (s.val % 8) then 1 else 0
  | n + 1, s => step (count n) s

def total (n : Nat) : Int := ∑ s : Fin 64, count n s

/-- The OEIS sequence starts at one. Its generating series has zero
constant coefficient. -/
def a : Nat → Int
  | 0 => 0
  | n + 1 => total (n + 1)

def fourth (f : Nat → Int) : Int := f 4 - 4*f 3 + 6*f 2 - 4*f 1 + f 0

/-- Coefficients after multiplying the ordinary generating series by (1-x)^4. -/
def productCoeff : Nat → Int
  | 0 => a 0
  | 1 => a 1 - 4*a 0
  | 2 => a 2 - 4*a 1 + 6*a 0
  | 3 => a 3 - 4*a 2 + 6*a 1 - 4*a 0
  | n + 4 => fourth (fun j => a (n+j))

/-- Coefficients of 2x(40-91x+76x²-25x³+2x⁴). -/
def numerator : Nat → Int
  | 1 => 80
  | 2 => -182
  | 3 => 152
  | 4 => -50
  | 5 => 4
  | _ => 0

def G (n : Nat) (s : Fin 64) : Int :=
  count (n + 5) s - 3 * count (n + 4) s + 2 * count (n + 3) s + 2 * count (n + 2) s
    - 3 * count (n + 1) s + count n s

lemma G_succ (n : Nat) (s : Fin 64) : G (n + 1) s = step (G n) s := by
  simp only [G, count, step, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

lemma G_all (n : Nat) : ∀ s, G (n + 2) s = 0 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    intro s
    rw [G_succ, funext ih]
    simp [step]

lemma D_all (n : Nat) :
    total (n + 6) - 4 * total (n + 5) + 6 * total (n + 4) - 4 * total (n + 3) + total (n + 2) = 0 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have h : ∑ s : Fin 64, G (n + 2) s = 0 := Finset.sum_eq_zero fun s _ => G_all n s
    unfold G at h
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
    unfold total at *
    linarith

theorem pmain :
    (∀ n : Nat, fourth (fun j => a (n+(j+2))) = 0) ∧
    (∀ n : Nat, productCoeff n = numerator n) := by
  refine ⟨D_all, fun n => ?_⟩
  rcases n with _ | _ | _ | _ | _ | _ | m
  · rfl
  all_goals first | exact D_all m | decide +kernel

end P202440


namespace Q202440
open OMA.S_oeis_a202440_c2

instance (x y z : Bool) : Decidable (avoids x y z) := by unfold avoids; infer_instance
instance : DecidablePred rowOK := fun r => by unfold rowOK; infer_instance
instance (r s t : Row) : Decidable (triple r s t) := by unfold triple; infer_instance

open Classical

/-- All arrays (lists of rows) with `L` rows. -/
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

/-- Row lists w of length `L` such that u, v, w is an array counted by the entry. -/
noncomputable def C (L : ℕ) (u v : Row) : ℕ :=
  ((Lw L).filter (fun w => (∀ r ∈ u :: v :: w, rowOK r) ∧ Triples (u :: v :: w))).card

lemma C_zero (u v : Row) : C 0 u v = if rowOK u ∧ rowOK v then 1 else 0 := by
  rw [C, Lw, Finset.filter_singleton]
  by_cases h : rowOK u ∧ rowOK v
  · rw [if_pos ⟨by simp [h.1, h.2], trivial⟩, if_pos h]
    rfl
  · rw [if_neg (fun h' => h ⟨h'.1 u (by simp), h'.1 v (by simp)⟩), if_neg h]
    rfl

lemma C_succ (L : ℕ) (u v : Row) :
    C (L + 1) u v = ∑ c : Row,
      if rowOK u ∧ rowOK v ∧ rowOK c ∧ triple u v c then C L v c else 0 := by
  rw [C, card_cons]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : rowOK u ∧ rowOK v ∧ rowOK c ∧ triple u v c
  · rw [if_pos h, C]
    congr 1
    ext w
    simp only [Finset.mem_filter, List.forall_mem_cons, Triples]
    constructor
    · rintro ⟨hl, ⟨_, h2⟩, _, h4⟩
      exact ⟨hl, h2, h4⟩
    · rintro ⟨hl, h2, h4⟩
      obtain ⟨hu, -, -, ht⟩ := h
      exact ⟨hl, ⟨hu, h2⟩, ht, h4⟩
  · rw [if_neg h]
    simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _ hw
    simp only [List.forall_mem_cons, Triples] at hw
    obtain ⟨⟨h1, h2, h3, -⟩, h4, -⟩ := hw
    exact h ⟨h1, h2, h3, h4⟩

/-- The former edition's number of a row: bit 0 left, bit 1 middle, bit 2 right. -/
def e (r : Row) : ℕ := r.1.toNat + 2 * r.2.1.toNat + 4 * r.2.2.toNat

lemma e_lt : ∀ r : Row, e r < 8 := by decide

def e8 (r : Row) : Fin 8 := ⟨e r, e_lt r⟩

def dec (k : ℕ) : Row := (k.testBit 0, k.testBit 1, k.testBit 2)

/-- The former edition's state of two consecutive rows u, v. -/
def enc2 (u v : Row) : Fin 64 :=
  ⟨8 * e u + e v, by have := e_lt u; have := e_lt v; omega⟩

def E8 : Row ≃ Fin 8 where
  toFun := e8
  invFun k := dec k.val
  left_inv := by intro r; revert r; decide
  right_inv := by intro k; revert k; decide

def E64 : Row × Row ≃ Fin 64 where
  toFun p := enc2 p.1 p.2
  invFun s := (dec (s.val / 8), dec (s.val % 8))
  left_inv := by intro p; revert p; decide
  right_inv := by intro s; revert s; decide

lemma fact_ok0 : ∀ u v : Row,
    P202440.count 0 (enc2 u v) = if rowOK u ∧ rowOK v then 1 else 0 := by
  decide +kernel

lemma fact_comp : ∀ u v c : Row,
    P202440.compatible (enc2 u v) (e8 c) = decide (rowOK u ∧ rowOK v ∧ rowOK c ∧ triple u v c) := by
  decide +kernel

lemma fact_next : ∀ u v c : Row, P202440.nextPair (enc2 u v) (e8 c) = enc2 v c := by
  decide +kernel

lemma step_eq (f : Fin 64 → ℤ) (u v : Row) :
    P202440.step f (enc2 u v) = ∑ c : Row,
      if rowOK u ∧ rowOK v ∧ rowOK c ∧ triple u v c then f (enc2 v c) else 0 := by
  rw [P202440.step, P202440.targets, Finset.sum_filter]
  rw [← Fintype.sum_equiv E8 (fun c => if P202440.compatible (enc2 u v) (e8 c) = true
    then f (P202440.nextPair (enc2 u v) (e8 c)) else 0) _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [fact_comp, fact_next, decide_eq_true_iff]

lemma count_eq : ∀ (n : ℕ) (u v : Row), P202440.count n (enc2 u v) = C n u v
  | 0, u, v => by
    rw [fact_ok0, C_zero]
    split_ifs <;> simp
  | n + 1, u, v => by
    rw [show P202440.count (n + 1) (enc2 u v) = P202440.step (P202440.count n) (enc2 u v) from rfl,
      step_eq, C_succ]
    push_cast
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs
    · exact count_eq n v c
    · rfl

lemma a_pos (n : ℕ) : a (n + 1) = ∑ u : Row, ∑ v : Row, C (n + 1) u v := by
  have e : {l : List Row | l.length = n + 1 + 2 ∧ (∀ r ∈ l, rowOK r) ∧ Triples l} =
      ((Lw (n + 1 + 2)).filter (fun l => (∀ r ∈ l, rowOK r) ∧ Triples l) : Set _) := by
    ext l
    simp [mem_Lw]
  rw [a, if_neg (Nat.succ_ne_zero n), e, Set.ncard_coe_finset, card_cons]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [card_cons]
  rfl

lemma a_cast (n : ℕ) : (a n : ℤ) = P202440.a n := by
  cases n with
  | zero => simp [a, P202440.a]
  | succ n =>
    rw [a_pos, P202440.a, P202440.total]
    rw [← Fintype.sum_equiv E64 (fun p => P202440.count (n + 1) (enc2 p.1 p.2)) _ (fun _ => rfl)]
    simp only [count_eq]
    push_cast
    exact (Fintype.sum_prod_type (fun p : Row × Row => (C (n + 1) p.1 p.2 : ℤ))).symm

lemma num_eq : ∀ n, numerator n = P202440.numerator n
  | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl

end Q202440

theorem OMA.solution : type_of% @OMA.S_oeis_a202440_c2.main := by
  obtain ⟨h1, h2⟩ := P202440.pmain
  refine ⟨fun n => ?_, fun n => ?_⟩
  · have e := h1 n
    simp only [Q202440.a_cast]
    exact e
  · have e := h2 n
    rw [Q202440.num_eq]
    rcases n with _ | _ | _ | _ | n
    all_goals
      simp only [OMA.S_oeis_a202440_c2.productCoeff, Q202440.a_cast]
      exact e
