import OMAStatements.S_oeis_a133552_c2
import Mathlib

/-!
Proof for A133552 on binary words with at most 4 of every 6 adjacent bits set.

Credit: completing edition by @pankajarm (former edition by @ecirak42).

Plan. `R p` is the list of the last five bits of p, most recent first, padded with zero bits,
and `ext r w` checks, bit by bit, that the new bit with the five before it has at most four set
bits. `good_snoc` and `good_append` show that `Good (p ++ w)` is `Good p` together with
`ext (R p) w`, so the words counted are those with `ext (R []) w` (`count_words`). `E r` is the
former edition's state number of five bits; the facts `fact_W`, `fact_S`, `fact_31` and the count
facts are checked by `decide` over the 32 or 64 cases. By induction, the former edition's
`count n (E r)` is the number of words w of length n with `ext r w` (`count_eq`, splitting on the
first bit with `card_cons`), so its `a` is the count here (`a_fun`). The former edition's proof
(on upstream main, proofs/oeis-a133552.lean, by @justusklocke-cloud and later provers; kept below
word for word inside the namespace `P133552`, its final theorem renamed `pmain`) gives Barker's
formulas, and `pc_eq` identifies its copy of `productCoeff` with the statement's.
-/

namespace P133552
/-- The number of ones among the five remembered bits. -/
def weight (s : Fin 32) : Nat :=
  ((List.range 5).filter (fun j => s.val.testBit j)).length

/-- Append one bit and retain the most recent five bits. -/
def shift (s : Fin 32) (b : Nat) : Fin 32 :=
  ⟨(2 * s.val + b) % 32, Nat.mod_lt _ (by decide)⟩

/-- Count completions by their next bit. A zero is allowed if the suffix
has at most four ones. A one is allowed if the suffix has at most three. -/
def step (v : Fin 32 → Int) (s : Fin 32) : Int :=
  if weight s ≤ 4 then
    v (shift s 0) + (if weight s < 4 then v (shift s 1) else 0)
  else 0

/-- Number of allowed n-bit continuations. State 31 already contains five
ones and is unreachable from the initial all-zero suffix. -/
def count : Nat → Fin 32 → Int
  | 0, s => if s.val = 31 then 0 else 1
  | n + 1, s => step (count n) s

def a (n : Nat) : Int := count n 0

/-- The conjectured recurrence with every term moved to the left. The
argument f supplies consecutive terms from index n through n+15. -/
def deviation (f : Nat → Int) : Int :=
  f 15 - f 14 - f 13 - f 12 - f 10 - 2 * f 9 + 2 * f 7 + 2 * f 6 + f 3 - f 0

/-- Coefficient of the product of a polynomial and an ordinary power series.
The list gives the polynomial coefficients in ascending degree. -/
def productCoeff (f : Nat → Int) : List Int → Nat → Int
  | [], _ => 0
  | c :: _, 0 => c * f 0
  | c :: cs, n + 1 => c * f (n + 1) + productCoeff f cs n

def denominator : List Int := [1,-1,-1,-1,0,-1,-2,0,2,2,0,0,1,0,0,-1]

def numeratorCoeff : Nat → Int
  | 0 | 1 | 2 | 3 | 13 | 14 => 1
  | 4 | 5 => 2
  | 6 | 8 => -2
  | 7 => -3
  | 10 | 11 => -1
  | _ => 0
def V : ℕ → List ℤ
  | 0 => (List.finRange 32).map (count 0)
  | k + 1 => (List.finRange 32).map (step fun t => (V k).getD t 0)

theorem cV (k) : count k = fun s : Fin 32 => (V k).getD s 0 := by
  induction k <;> ext <;> simp_all [V, count, List.getD_eq_getElem?_getD]

theorem dv (n) : ∀ s, deviation (fun j => count (n + j) s) = 0 := by
  induction n with
  | zero => simpa [cV] using (by decide +kernel : ∀ s : Fin 32, deviation (fun j => (V j).getD s 0) = 0)
  | succ n ih =>
    intro s
    have := ih (shift s 0); have := ih (shift s 1)
    simp only [Nat.add_right_comm n 1, count]
    simp only [deviation, step] at *
    split_ifs <;> linarith




theorem pmain :
    (∀ n : Nat, deviation (fun j => a (n + j)) = 0) ∧
    (∀ n : Nat, productCoeff a denominator n = numeratorCoeff n) :=
  ⟨(dv · 0), fun n => if h : n < 15 then by
    rw [show a = fun j => (V j).getD 0 0 by ext; simp [a, cV]]; exact (by decide +kernel : ∀ n : Fin 15, productCoeff (fun j => (V j).getD 0 0) denominator n = numeratorCoeff n) ⟨n, h⟩ else by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 15 := ⟨n - 15, by omega⟩
    have := dv m 0
    have : productCoeff a [-1] m = -a m := by cases m <;> simp [productCoeff]
    simp [deviation, productCoeff, denominator, numeratorCoeff, a, add_assoc] at *
    linarith⟩

end P133552


namespace Q133552
open OMA.S_oeis_a133552_c2

/-- All lists of booleans of length `L`. -/
def Lw : ℕ → Finset (List Bool)
  | 0 => {[]}
  | L + 1 => (Lw L).image (List.cons false) ∪ (Lw L).image (List.cons true)

lemma mem_Lw : ∀ (L : ℕ) (l : List Bool), l ∈ Lw L ↔ l.length = L
  | 0, l => by simp [Lw, List.length_eq_zero_iff]
  | L + 1, l => by
    simp only [Lw, Finset.mem_union, Finset.mem_image, mem_Lw L]
    constructor
    · rintro (⟨t, h, rfl⟩ | ⟨t, h, rfl⟩) <;> simp [h]
    · intro h
      match l, h with
      | x :: t, h =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h
        cases x
        · exact Or.inl ⟨t, h, rfl⟩
        · exact Or.inr ⟨t, h, rfl⟩

lemma card_cons (L : ℕ) (P : List Bool → Prop) [DecidablePred P] :
    ((Lw (L + 1)).filter P).card =
      ((Lw L).filter (fun w => P (false :: w))).card +
        ((Lw L).filter (fun w => P (true :: w))).card := by
  rw [Lw, Finset.filter_union, Finset.card_union_of_disjoint, Finset.filter_image,
    Finset.filter_image, Finset.card_image_of_injective _ List.cons_injective,
    Finset.card_image_of_injective _ List.cons_injective]
  · rw [Finset.disjoint_left]
    intro l h1 h2
    simp only [Finset.mem_filter, Finset.mem_image] at h1 h2
    obtain ⟨⟨t, -, rfl⟩, -⟩ := h1
    obtain ⟨⟨s, -, hs⟩, -⟩ := h2
    simp at hs

/-- The state of the former edition for the last five bits `r` (most recent first). -/
def E (r : List Bool) : Fin 32 :=
  ⟨(r.foldr (fun x acc => x.toNat + 2 * acc) 0) % 32, Nat.mod_lt _ (by norm_num)⟩

lemma fact_W : ∀ x0 x1 x2 x3 x4 : Bool,
    P133552.weight (E [x0, x1, x2, x3, x4]) = [x0, x1, x2, x3, x4].count true := by
  decide

lemma fact_S : ∀ b x0 x1 x2 x3 x4 : Bool,
    P133552.shift (E [x0, x1, x2, x3, x4]) b.toNat = E [b, x0, x1, x2, x3] := by
  decide

lemma fact_c0 : ∀ x0 x1 x2 x3 x4 : Bool, [x0, x1, x2, x3, x4].count true ≤ 4 →
    [false, x0, x1, x2, x3].count true ≤ 4 := by
  decide

lemma fact_c1 : ∀ x0 x1 x2 x3 x4 : Bool, [x0, x1, x2, x3, x4].count true < 4 →
    [true, x0, x1, x2, x3].count true ≤ 4 := by
  decide

lemma fact_f : ∀ x0 x1 x2 x3 x4 : Bool,
    [false, x0, x1, x2, x3, x4].count true ≤ 4 ↔ [x0, x1, x2, x3, x4].count true ≤ 4 := by
  decide

lemma fact_t : ∀ x0 x1 x2 x3 x4 : Bool,
    [true, x0, x1, x2, x3, x4].count true ≤ 4 ↔ [x0, x1, x2, x3, x4].count true < 4 := by
  decide

lemma fact_31 : ∀ x0 x1 x2 x3 x4 : Bool, [x0, x1, x2, x3, x4].count true ≤ 4 →
    (E [x0, x1, x2, x3, x4]).val ≠ 31 := by
  decide

/-- The continuation `w` keeps at most four set bits in every six, after the last five bits
`r` (most recent first). -/
def ext : List Bool → List Bool → Bool
  | _, [] => true
  | r, b :: w => decide ((b :: r).count true ≤ 4) && ext (b :: r.take 4) w

lemma count_eq : ∀ (n : ℕ) (r : List Bool), r.length = 5 → r.count true ≤ 4 →
    P133552.count n (E r) = (((Lw n).filter (fun w => ext r w = true)).card : ℤ)
  | 0, r, hl, hc => by
    match r, hl with
    | [x0, x1, x2, x3, x4], _ =>
      have h31 := fact_31 x0 x1 x2 x3 x4 hc
      simp [P133552.count, Lw, Finset.filter_singleton, ext, h31]
  | n + 1, r, hl, hc => by
    match r, hl with
    | [x0, x1, x2, x3, x4], _ =>
      have hW := fact_W x0 x1 x2 x3 x4
      have hS0 := fact_S false x0 x1 x2 x3 x4
      have hS1 := fact_S true x0 x1 x2 x3 x4
      simp only [Bool.toNat_false, Bool.toNat_true] at hS0 hS1
      rw [card_cons, Nat.cast_add]
      have eF : (Lw n).filter (fun w => ext [x0, x1, x2, x3, x4] (false :: w) = true) =
          (Lw n).filter (fun w => ext [false, x0, x1, x2, x3] w = true) := by
        apply Finset.filter_congr
        intro w _
        simp only [ext, Bool.and_eq_true, decide_eq_true_eq]
        have : (false :: [x0, x1, x2, x3, x4]).count true ≤ 4 := (fact_f x0 x1 x2 x3 x4).mpr hc
        simp only [this, true_and]; rfl
      have ih0 := count_eq n [false, x0, x1, x2, x3] rfl (fact_c0 x0 x1 x2 x3 x4 hc)
      rw [eF, ← ih0, ← hS0]
      simp only [P133552.count, P133552.step, hW, if_pos hc]
      by_cases h : [x0, x1, x2, x3, x4].count true < 4
      · rw [if_pos h]
        have eT : (Lw n).filter (fun w => ext [x0, x1, x2, x3, x4] (true :: w) = true) =
            (Lw n).filter (fun w => ext [true, x0, x1, x2, x3] w = true) := by
          apply Finset.filter_congr
          intro w _
          simp only [ext, Bool.and_eq_true, decide_eq_true_eq]
          have : (true :: [x0, x1, x2, x3, x4]).count true ≤ 4 := (fact_t x0 x1 x2 x3 x4).mpr h
          simp only [this, true_and]; rfl
        have ih1 := count_eq n [true, x0, x1, x2, x3] rfl (fact_c1 x0 x1 x2 x3 x4 h)
        rw [eT, ← ih1, ← hS1]
      · rw [if_neg h]
        have eT : (Lw n).filter (fun w => ext [x0, x1, x2, x3, x4] (true :: w) = true) = ∅ := by
          apply Finset.filter_false_of_mem
          intro w _
          simp only [ext, Bool.and_eq_true, decide_eq_true_eq, not_and]
          intro h'
          exact absurd ((fact_t x0 x1 x2 x3 x4).mp h') h
        rw [eT]
        simp

/-- The last five bits of `p`, most recent first, padded with zero bits. -/
def R (p : List Bool) : List Bool := (p.reverse ++ List.replicate 5 false).take 5

lemma count_pad : ∀ (l : List Bool) (k m : ℕ),
    ((l ++ List.replicate m false).take k).count true = (l.take k).count true
  | [], k, m => by simp [List.take_replicate, List.count_replicate]
  | x :: l, 0, m => by simp
  | x :: l, k + 1, m => by
    simp only [List.cons_append, List.take_succ_cons, List.count_cons, count_pad l k m]

lemma count_R (p : List Bool) : (R p).count true = (p.reverse.take 5).count true :=
  count_pad _ _ _

lemma R_snoc (p : List Bool) (b : Bool) : R (p ++ [b]) = b :: (R p).take 4 := by
  simp [R, List.reverse_append, List.take_take]

lemma good_snoc (p : List Bool) (b : Bool) :
    Good (p ++ [b]) ↔ Good p ∧ (b :: R p).count true ≤ 4 := by
  have hc : (b :: R p).count true = ((p ++ [b]).reverse.take 6).count true := by
    rw [List.reverse_append]
    simp only [List.reverse_singleton, List.singleton_append, List.take_succ_cons, List.count_cons,
      count_R]
  rw [hc]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · have := h i (by simp; omega)
      rwa [List.take_append_of_le_length hi] at this
    · have := h (p.length + 1) (by simp)
      rwa [show p.length + 1 = (p ++ [b]).length by simp, List.take_length] at this
  · rintro ⟨h1, h2⟩ i hi
    simp only [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_or_ge i (p.length + 1) with h | h
    · rw [List.take_append_of_le_length (by omega)]
      exact h1 i (by omega)
    · rw [show i = (p ++ [b]).length by simp; omega, List.take_length]
      exact h2

lemma good_append : ∀ (w p : List Bool), Good (p ++ w) ↔ Good p ∧ ext (R p) w = true
  | [], p => by simp [ext]
  | b :: w, p => by
    rw [show p ++ b :: w = (p ++ [b]) ++ w by simp, good_append w (p ++ [b]), good_snoc, R_snoc]
    simp only [ext, Bool.and_eq_true, decide_eq_true_eq]
    tauto

lemma good_nil : Good [] := by
  intro i hi
  simp

lemma count_words (n : ℕ) : a n = ((Lw n).filter (fun w => ext (R []) w = true)).card := by
  rw [a, ← Set.ncard_coe_finset]
  congr 1
  ext l
  simp only [Set.mem_setOf_eq, Finset.coe_filter, mem_Lw]
  have := good_append l []
  simp only [List.nil_append] at this
  rw [this]
  simp [good_nil]

lemma a_fun : (fun k => (a k : Int)) = P133552.a := by
  funext n
  rw [count_words, P133552.a, show (0 : Fin 32) = E (R []) by decide, count_eq n (R []) (by decide) (by decide)]

lemma pc_eq : ∀ (f : Nat → Int) (l : List Int) (n : Nat),
    productCoeff f l n = P133552.productCoeff f l n
  | f, [], n => by simp [productCoeff, P133552.productCoeff]
  | f, c :: cs, 0 => by simp [productCoeff, P133552.productCoeff]
  | f, c :: cs, n + 1 => by simp [productCoeff, P133552.productCoeff, pc_eq f cs n]

end Q133552

theorem OMA.solution : type_of% @OMA.S_oeis_a133552_c2.main := by
  obtain ⟨h1, h2⟩ := P133552.pmain
  refine ⟨fun n => ?_, fun n => ?_⟩
  · have := h1 n
    rw [← Q133552.a_fun] at this
    exact this
  · rw [Q133552.a_fun, Q133552.pc_eq]
    exact h2 n
