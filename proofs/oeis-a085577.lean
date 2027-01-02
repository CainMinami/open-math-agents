import OMAStatements.S_oeis_a085577

namespace A085577
open Finset

/-- Chosen cells at distance below 3 are equal. -/
def P (x : ℕ → ℕ → Prop) : Prop :=
  ∀ i j k l, x i j → x k l → (i - k) + (k - i) + ((j - l) + (l - j)) < 3 → i = k ∧ j = l

lemma P.s {x} (hx : P x) (a b : ℕ) : P fun i j => x (a + i) (b + j) := fun _ _ _ _ p q r => by
  have := hx _ _ _ _ p q (by omega)
  omega

open Classical in
/-- Number of chosen cells of row `i` in the first `n` columns. -/
noncomputable def F (x : ℕ → ℕ → Prop) (n i : ℕ) : ℕ := ∑ j ∈ range n, if x i j then 1 else 0

/-- The column `c` (a bit mask) may follow the columns `a`, `b`. -/
def D (a b c : ℕ) : Bool := c &&& (a ||| b ||| b <<< 1 ||| b >>> 1 ||| c <<< 1 ||| c <<< 2) == 0

/-- Largest weight of `k` columns of height `h` after the columns `a`, `b`; a cell of row `i` has weight `w i`. -/
def V (h : ℕ) (w : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, a, b => (((List.range (2 ^ h)).filter (D a b)).map fun c =>
      (∑ i ∈ range h, if c.testBit i then w i else 0) + V h w k b c).foldr max ⊥

lemma le_V (h : ℕ) (w : ℕ → ℕ) (k : ℕ) : ∀ m : ℕ → ℕ,
    (∀ j, m j < 2 ^ h ∧ D (m j) (m (j + 1)) (m (j + 2))) →
    ∑ t ∈ range k, ∑ i ∈ range h, (if (m (t + 2)).testBit i then w i else 0) ≤ V h w k (m 0) (m 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro m a
    rw [sum_range_succ', add_comm, V]
    exact List.le_max_of_le
      (List.mem_map.2 ⟨m 2, List.mem_filter.2 ⟨List.mem_range.2 (a 2).1, (a 0).2⟩, rfl⟩)
      (Nat.add_le_add_left (ih (fun j => m (j + 1)) fun j => a (j + 1)) _)

/-- Weighted count in `h` rows from row `s` and `n` columns. -/
lemma strip {x} (hx : P x) (h : ℕ) (w : ℕ → ℕ) (s n : ℕ) :
    ∑ i ∈ range h, w i * F x n (s + i) ≤ V h w n 0 0 := by
  classical
  -- the columns as bit masks, after two empty columns
  let m j := Nat.ofBits fun i : Fin h => decide (1 < j ∧ x (s + i) (j - 2))
  have b j i : (m j).testBit i ↔ i < h ∧ 1 < j ∧ x (s + i) (j - 2) := by
    by_cases q : i < h <;> simp [m, Nat.testBit_ofBits, q]
  have z j (hj : j < 2) : m j = 0 := Nat.eq_of_testBit_eq fun i => by
    rw [Nat.zero_testBit, Bool.eq_false_iff]
    exact fun q => absurd ((b j i).1 q).2.1 (by omega)
  have u j i k l (p : (m j).testBit i) (q : (m k).testBit l)
      (r : (i - l) + (l - i) + ((j - k) + (k - j)) < 3) : i = l ∧ j = k := by
    have p := (b _ _).1 p
    have q := (b _ _).1 q
    have := hx _ _ _ _ p.2.2 q.2.2 (by omega)
    omega
  have d j : D (m j) (m (j + 1)) (m (j + 2)) := by
    refine beq_iff_eq.2 (Nat.eq_of_testBit_eq fun i => ?_)
    rw [Nat.zero_testBit, Bool.eq_false_iff]
    intro q
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at q
    rcases q with ⟨q, ((((p | p) | ⟨_, p⟩) | p) | ⟨_, p⟩) | ⟨_, p⟩⟩ <;>
      have := u _ _ _ _ q p (by omega) <;> omega
  have a := le_V h w n m fun j => ⟨Nat.ofBits_lt_two_pow _, d j⟩
  rw [z 0 (by omega), z 1 (by omega), sum_comm] at a
  refine (sum_le_sum fun i hi => ?_).trans a
  rw [F, mul_sum]
  refine (sum_congr rfl fun t _ => ?_).le
  by_cases q : x (s + i) t <;> simp [b, q, mem_range.1 hi]

/-- Two overlapping strips with weights that add up to 5 in each of ten rows. -/
lemma ten {x} (hx : P x) (n : ℕ) (hn : 9 ≤ n) : ∑ i ∈ range 10, F x n i ≤ 2 * n := by
  induction n using Nat.strong_induction_on generalizing x with | _ n ih
  by_cases h : n < 18
  · have a : ∀ n < 18, 9 ≤ n → V 7 (fun i => 5 - (i - 2)) n 0 0 + V 7 (fun i => 5 - (4 - i)) n 0 0 <
        5 * (2 * n + 1) := by decide +kernel
    have b := (add_le_add (strip hx 7 (fun i => 5 - (i - 2)) 0 n)
      (strip hx 7 (fun i => 5 - (4 - i)) 3 n)).trans_lt (a n h hn)
    simp [sum_range_succ] at b ⊢
    omega
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have a := ih 9 (by omega) hx le_rfl
    have b := ih m (by omega) (x := fun i j => x i (9 + j))
      (by simpa only [zero_add] using hx.s 0 9) (by omega)
    simp only [F, sum_range_add, sum_add_distrib, zero_add] at a b ⊢
    omega

/-! For `9 ≤ n ≤ 18`: a strip of `H n` rows at the top and at the bottom and one of `L n` rows between them.
The weights fall or rise by 1 per row where strips overlap, and add up to `A n` in each row. -/
def A (n : ℕ) := if n < 14 then 5 else 3
def H (n : ℕ) := if n < 10 then 5 else 7
def L (n : ℕ) := n + 2 * A n - 2 - 2 * H n

set_option maxHeartbeats 1000000 in
lemma square (n : ℕ) (hn : n ≠ 5) {x} (hx : P x) : 5 * ∑ i ∈ range n, F x n i ≤ n ^ 2 + 4 := by
  induction n using Nat.strong_induction_on generalizing x with | _ n ih
  obtain h | h | h : n < 9 ∨ (8 < n ∧ n < 19) ∨ 18 < n := by omega
  · have a : ∀ n < 9, n ≠ 5 → 5 * V n (fun _ => 1) n 0 0 ≤ n ^ 2 + 4 := by decide +kernel
    have b := strip hx n (fun _ => 1) 0 n
    simp only [one_mul, zero_add] at b
    have := a n h hn
    omega
  · have a : ∀ n < 19, 8 < n → V (H n) (fun i => A n - (i - (H n - A n))) n 0 0 +
        V (H n) (fun i => A n - (A n - 1 - i)) n 0 0 +
        V (L n) (fun i => A n - (A n - 1 - i) - (A n - (L n - i))) n 0 0 <
        A n * ((n ^ 2 + 4) / 5 + 1) := by decide +kernel
    have b := (add_le_add (add_le_add (strip hx _ _ 0 n) (strip hx _ _ (n - H n) n))
      (strip hx _ _ (H n + 1 - A n) n)).trans_lt (a n h.2 h.1)
    clear a ih
    obtain ⟨h, g⟩ := h
    interval_cases n <;> simp [A, H, L, sum_range_succ] at b ⊢ <;> omega
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 10 ≤ n by omega)
    have a := ih m (by omega) (by omega) hx
    have b := ten (x := fun i j => x (m + i) j) (by simpa only [zero_add] using hx.s m 0) m (by omega)
    have c := ten (x := fun i j => x j (m + i)) (fun _ _ _ _ p q r => by
      have := hx _ _ _ _ p q (by omega)
      omega) m (by omega)
    have d := ten (hx.s m m) 10 (by omega)
    simp only [F, sum_range_add, sum_add_distrib, zero_add] at a b c d ⊢
    rw [sum_comm] at c
    linarith

end A085577

open Finset A085577 OMA.S_oeis_a085577 in
theorem OMA.solution : type_of% @OMA.S_oeis_a085577.main := by
  classical
  intro n hn h5
  constructor
  · -- the most frequent value of `i + 2 * j` modulo 5
    obtain ⟨k, -, hk⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := (univ : Finset (Fin n × Fin n))) (t := range 5) (f := fun p => (p.1.1 + 2 * p.2.1) % 5)
      (n := (n ^ 2 + 4) / 5 - 1) (fun p _ => mem_range.2 (Nat.mod_lt _ (by omega))) (by
        have : 0 < n ^ 2 := by positivity
        rw [card_range, card_univ, Fintype.card_prod, Fintype.card_fin, ← sq]
        omega)
    obtain ⟨S, hS, h⟩ := exists_subset_card_eq
      (show (n ^ 2 + 4) / 5 ≤ #{p : Fin n × Fin n | (p.1.1 + 2 * p.2.1) % 5 = k} by omega)
    refine ⟨S, h, fun p hp q hq e => ?_⟩
    have a := (mem_filter.1 (hS hp)).2
    have b := (mem_filter.1 (hS hq)).2
    have c : ¬(p.1.1 = q.1.1 ∧ p.2.1 = q.2.1) := fun c => e (Prod.ext (Fin.ext c.1) (Fin.ext c.2))
    by_contra d
    rw [manhattan] at d
    obtain r | r | r | r | r : p.1.1 = q.1.1 ∨ p.1.1 = q.1.1 + 1 ∨ p.1.1 = q.1.1 + 2 ∨
      p.1.1 + 1 = q.1.1 ∨ p.1.1 + 2 = q.1.1 := by omega
    all_goals omega
  · rintro k ⟨S, rfl, hS⟩
    obtain ⟨x, hx⟩ : ∃ x : ℕ → ℕ → Prop, ∀ i j, x i j ↔ ∃ (u : i < n) (v : j < n), (⟨i, u⟩, ⟨j, v⟩) ∈ S :=
      ⟨_, fun _ _ => Iff.rfl⟩
    have a := square n h5 (x := x) fun i j k l p q r => by
      obtain ⟨_, _, p⟩ := (hx _ _).1 p
      obtain ⟨_, _, q⟩ := (hx _ _).1 q
      by_contra e
      have := hS _ p _ q (by simpa [Fin.ext_iff] using e)
      simp only [manhattan] at this
      omega
    have c (i j : Fin n) : x i j ↔ (i, j) ∈ S :=
      (hx _ _).trans ⟨fun ⟨_, _, q⟩ => q, fun q => ⟨i.2, j.2, q⟩⟩
    have b : ∑ i ∈ range n, F x n i = #S := by
      simp only [F, card_filter, sum_range, c, ← Fintype.sum_prod_type']
      simp
    omega
