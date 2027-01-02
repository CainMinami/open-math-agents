import OMAStatements.S_oeis_a000274_c2
import Mathlib

/-!
# Proof for `oeis-a000274-c2`

Credit: the first conjunct uses the final reduction of the parent proof of the floor formula
(upstream `proofs/oeis-a000274.lean`, for the statement by @justusklocke-cloud): the first
conjunct in `edition_thm` is its `floor_thm`, copied. The sign of `n!/e - D n` comes from
Mathlib's bounds for alternating series. The formula itself is Corollary 3 of Sela Fried's note
on A000274.

Scope: the second conjunct counts the permutations. `List.permutations'` inserts `n+1` into every
slot of every permutation of `1..n`. Inserting `n+1` into a word with `j` successions gives `j - 1`
successions in the `j` slots inside a succession, `j + 1` in the slot right after `n`, and `j` in
the other slots. This gives the recursion for the number `s n k` of permutations with `k`
successions, and by induction `s (N+1) k = choose N k * R (N-k)` with `R` the A000255 sequence,
`R m = D m + D (m+1)`.

Earlier work: the insertion argument and the formula `choose (n-1) k * A000255 (n-1-k)` for
permutations with `k` successions are classical (Roselle 1968; see the A000274 and A000255
entries); no Lean proof of them is known to us.
-/

namespace OMA.P_oeis_a000274_c2

open Finset OMA.S_oeis_a000274_c2
open scoped Nat

theorem floor_derangements (n : ℕ) :
    ⌊(n ! : ℝ) / Real.exp 1⌋ = (numDerangements n : ℤ) - if Even n then 1 else 0 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (-1 : ℝ)).tendsto_sum_nat
  have ha : Antitone fun i : ℕ => (i ! : ℝ)⁻¹ := fun a b h => by dsimp only; gcongr
  have D : ∀ m : ℕ, (numDerangements m : ℝ) =
      m ! * ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * (i ! : ℝ)⁻¹ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Int.cast_natCast, numDerangements_succ, sum_range_succ _ (m + 1), Nat.factorial_succ]
      push_cast
      rw [ih]
      field_simp
      ring
  have f0 : (0 : ℝ) < n ! := by positivity
  have p : (n ! : ℝ) * ((n + 1)! : ℝ)⁻¹ ≤ 1 :=
    mul_inv_le_one_of_le₀ (by exact_mod_cast Nat.factorial_le n.le_succ) (by positivity)
  rw [div_eq_mul_inv, ← Real.exp_neg, Real.exp_eq_exp_ℝ, Int.floor_eq_iff]
  push_cast [D n]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  all_goals
    have l := mul_le_mul_of_nonneg_left (ha.alternating_series_le_tendsto h (k + 1)) f0.le
    have u := mul_le_mul_of_nonneg_left (ha.tendsto_le_alternating_series h (k + 1)) f0.le
    have q := mul_lt_mul_of_pos_left (inv_strictAnti₀ (by positivity)
      (Nat.cast_lt.2 ((Nat.factorial_lt (2 * k).succ_pos).2 (2 * k + 1).lt_succ_self))) f0
    rw [mul_add_one] at l u
    rw [sum_range_succ _ (2 * k + 2)] at u
  rw [sum_range_succ _ (2 * k + 1)] at l u
  all_goals
    simp [pow_succ, pow_mul, mul_add, f0.ne'] at l u q ⊢
    constructor <;> linarith

open List

/-- The sum of `f` over the numbers of successions of all permutations of `1..n`. -/
def T (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ((range' 1 n).reverse.permutations'.map fun l => f (succs l)).sum

theorem key (a : ℕ) (l : List ℕ) (h : ∀ x ∈ l, x ≤ a) (f : ℕ → ℕ) :
    ((permutations'Aux (a + 1) l).map fun u => f (succs u)).sum + (succs l + l.count a) * f (succs l) =
      succs l * f (succs l - 1) + l.count a * f (succs l + 1) + (l.length + 1) * f (succs l) := by
  induction l generalizing f with
  | nil => simp [permutations'Aux, succs]
  | cons x t ih =>
    have e : x ≠ a + 2 := by have := h x (by simp); omega
    cases t with
    | nil =>
      simp [permutations'Aux, succs, count_singleton, e]
      split_ifs <;> omega
    | cons y v =>
      have hy := h y (by simp)
      have H := ih (fun z hz => h z (mem_cons_of_mem _ hz)) fun s => f ((if y = x + 1 then 1 else 0) + s)
      have e' : y ≠ a + 2 := by omega
      simp [permutations'Aux, succs, Function.comp_def, count_cons (a := a) (b := x), e, e'] at H ⊢
      generalize succs (y :: v) = s, count a (y :: v) = c at H ⊢
      cases s <;> split_ifs at H ⊢ <;> (try omega) <;> simp [add_comm 1] at H ⊢ <;>
        ring_nf at H ⊢ <;> linarith

theorem T_succ (n : ℕ) (f : ℕ → ℕ) : T (n + 1 + 1) f + T (n + 1) (fun s => (s + 1) * f s) =
    T (n + 1) fun s => s * f (s - 1) + f (s + 1) + (n + 2) * f s := by
  have e : (range' 1 (n + 1 + 1)).reverse = (n + 2) :: (range' 1 (n + 1)).reverse := by
    rw [range'_concat]; simp; omega
  rw [T, e, permutations', map_flatMap, flatMap_def, sum_flatten, List.map_map, T, T, ← sum_map_add]
  refine congrArg List.sum (map_congr_left fun l hl => ?_)
  have hl := (mem_permutations'.1 hl).trans (reverse_perm _)
  have := key (n + 1) l (fun x hx => by have := hl.subset hx; simp at this; omega) f
  rwa [hl.length_eq, hl.count_eq, count_eq_one_of_mem (nodup_range' 1) (by simp), length_range',
    one_mul] at this

/-- The A000255 sequence. -/
def R (m : ℕ) := numDerangements m + numDerangements (m + 1)

theorem hR (N j : ℕ) : N.choose j * R (N + 1 - j) + (j + 1) * (N.choose j * R (N - j)) =
    (j + 1) * (N.choose (j + 1) * R (N - (j + 1))) + (N + 2) * (N.choose j * R (N - j)) := by
  rcases Nat.lt_or_ge N j with h | h
  · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (h.trans j.lt_succ_self)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  have := congrArg (· * R (m - 1)) (Nat.choose_succ_right_eq (j + m) j)
  cases m <;> simp [add_assoc, Nat.add_sub_add_left, R, numDerangements_add_two,
      -mul_eq_mul_right_iff] at this ⊢ <;>
    linarith

theorem closed (N : ℕ) : ∀ k, T (N + 1) (fun s => if s = k then 1 else 0) =
    N.choose k * R (N - k) := by
  induction N with
  | zero => intro k; cases k <;> simp [T, R, succs, permutations', permutations'Aux]
  | succ N ih =>
    intro k
    have H := T_succ N fun s => if s = k then 1 else 0
    have e : ∀ s, (s + 1) * (if s = k then 1 else 0) = (k + 1) * (if s = k then 1 else 0) :=
      fun s => by split_ifs <;> omega
    have e' : ∀ s, s * (if s - 1 = k then 1 else 0) = (k + 1) * (if s = k + 1 then 1 else 0) :=
      fun s => by split_ifs <;> omega
    simp only [T, e, e', sum_map_add, sum_map_mul_left] at H ih ⊢
    have I := hR N k
    cases k <;> simp [ih, add_mul, Nat.choose_succ_succ'] at H I ⊢ <;> omega

theorem count_thm (n : ℕ) : ((twoSucc n).ncard : ℚ) = a n := by
  have hn : (range' 1 n).reverse.permutations'.Nodup :=
    (permutations_perm_permutations' _).nodup_iff.1
      (nodup_permutations _ (nodup_reverse.2 (nodup_range' 1)))
  have e : (twoSucc n).ncard = T n fun s => if s = 2 then 1 else 0 := by
    rw [show twoSucc n = (range' 1 n).reverse.permutations'.toFinset.filter (succs · = 2) by
      ext l; simp [twoSucc], Set.ncard_coe_finset, card_filter, sum_toFinset _ hn, T]
  rw [e]
  rcases n with _ | N
  · simp [T, succs, a]
  rw [closed, a]
  rcases N with _ | _ | M <;> simp [R, numDerangements_add_two, Nat.cast_choose_two] <;> ring

theorem edition_thm : type_of% @OMA.S_oeis_a000274_c2.main := by
  refine ⟨?_, count_thm⟩
  rintro (_|k) hn
  · omega
  unfold a
  rw [Nat.succ_sub_one, floor_derangements, floor_derangements, numDerangements_succ]
  rcases Nat.even_or_odd k with he | he <;> simp [he, he.neg_one_pow, Nat.not_even_iff_odd.2] <;> ring

end OMA.P_oeis_a000274_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a000274_c2.main := OMA.P_oeis_a000274_c2.edition_thm
