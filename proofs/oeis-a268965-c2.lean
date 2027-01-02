import OMAStatements.S_oeis_a268965_c2
import Mathlib

/-!
# Proof for `oeis-a268965-c2`

Credit: the first three conjuncts reuse the parent proof (upstream `proofs/oeis-a268965.lean`,
for the statement by @KoaOkano) with only the namespace changed; Colin Barker conjectured the
formulas.

Scope: the last conjunct counts the arrays. Split an array into its first row `r` and the rest
`A'`. The pairs of `Fin.cons r A'` are the horizontal pair of `r`, the antidiagonal pair from
`r 1` to the first row of `A'`, and the pairs of `A'`. So the number `N n x j` of arrays `A` with
`j` pairs, counting also the pair from a previous entry `x` to `A 0 0`, satisfies the recursion of
`count` taken two steps at a time, and `N n x j = count (2n) x j`. The arrays with at most one pair
then give the sum that defines `a (n+1)`.

Earlier work: none known for the count; the parent docstring describes the word encoding.
-/

namespace OMA.P_oeis_a268965_c2

open OMA.S_oeis_a268965_c2 PowerSeries Finset

theorem parent_thm :
    (∀ n : ℕ, a (n+3)+16*a (n+1)=8*a (n+2)) ∧
    ((1-4*X)^2*(PowerSeries.mk (fun n => (a n : ℚ))) = 3*X*(3-4*X)) ∧
    ∀ n : ℕ, a (n+1) = 4^n*(6*n+9) := by
  have counts (k : ℕ) : ∀ x, count k x 0 = 2^k ∧ 2 * count k x 1 = k * 2^k := by
    induction k with
    | zero => intro x; simp [count]
    | succ k ih =>
      intro x
      rw [count, count]
      constructor <;> fin_cases x <;> norm_num [colors, pow_succ] <;>
        (try split_ifs) <;> first | omega | linarith [ih 0, ih 1, ih 2]
  have f (n : ℕ) : a (n+1) = 4^n * (6*n+9) := by
    rw [a]
    simp only [colors, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have h := counts (2*n+1)
    norm_num [pow_succ, pow_mul] at h
    linarith [h 0, h 1, h 2]
  have step (n : ℕ) : a (n+3) + 16 * a (n+1) = 8 * a (n+2) := by
    rw [f (n+2), f n, f (n+1)]
    simp only [pow_succ]
    ring
  refine ⟨step, ?_, f⟩
  let F := PowerSeries.mk (fun n => (a n : ℚ))
  change (1-4*X)^2 * F = _
  rw [show (1-4*X)^2 * F = F - C 8 * (F * X^1) + C 16 * (F * X^2) by
        simp only [map_ofNat]; ring,
    show (3*X*(3-4*X) : ℚ⟦X⟧) = C 9 * X^1 - C 12 * X^2 by
        simp only [map_ofNat]; ring]
  ext n
  simp only [F, map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
  by_cases hn : n < 3
  · interval_cases n <;> norm_num [show a 0 = 0 by rfl, show a 1 = 9 from f 0, show a 2 = 60 from f 1]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ n by omega)
    have h : (a (m+3) : ℚ) + 16 * a (m+1) = 8 * a (m+2) := by exact_mod_cast step m
    simp
    linarith

/-- The pair from a previous entry `x` to the first entry `A 0 0`, if it sums to `2`. -/
def eP {n : ℕ} (x : Fin 3) (A : Fin n → Fin 2 → Fin 3) : ℕ :=
  (univ.filter fun i : Fin n => i.val = 0 ∧ x.val + (A i 0).val = 2).card

def T {n : ℕ} (x : Fin 3) (A : Fin n → Fin 2 → Fin 3) : ℕ := eP x A + hPairs A + dPairs A

def N (n : ℕ) (x : Fin 3) (j : ℕ) : ℕ :=
  (univ.filter fun A : Fin n → Fin 2 → Fin 3 => T x A = j).card

/-- `1` when two entries sum to `2`. -/
def b2 (u v : Fin 3) : ℕ := if u.val + v.val = 2 then 1 else 0

variable {n : ℕ}

theorem h_cons (r : Fin 2 → Fin 3) (A : Fin n → Fin 2 → Fin 3) :
    hPairs (Fin.cons r A : Fin (n + 1) → Fin 2 → Fin 3) =
      b2 (r 0) (r 1) + hPairs A := by
  rw [b2, hPairs, hPairs, card_filter, card_filter, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem e_cons (x : Fin 3) (r : Fin 2 → Fin 3) (A : Fin n → Fin 2 → Fin 3) :
    eP x (Fin.cons r A : Fin (n + 1) → Fin 2 → Fin 3) =
      b2 x (r 0) := by
  rw [b2, eP, card_filter, Fin.sum_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ]

theorem d_cons (r : Fin 2 → Fin 3) (A : Fin n → Fin 2 → Fin 3) :
    dPairs (Fin.cons r A : Fin (n + 1) → Fin 2 → Fin 3) = eP (r 1) A + dPairs A := by
  rw [dPairs, dPairs, eP, card_filter, card_filter, card_filter, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
  have h1 : ∀ i : Fin n, (if (0 : ℕ) = i.val + 1 + 1 ∧ (A i 1).val + (r 0).val = 2 then 1 else 0)
      = 0 := fun i => by rw [if_neg (by omega)]
  simp only [h1, zero_add]
  have h2 : ∀ i : Fin n, (if i.val + 1 = 0 + 1 ∧ (r 1).val + (A i 0).val = 2 then 1 else 0) =
      (if i.val = 0 ∧ (r 1).val + (A i 0).val = 2 then 1 else 0) := by
    intro i
    by_cases h : i.val = 0 <;> simp [h]
  have h3 : ∀ i j : Fin n, (if j.val + 1 = i.val + 1 + 1 ∧ (A i 1).val + (A j 0).val = 2
      then 1 else 0) = (if j.val = i.val + 1 ∧ (A i 1).val + (A j 0).val = 2 then 1 else 0) := by
    intro i j
    by_cases h : j.val = i.val + 1 <;> simp [h]
  simp only [h2, h3]
  have h0 : (if (0 : ℕ) = 0 + 1 ∧ (r 1).val + (r 0).val = 2 then 1 else 0) = 0 := by
    rw [if_neg (by omega)]
  rw [h0, zero_add]

theorem T_cons (x : Fin 3) (r : Fin 2 → Fin 3) (A : Fin n → Fin 2 → Fin 3) :
    T x (Fin.cons r A : Fin (n + 1) → Fin 2 → Fin 3) =
      b2 x (r 0) + b2 (r 0) (r 1) + T (r 1) A := by
  rw [T, T, e_cons, h_cons, d_cons]
  ring

theorem split (P : (Fin (n + 1) → Fin 2 → Fin 3) → Prop) [DecidablePred P] :
    (univ.filter P).card = ∑ r : Fin 2 → Fin 3,
      (univ.filter fun A : Fin n → Fin 2 → Fin 3 => P (Fin.cons r A)).card := by
  rw [card_filter, ← (Fin.consEquiv (fun _ => Fin 2 → Fin 3)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  rw [card_filter]
  rfl

theorem sum_two (f : (Fin 2 → Fin 3) → ℕ) :
    ∑ r : Fin 2 → Fin 3, f r = ∑ y0 : Fin 3, ∑ y1 : Fin 3, f ![y0, y1] := by
  rw [← (finTwoArrowEquiv (Fin 3)).symm.sum_comp, Fintype.sum_prod_type]
  rfl

theorem shift (c : ℕ) (y : Fin 3) (j : ℕ) :
    (univ.filter fun A : Fin n → Fin 2 → Fin 3 => c + T y A = j).card =
      if c ≤ j then N n y (j - c) else 0 := by
  split_ifs with h
  · rw [N]
    congr 1
    ext A
    simp only [mem_filter, mem_univ, true_and]
    omega
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro A _
    omega

theorem count_succ (k : ℕ) (x : Fin 3) (j : ℕ) :
    count (k + 1) x j = ∑ y : Fin 3, (if b2 x y ≤ j then count k y (j - b2 x y) else 0) := by
  rw [count, Fin.sum_univ_three]
  simp only [colors, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]
  cases j with
  | zero =>
    have pt : ∀ y : Fin 3, (if x.val + y.val = 2 then 0 else count k y 0) =
        (if b2 x y ≤ 0 then count k y (0 - b2 x y) else 0) := by
      intro y
      rw [b2]
      by_cases h : x.val + y.val = 2 <;> simp [h]
    simp only [pt]
  | succ m =>
    have pt : ∀ y : Fin 3, (if x.val + y.val = 2 then count k y m else count k y (m + 1)) =
        (if b2 x y ≤ m + 1 then count k y (m + 1 - b2 x y) else 0) := by
      intro y
      rw [b2]
      by_cases h : x.val + y.val = 2 <;> simp [h]
    simp only [pt]

/-- The summand of the two-step recursion. -/
def G2 (n : ℕ) (x : Fin 3) (j : ℕ) (y0 y1 : Fin 3) : ℕ :=
  if b2 x y0 + b2 y0 y1 ≤ j then N n y1 (j - (b2 x y0 + b2 y0 y1)) else 0

theorem N_eq (n : ℕ) : ∀ x j, N n x j = count (2 * n) x j := by
  induction n with
  | zero =>
    intro x j
    have hT : ∀ A : Fin 0 → Fin 2 → Fin 3, T x A = 0 := by
      intro A
      simp [T, eP, hPairs, dPairs]
    rw [N, count]
    by_cases hj : j = 0
    · rw [if_pos hj, hj]
      simp [hT]
    · rw [if_neg hj, card_eq_zero, filter_eq_empty_iff]
      intro A _
      rw [hT]
      exact Ne.symm hj
  | succ n ih =>
    intro x j
    rw [N, split, show 2 * (n + 1) = (2 * n + 1) + 1 by ring, count_succ]
    simp only [T_cons]
    have hG : ∀ r : Fin 2 → Fin 3,
        (univ.filter fun A : Fin n → Fin 2 → Fin 3 =>
          b2 x (r 0) + b2 (r 0) (r 1) + T (r 1) A = j).card = G2 n x j (r 0) (r 1) := by
      intro r
      rw [shift, G2]
    rw [sum_congr rfl fun r _ => hG r, sum_two]
    refine sum_congr rfl fun y0 _ => ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [G2]
    by_cases h : b2 x y0 ≤ j
    · rw [if_pos h, count_succ]
      refine sum_congr rfl fun y1 _ => ?_
      rw [ih]
      split_ifs <;> first | rfl | omega | (congr 1; omega)
    · rw [if_neg h]
      refine sum_eq_zero fun y1 _ => ?_
      rw [if_neg (by omega)]

theorem count_thm : ∀ n : ℕ, 1 ≤ n → (arrays n).ncard = a n := by
  intro n hn
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hset : arrays (n + 1) = ((univ.filter fun A : Fin (n + 1) → Fin 2 → Fin 3 =>
      hPairs A + dPairs A ≤ 1 : Finset _) : Set (Fin (n + 1) → Fin 2 → Fin 3)) := by
    ext A
    simp [arrays]
  rw [hset, Set.ncard_coe_finset, split, a]
  simp only [colors, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [show count (2 * n + 1) 0 0 + count (2 * n + 1) 0 1 +
      (count (2 * n + 1) 1 0 + count (2 * n + 1) 1 1 +
        (count (2 * n + 1) 2 0 + count (2 * n + 1) 2 1)) =
      ∑ x : Fin 3, (count (2 * n + 1) x 0 + count (2 * n + 1) x 1) by
    rw [Fin.sum_univ_three]; ring]
  rw [sum_two]
  refine sum_congr rfl fun x _ => ?_
  rw [count_succ, count_succ, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  have hcons : ∀ A : Fin n → Fin 2 → Fin 3,
      hPairs (Fin.cons ![x, y] A : Fin (n + 1) → Fin 2 → Fin 3) +
        dPairs (Fin.cons ![x, y] A : Fin (n + 1) → Fin 2 → Fin 3) =
      b2 x y + T y A := by
    intro A
    rw [h_cons, d_cons, T]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  simp only [hcons]
  have hle : (univ.filter fun A : Fin n → Fin 2 → Fin 3 => b2 x y + T y A ≤ 1).card =
      (univ.filter fun A : Fin n → Fin 2 → Fin 3 => b2 x y + T y A = 0).card +
      (univ.filter fun A : Fin n → Fin 2 → Fin 3 => b2 x y + T y A = 1).card := by
    rw [card_filter, card_filter, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun A _ => ?_
    split_ifs <;> omega
  rw [hle, shift, shift]
  simp only [← N_eq]

theorem edition_thm :
    (∀ n : ℕ, a (n+3)+16*a (n+1)=8*a (n+2)) ∧
    ((1-4*X)^2*(PowerSeries.mk (fun n => (a n : ℚ))) = 3*X*(3-4*X)) ∧
    (∀ n : ℕ, a (n+1) = 4^n*(6*n+9)) ∧
    ∀ n : ℕ, 1 ≤ n → (arrays n).ncard = a n :=
  ⟨parent_thm.1, parent_thm.2.1, parent_thm.2.2, count_thm⟩

end OMA.P_oeis_a268965_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a268965_c2.main := OMA.P_oeis_a268965_c2.edition_thm
