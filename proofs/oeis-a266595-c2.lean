import OMAStatements.S_oeis_a266595_c2
import Mathlib

namespace OMA.OEISA266595C2

open OMA.S_oeis_a266595_c2

open OMA.S_oeis_a266595_c2

open PowerSeries

theorem state_succ (t : ℕ) (i : ℤ) :
    state (t + 1) i = eca 37 (state t (i - 1)) (state t i) (state t (i + 1)) := rfl

theorem s1 (i : ℤ) : state 1 i = decide (i = 0 ∨ i < -1 ∨ 1 < i) := by
  rw [state_succ]
  show eca 37 (decide (i - 1 = 0)) (decide (i = 0)) (decide (i + 1 = 0)) = _
  rcases (by omega : i ≤ -2 ∨ 2 ≤ i ∨ (-1 ≤ i ∧ i ≤ 1)) with q | q | q
  · rw [decide_eq_false (by omega : ¬(i - 1 = 0)), decide_eq_false (by omega : ¬(i = 0)),
      decide_eq_false (by omega : ¬(i + 1 = 0)),
      decide_eq_true (by omega : i = 0 ∨ i < -1 ∨ 1 < i)]
    decide
  · rw [decide_eq_false (by omega : ¬(i - 1 = 0)), decide_eq_false (by omega : ¬(i = 0)),
      decide_eq_false (by omega : ¬(i + 1 = 0)),
      decide_eq_true (by omega : i = 0 ∨ i < -1 ∨ 1 < i)]
    decide
  · obtain ⟨q1, q2⟩ := q
    interval_cases i <;> decide

theorem s2 (i : ℤ) : state 2 i = decide (-1 ≤ i ∧ i ≤ 1) := by
  rw [state_succ, s1, s1, s1]
  rcases (by omega : i ≤ -3 ∨ 3 ≤ i ∨ (-2 ≤ i ∧ i ≤ 2)) with q | q | q
  · rw [decide_eq_true (by omega : i - 1 = 0 ∨ i - 1 < -1 ∨ 1 < i - 1),
      decide_eq_true (by omega : i = 0 ∨ i < -1 ∨ 1 < i),
      decide_eq_true (by omega : i + 1 = 0 ∨ i + 1 < -1 ∨ 1 < i + 1),
      decide_eq_false (by omega : ¬(-1 ≤ i ∧ i ≤ 1))]
    decide
  · rw [decide_eq_true (by omega : i - 1 = 0 ∨ i - 1 < -1 ∨ 1 < i - 1),
      decide_eq_true (by omega : i = 0 ∨ i < -1 ∨ 1 < i),
      decide_eq_true (by omega : i + 1 = 0 ∨ i + 1 < -1 ∨ 1 < i + 1),
      decide_eq_false (by omega : ¬(-1 ≤ i ∧ i ≤ 1))]
    decide
  · obtain ⟨q1, q2⟩ := q
    interval_cases i <;> decide

theorem stepE (t : ℕ) (h : ∀ i : ℤ, state t i = decide (-1 ≤ i ∧ i ≤ 1)) (i : ℤ) :
    state (t + 1) i = decide (i < -2 ∨ 2 < i) := by
  rw [state_succ, h, h, h]
  rcases (by omega : i ≤ -3 ∨ 3 ≤ i ∨ (-2 ≤ i ∧ i ≤ 2)) with q | q | q
  · rw [decide_eq_false (by omega : ¬(-1 ≤ i - 1 ∧ i - 1 ≤ 1)),
      decide_eq_false (by omega : ¬(-1 ≤ i ∧ i ≤ 1)),
      decide_eq_false (by omega : ¬(-1 ≤ i + 1 ∧ i + 1 ≤ 1)),
      decide_eq_true (by omega : i < -2 ∨ 2 < i)]
    decide
  · rw [decide_eq_false (by omega : ¬(-1 ≤ i - 1 ∧ i - 1 ≤ 1)),
      decide_eq_false (by omega : ¬(-1 ≤ i ∧ i ≤ 1)),
      decide_eq_false (by omega : ¬(-1 ≤ i + 1 ∧ i + 1 ≤ 1)),
      decide_eq_true (by omega : i < -2 ∨ 2 < i)]
    decide
  · obtain ⟨q1, q2⟩ := q
    interval_cases i <;> decide

theorem stepO (t : ℕ) (h : ∀ i : ℤ, state t i = decide (i < -2 ∨ 2 < i)) (i : ℤ) :
    state (t + 1) i = decide (-1 ≤ i ∧ i ≤ 1) := by
  rw [state_succ, h, h, h]
  rcases (by omega : i ≤ -4 ∨ 4 ≤ i ∨ (-3 ≤ i ∧ i ≤ 3)) with q | q | q
  · rw [decide_eq_true (by omega : i - 1 < -2 ∨ 2 < i - 1),
      decide_eq_true (by omega : i < -2 ∨ 2 < i),
      decide_eq_true (by omega : i + 1 < -2 ∨ 2 < i + 1),
      decide_eq_false (by omega : ¬(-1 ≤ i ∧ i ≤ 1))]
    decide
  · rw [decide_eq_true (by omega : i - 1 < -2 ∨ 2 < i - 1),
      decide_eq_true (by omega : i < -2 ∨ 2 < i),
      decide_eq_true (by omega : i + 1 < -2 ∨ 2 < i + 1),
      decide_eq_false (by omega : ¬(-1 ≤ i ∧ i ≤ 1))]
    decide
  · obtain ⟨q1, q2⟩ := q
    interval_cases i <;> decide

theorem pat (k : ℕ) : (∀ i : ℤ, state (2 * k + 2) i = decide (-1 ≤ i ∧ i ≤ 1)) ∧
    (∀ i : ℤ, state (2 * k + 3) i = decide (i < -2 ∨ 2 < i)) := by
  induction k with
  | zero => exact ⟨s2, stepE 2 s2⟩
  | succ k ih =>
    have h1 : ∀ i : ℤ, state (2 * (k + 1) + 2) i = decide (-1 ≤ i ∧ i ≤ 1) :=
      stepO (2 * k + 3) ih.2
    exact ⟨h1, stepE (2 * (k + 1) + 2) h1⟩

theorem white_even (k : ℕ) : white (2 * k + 2) = 4 * k + 2 := by
  have h := (pat k).1
  have e : ((Finset.range (2 * (2 * k + 2) + 1)).filter fun i : ℕ =>
      state (2 * k + 2) ((i : ℤ) - ((2 * k + 2 : ℕ) : ℤ)) = false) =
      Finset.range (2 * k + 1) ∪ Finset.Icc (2 * k + 4) (4 * k + 4) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Icc, h,
      decide_eq_false_iff_not]
    omega
  have d : Disjoint (Finset.range (2 * k + 1)) (Finset.Icc (2 * k + 4) (4 * k + 4)) := by
    rw [Finset.disjoint_left]
    intro i
    simp only [Finset.mem_range, Finset.mem_Icc]
    omega
  show ((Finset.range (2 * (2 * k + 2) + 1)).filter fun i : ℕ =>
      state (2 * k + 2) ((i : ℤ) - ((2 * k + 2 : ℕ) : ℤ)) = false).card = 4 * k + 2
  rw [e, Finset.card_union_of_disjoint d, Finset.card_range, Nat.card_Icc]
  omega

theorem white_odd (k : ℕ) : white (2 * k + 3) = 5 := by
  have h := (pat k).2
  have e : ((Finset.range (2 * (2 * k + 3) + 1)).filter fun i : ℕ =>
      state (2 * k + 3) ((i : ℤ) - ((2 * k + 3 : ℕ) : ℤ)) = false) =
      Finset.Icc (2 * k + 1) (2 * k + 5) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, h, decide_eq_false_iff_not]
    omega
  show ((Finset.range (2 * (2 * k + 3) + 1)).filter fun i : ℕ =>
      state (2 * k + 3) ((i : ℤ) - ((2 * k + 3 : ℕ) : ℤ)) = false).card = 5
  rw [e, Nat.card_Icc]
  omega

theorem aE (n : ℕ) (hn : 2 ≤ n) (he : Even n) : (a n : ℤ) = 2 * n - 2 := by
  obtain ⟨r, hr⟩ := he
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 2 := ⟨r - 1, by omega⟩
  have h : a (2 * k + 2) = 4 * k + 2 := white_even k
  rw [h]
  push_cast
  ring

theorem aO (n : ℕ) (hn : 3 ≤ n) (ho : Odd n) : (a n : ℤ) = 5 := by
  obtain ⟨r, hr⟩ := ho
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 3 := ⟨r - 1, by omega⟩
  have h : a (2 * k + 3) = 5 := white_odd k
  rw [h]
  rfl

theorem closed (n : ℕ) (hn : 1 < n) :
    2 * (a n : ℤ) = 2 * (-1) ^ n * n + 2 * n - 7 * (-1) ^ n + 3 := by
  rcases Nat.even_or_odd n with he | ho
  · rw [aE n hn he, he.neg_one_pow]
    ring
  · have h3 : 3 ≤ n := by
      obtain ⟨r, hr⟩ := ho
      omega
    rw [aO n h3 ho, ho.neg_one_pow]
    ring

theorem rec_main (n : ℕ) (hn : 5 < n) : (a n : ℤ) = 2 * a (n - 2) - a (n - 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  have s1 : m + 6 - 2 = m + 4 := by omega
  have s2 : m + 6 - 4 = m + 2 := by omega
  rw [s1, s2]
  rcases Nat.even_or_odd (m + 6) with he | ho
  · obtain ⟨r, hr⟩ := he
    rw [aE (m + 6) (by omega) ⟨r, hr⟩, aE (m + 4) (by omega) ⟨r - 1, by omega⟩,
      aE (m + 2) (by omega) ⟨r - 2, by omega⟩]
    push_cast
    ring
  · obtain ⟨r, hr⟩ := ho
    rw [aO (m + 6) (by omega) ⟨r, hr⟩, aO (m + 4) (by omega) ⟨r - 1, by omega⟩,
      aO (m + 2) (by omega) ⟨r - 2, by omega⟩]
    norm_num

theorem avN : a 0 = 0 ∧ a 1 = 2 ∧ a 2 = 2 ∧ a 3 = 5 ∧ a 4 = 6 ∧ a 5 = 5 := by
  decide +kernel

theorem av0 : (a 0 : ℤ) = 0 := by
  exact_mod_cast avN.1

theorem av1 : (a 1 : ℤ) = 2 := by
  exact_mod_cast avN.2.1

theorem av2 : (a 2 : ℤ) = 2 := by
  exact_mod_cast avN.2.2.1

theorem av3 : (a 3 : ℤ) = 5 := by
  exact_mod_cast avN.2.2.2.1

theorem av4 : (a 4 : ℤ) = 6 := by
  exact_mod_cast avN.2.2.2.2.1

theorem av5 : (a 5 : ℤ) = 5 := by
  exact_mod_cast avN.2.2.2.2.2

def CF (n : ℕ) : Prop :=
    (a n : ℤ) - 2 * (if 2 ≤ n then (a (n - 2) : ℤ) else 0) +
        (if 4 ≤ n then (a (n - 4) : ℤ) else 0)
      = 2 * (if n = 1 then 1 else 0) + 2 * (if n = 2 then 1 else 0) + (if n = 3 then 1 else 0)
        + 2 * (if n = 4 then 1 else 0) - 3 * (if n = 5 then 1 else 0)

theorem gf_lemma (h : ∀ n : ℕ, CF n) :
    PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) ^ 2 * (1 + X) ^ 2) =
      (X * (2 + 2 * X + X ^ 2 + 2 * X ^ 3 - 3 * X ^ 4) : PowerSeries ℤ) := by
  have e1 : PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) ^ 2 * (1 + X) ^ 2)
      = PowerSeries.mk (fun n => (a n : ℤ))
        - (2 : ℕ) • (PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 2)
        + PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 4 := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have e2 : (X * (2 + 2 * X + X ^ 2 + 2 * X ^ 3 - 3 * X ^ 4) : ℤ⟦X⟧)
      = (2 : ℕ) • X ^ 1 + (2 : ℕ) • X ^ 2 + X ^ 3 + (2 : ℕ) • X ^ 4 - (3 : ℕ) • X ^ 5 := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [e1, e2]
  ext n
  have hn := h n
  unfold CF at hn
  simp only [map_add, map_sub, map_nsmul]
  simp only [coeff_mul_X_pow', coeff_mk, coeff_X_pow, nsmul_eq_mul, Nat.cast_ofNat]
  linarith [hn]

theorem cf0 : CF 0 := by
  unfold CF
  norm_num [av0]

theorem cf1 : CF 1 := by
  unfold CF
  norm_num [av1]

theorem cf2 : CF 2 := by
  unfold CF
  norm_num [av2, av0]

theorem cf3 : CF 3 := by
  unfold CF
  norm_num [av3, av1]

theorem cf4 : CF 4 := by
  unfold CF
  norm_num [av4, av2, av0]

theorem cf5 : CF 5 := by
  unfold CF
  norm_num [av5, av3, av1]

theorem cf_ge (n : ℕ) (hn : 6 ≤ n) : CF n := by
  unfold CF
  have h := rec_main n (by omega)
  rw [if_pos (show 2 ≤ n by omega), if_pos (show 4 ≤ n by omega),
    if_neg (show ¬ n = 1 by omega), if_neg (show ¬ n = 2 by omega),
    if_neg (show ¬ n = 3 by omega), if_neg (show ¬ n = 4 by omega),
    if_neg (show ¬ n = 5 by omega)]
  linarith

theorem cf_all (n : ℕ) : CF n := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ 6 ≤ n)
    with h | h | h | h | h | h | h
  · subst h
    exact cf0
  · subst h
    exact cf1
  · subst h
    exact cf2
  · subst h
    exact cf3
  · subst h
    exact cf4
  · subst h
    exact cf5
  · exact cf_ge n h

theorem main' : 
    (∀ n : ℕ, 1 < n → 2 * (a n : ℤ) = 2 * (-1) ^ n * n + 2 * n - 7 * (-1) ^ n + 3) ∧
    (∀ n : ℕ, 5 < n →
      (a n : ℤ) = 2 * a (n - 2) - a (n - 4)) ∧
    mk (fun n => (a n : ℤ)) * ((1 - X) ^ 2 * (1 + X) ^ 2) =
      (X * (2 + 2 * X + X ^ 2 + 2 * X ^ 3 - 3 * X ^ 4) : PowerSeries ℤ)
    := by
  exact ⟨closed, rec_main, gf_lemma cf_all⟩

end OMA.OEISA266595C2

theorem OMA.solution : type_of% @OMA.S_oeis_a266595_c2.main := by
  exact OMA.OEISA266595C2.main'
