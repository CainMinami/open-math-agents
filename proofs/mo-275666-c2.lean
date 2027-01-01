import OMAStatements.S_mo_275666_c2
import Mathlib

namespace Triangular275666

open OMA.S_mo_275666_c2

lemma two_T (a : ℕ) : 2 * T a = a * (a + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self a).two_dvd

lemma T_cases (a : ℕ) (h : 0 < a) : T a = 1 ∨ T a = 3 ∨ 6 ≤ T a := by
  have h2 := two_T a
  rcases Nat.lt_or_ge a 3 with h3 | h3
  · interval_cases a
    · left; rfl
    · right; left; rfl
  · right; right; nlinarith

lemma odd_sq (u : ℤ) (hu : Odd u) : ∃ t : ℕ, u ^ 2 = 8 * (T t : ℤ) + 1 := by
  have key : ∀ t : ℕ, (2 * (t : ℤ) + 1) ^ 2 = 8 * (T t : ℤ) + 1 := by
    intro t
    have : 2 * (T t : ℤ) = t * (t + 1) := by exact_mod_cast two_T t
    linear_combination (-4 : ℤ) * this
  obtain ⟨m, rfl⟩ := hu
  rcases le_or_gt 0 m with h | h
  · lift m to ℕ using h
    exact ⟨m, key m⟩
  · obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m - 1 by omega)
    refine ⟨t, ?_⟩
    rw [← key t, ← ht]; ring

/-- Every natural number is a sum of four triangular numbers, zero allowed. -/
lemma four (n : ℕ) : ∃ a b c d : ℕ, T a + T b + T c + T d = n := by
  obtain ⟨w, x, y, z, h⟩ := Nat.sum_four_squares (2 * n + 1)
  have h' : (w : ℤ) ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 2 * n + 1 := by exact_mod_cast h
  have ho : Odd ((w : ℤ) + x + y + z) := by
    have h1 : Odd ((w : ℤ) ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) := ⟨n, h'⟩
    simpa [Int.odd_add, Int.even_add, Int.even_pow, Int.odd_pow, parity_simps] using h1
  obtain ⟨a, ha⟩ := odd_sq (w + x + y + z) ho
  obtain ⟨b, hb⟩ := odd_sq (w + x - y - z) (by
    have : (w : ℤ) + x - y - z = w + x + y + z - 2 * (y + z) := by ring
    rw [this]; exact ho.sub_even (even_two_mul _))
  obtain ⟨c, hc⟩ := odd_sq (w - x + y - z) (by
    have : (w : ℤ) - x + y - z = w + x + y + z - 2 * (x + z) := by ring
    rw [this]; exact ho.sub_even (even_two_mul _))
  obtain ⟨d, hd⟩ := odd_sq (w - x - y + z) (by
    have : (w : ℤ) - x - y + z = w + x + y + z - 2 * (x + y) := by ring
    rw [this]; exact ho.sub_even (even_two_mul _))
  refine ⟨a, b, c, d, ?_⟩
  have : (T a : ℤ) + T b + T c + T d = n := by nlinarith
  exact_mod_cast this

lemma isSum_add {j k m n : ℕ} (h : IsSum j m) (h' : IsSum k n) : IsSum (j + k) (m + n) := by
  obtain ⟨l, h1, h2, h3⟩ := h
  obtain ⟨l', h1', h2', h3'⟩ := h'
  refine ⟨l ++ l', by simp [h1, h1'], fun a ha => ?_, by simp [h3, h3']⟩
  rcases List.mem_append.1 ha with h | h
  · exact h2 a h
  · exact h2' a h

/-- Dropping the zeros from a sum of triangular numbers. -/
lemma drop_zeros (l : List ℕ) : ∃ j ≤ l.length, IsSum j (l.map T).sum := by
  induction l with
  | nil => exact ⟨0, le_rfl, [], rfl, by simp, rfl⟩
  | cons a l ih =>
    obtain ⟨j, hj, h⟩ := ih
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact ⟨j, hj.trans (by simp), by simpa [T] using h⟩
    · refine ⟨1 + j, by simp; omega, ?_⟩
      simpa using isSum_add (⟨[a], rfl, by simpa using ha, by simp⟩ : IsSum 1 (T a)) h

/-- 21 is a sum of 1, 2, 3, 4 and of 5 nonzero triangular numbers. -/
lemma twentyone (j : ℕ) (h1 : 1 ≤ j) (h5 : j ≤ 5) : IsSum j 21 := by
  interval_cases j
  · exact ⟨[6], rfl, by decide, by decide⟩
  · exact ⟨[5, 3], rfl, by decide, by decide⟩
  · exact ⟨[5, 2, 2], rfl, by decide, by decide⟩
  · exact ⟨[3, 3, 3, 2], rfl, by decide, by decide⟩
  · exact ⟨[5, 2, 1, 1, 1], rfl, by decide, by decide⟩

def small : ℕ → List ℕ
  | 5 => [1, 1, 1, 1, 1]
  | 7 => [1, 1, 1, 1, 2]
  | 9 => [1, 1, 1, 2, 2]
  | 10 => [1, 1, 1, 1, 3]
  | 11 => [1, 1, 2, 2, 2]
  | 12 => [1, 1, 1, 2, 3]
  | 13 => [1, 2, 2, 2, 2]
  | 14 => [1, 1, 1, 1, 4]
  | 15 => [1, 1, 1, 3, 3]
  | 16 => [1, 1, 1, 2, 4]
  | 17 => [1, 1, 2, 3, 3]
  | 18 => [1, 1, 2, 2, 4]
  | 19 => [1, 1, 1, 1, 5]
  | 20 => [1, 1, 3, 3, 3]
  | _ => []

lemma small_ok : ∀ n < 21, 5 ≤ n → n ≠ 6 → n ≠ 8 →
    (small n).length = 5 ∧ (∀ a ∈ small n, 0 < a) ∧ ((small n).map T).sum = n := by
  intro n h h5 h6 h8
  interval_cases n <;> first | omega | exact ⟨by decide, by decide, by decide⟩

lemma five (n : ℕ) (h5 : 5 ≤ n) (h6 : n ≠ 6) (h8 : n ≠ 8) : IsSum 5 n := by
  rcases Nat.lt_or_ge n 21 with h | h
  · exact ⟨small n, small_ok n h h5 h6 h8⟩
  · obtain ⟨a, b, c, d, habcd⟩ := four (n - 21)
    obtain ⟨j, hj, hs⟩ := drop_zeros [a, b, c, d]
    have e : ([a, b, c, d].map T).sum = n - 21 := by simp; omega
    rw [e] at hs
    have hj4 : j ≤ 4 := hj
    have := isSum_add hs (twentyone (5 - j) (by omega) (by omega))
    rwa [show j + (5 - j) = 5 by omega, show n - 21 + 21 = n by omega] at this

lemma enough (k : ℕ) (hk : 5 ≤ k) : ∀ n, k ≤ n → n ≠ k + 1 → n ≠ k + 3 → IsSum k n := by
  induction k, hk using Nat.le_induction with
  | base => exact five
  | succ k hk ih =>
    intro n h1 h2 h3
    have := isSum_add (ih (n - 1) (by omega) (by omega) (by omega))
      (⟨[1], rfl, by decide, by decide⟩ : IsSum 1 1)
    rwa [show n - 1 + 1 = n by omega] at this

/-- The excess of a sum over its number of terms is 0, 2, 4 or at least 5. -/
lemma excess (l : List ℕ) (h : ∀ a ∈ l, 0 < a) : l.length ≤ (l.map T).sum ∧
    (l.map T).sum ≠ l.length + 1 ∧ (l.map T).sum ≠ l.length + 3 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have ha := T_cases a (h a List.mem_cons_self)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

lemma three (n : ℕ) : IsSum 3 n ↔ ∃ x y z : ℕ, Odd x ∧ Odd y ∧ Odd z ∧ 3 ≤ x ∧ 3 ≤ y ∧ 3 ≤ z ∧
    x ^ 2 + y ^ 2 + z ^ 2 = 8 * n + 3 := by
  constructor
  · rintro ⟨l, hl, hpos, hsum⟩
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hl
    have ha := hpos a (by simp)
    have hb := hpos b (by simp)
    have hc := hpos c (by simp)
    simp at hsum
    have ea := two_T a
    have eb := two_T b
    have ec := two_T c
    exact ⟨2 * a + 1, 2 * b + 1, 2 * c + 1, ⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩, by omega, by omega, by omega,
      by nlinarith⟩
  · rintro ⟨_, _, _, ⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩, ha, hb, hc, h⟩
    have ea := two_T a
    have eb := two_T b
    have ec := two_T c
    refine ⟨[a, b, c], rfl, ?_, ?_⟩
    · intro t ht
      simp at ht
      omega
    · simp
      nlinarith

end Triangular275666

open Triangular275666 in
theorem OMA.solution : type_of% @OMA.S_mo_275666_c2.main := by
  refine ⟨fun k hk n => ⟨fun h => ?_, fun h => ?_⟩, three⟩
  · by_contra hn
    push Not at hn
    exact h (enough k hk n hn.1 hn.2.1 hn.2.2)
  · rintro ⟨l, rfl, h1, rfl⟩
    have := excess l h1
    omega
