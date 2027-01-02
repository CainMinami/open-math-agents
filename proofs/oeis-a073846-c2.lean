import OMAStatements.S_oeis_a073846_c2
import Mathlib

namespace A073846c2
open OMA.S_oeis_a073846_c2

instance : DecidablePred Composite := fun k => by unfold Composite; infer_instance

lemma C_inf : {k | Composite k}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ => 2 * (j + 2)) (fun x y h => by simpa using h) fun j => ?_
  exact ⟨by omega, Nat.not_prime_mul (by norm_num) (by omega)⟩

lemma P_inf : {k | Nat.Prime k}.Infinite := Nat.infinite_setOfPred_prime

lemma a_even (j : ℕ) : a (2 * j + 2) = Nat.nth Nat.Prime j := by
  rw [a, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  congr 1; omega

lemma a_odd (j : ℕ) : a (2 * j + 3) = Nat.nth Composite j := by
  rw [a, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  congr 1; omega

lemma a_one : a 1 = 1 := by simp [a]

lemma cases3 (n : ℕ) (hn : 1 ≤ n) : n = 1 ∨ (∃ j, n = 2 * j + 2) ∨ ∃ j, n = 2 * j + 3 := by
  rcases Nat.even_or_odd' n with ⟨j, h | h⟩
  · exact Or.inr (Or.inl ⟨j - 1, by omega⟩)
  · rcases j with _ | j
    · left; omega
    · exact Or.inr (Or.inr ⟨j, by omega⟩)

lemma P_mem (j : ℕ) : (Nat.nth Nat.Prime j).Prime := Nat.prime_nth_prime j
lemma C_mem (j : ℕ) : Composite (Nat.nth Composite j) := Nat.nth_mem_of_infinite C_inf j

lemma not_one_comp : ¬ Composite 1 := fun h => by have := h.1; omega

lemma bij : Set.BijOn a {n | 1 ≤ n} {n | 1 ≤ n} := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    rcases cases3 n hn with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact a_one.ge
    · change 1 ≤ a _; rw [a_even]; exact (P_mem j).one_le
    · change 1 ≤ a _; rw [a_odd]; exact (C_mem j).1.le
  · intro n hn m hm h
    rcases cases3 n hn with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      rcases cases3 m hm with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      simp only [a_one, a_even, a_odd] at h
    · rfl
    · exact absurd (h ▸ P_mem i) Nat.not_prime_one
    · exact absurd (h ▸ C_mem i) not_one_comp
    · exact absurd (h ▸ P_mem j) Nat.not_prime_one
    · rw [Nat.nth_injective P_inf h]
    · exact absurd (P_mem j) (h ▸ (C_mem i).2)
    · exact absurd (h ▸ C_mem j) not_one_comp
    · exact absurd (P_mem i) (h ▸ (C_mem j).2)
    · rw [Nat.nth_injective C_inf h]
  · intro k hk
    have hk : 1 ≤ k := hk
    by_cases h1 : k = 1
    · exact ⟨1, by simp, h1 ▸ a_one⟩
    by_cases hp : k.Prime
    · exact ⟨2 * Nat.count Nat.Prime k + 2, by simp, by rw [a_even, Nat.nth_count hp]⟩
    · have hc : Composite k := ⟨by omega, hp⟩
      exact ⟨2 * Nat.count Composite k + 3, by simp, by rw [a_odd, Nat.nth_count hc]⟩

lemma it_pos (k n : ℕ) (hn : 1 ≤ n) : 1 ≤ a^[k] n := by
  induction k with
  | zero => simpa using hn
  | succ k ih => rw [Function.iterate_succ_apply']; exact bij.mapsTo ih

lemma it_inj (k x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (h : a^[k] x = a^[k] y) : x = y := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    exact ih (bij.injOn (it_pos k x hx) (it_pos k y hy) h)

lemma dich (n : ℕ) (hn : 1 ≤ n) :
    (∃ m : ℕ, 1 ≤ m ∧ a^[m] n = n) ∨ Function.Injective (fun k : ℕ => a^[k] n) := by
  by_cases h : ∃ m : ℕ, 1 ≤ m ∧ a^[m] n = n
  · exact Or.inl h
  · right
    have key : ∀ i j, i < j → a^[i] n ≠ a^[j] n := by
      intro i j hij he
      obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
      rw [Function.iterate_add_apply] at he
      exact h ⟨d, by omega, (it_inj i _ _ hn (it_pos d n hn) he).symm⟩
    intro i j he
    rcases lt_trichotomy i j with h1 | h1 | h1
    · exact absurd he (key i j h1)
    · exact h1
    · exact absurd he.symm (key j i h1)

lemma val_P {q j : ℕ} (hq : q.Prime) (h : Nat.count Nat.Prime q = j) : Nat.nth Nat.Prime j = q := by
  rw [← h, Nat.nth_count hq]

lemma val_C {q j : ℕ} (hq : Composite q) (h : Nat.count Composite q = j) : Nat.nth Composite j = q := by
  rw [← h, Nat.nth_count hq]

lemma count_ge (m : ℕ) (hm : 4 ≤ m) : m + 1 ≤ Nat.count Composite (2 * m + 3) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hc : Composite (2 * m + 3 + 1) :=
      ⟨by omega, by rw [show 2 * m + 3 + 1 = 2 * (m + 2) by ring]; exact Nat.not_prime_mul (by norm_num) (by omega)⟩
    rw [show 2 * (m + 1) + 3 = 2 * m + 3 + 1 + 1 by ring, Nat.count_succ, if_pos hc, Nat.count_succ]
    omega

lemma a_nine : a 9 = 9 := by
  rw [show 9 = 2 * 3 + 3 by norm_num, a_odd]
  exact val_C (by decide) (by decide)

lemma a_two : a 2 = 2 := by
  rw [show a 2 = Nat.nth Nat.Prime 0 from a_even 0]; exact val_P (by decide) (by decide)

lemma fixed (n : ℕ) (hn : 1 ≤ n) : a n = n ↔ n = 1 ∨ n = 2 ∨ n = 9 := by
  constructor
  · intro h
    rcases cases3 n hn with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inl rfl
    · rw [a_even] at h
      have hp := h ▸ P_mem j
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (by omega)
      omega
    · rw [a_odd] at h
      have hc := h ▸ C_mem j
      have h2 : Nat.count Composite (2 * j + 3) = j := by
        conv_lhs => rw [← h]
        exact Nat.count_nth_of_infinite C_inf j
      by_cases h4 : 4 ≤ j
      · have := count_ge j h4; omega
      · interval_cases j
        · exact absurd hc (by decide)
        · exact absurd hc (by decide)
        · exact absurd hc (by decide)
        · simp
  · rintro (rfl | rfl | rfl)
    · exact a_one
    · exact a_two
    · exact a_nine

lemma data : (List.range 13).map (fun i => a (i + 1)) = [1, 2, 4, 3, 6, 5, 8, 7, 9, 11, 10, 13, 12] := by
  have h3 : a 3 = 4 := (a_odd 0).trans (val_C (by decide) (by decide))
  have h4 : a 4 = 3 := (a_even 1).trans (val_P (by decide) (by decide))
  have h5 : a 5 = 6 := (a_odd 1).trans (val_C (by decide) (by decide))
  have h6 : a 6 = 5 := (a_even 2).trans (val_P (by decide) (by decide))
  have h7 : a 7 = 8 := (a_odd 2).trans (val_C (by decide) (by decide))
  have h8 : a 8 = 7 := (a_even 3).trans (val_P (by decide) (by decide))
  have h10 : a 10 = 11 := (a_even 4).trans (val_P (by decide) (by decide))
  have h11 : a 11 = 10 := (a_odd 4).trans (val_C (by decide) (by decide))
  have h12 : a 12 = 13 := (a_even 5).trans (val_P (by decide) (by decide))
  have h13 : a 13 = 12 := (a_odd 5).trans (val_C (by decide) (by decide))
  simp [List.range_succ, a_one, a_two, h3, h4, h5, h6, h7, h8, a_nine, h10, h11, h12, h13]

end A073846c2

theorem OMA.solution : type_of% @OMA.S_oeis_a073846_c2.main :=
  ⟨A073846c2.data, A073846c2.bij, A073846c2.dich, A073846c2.fixed⟩
