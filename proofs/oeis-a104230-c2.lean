import OMAStatements.S_oeis_a104230_c2
import Mathlib

namespace WG104230
open OMA.S_oeis_a104230_c2

lemma two {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p + q = m) : IsSumOfPrimes 2 m :=
  ⟨{p, q}, by simp, by simp [hp, hq], by simp [h]⟩

lemma three {p q r m : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (h : p + (q + r) = m) : IsSumOfPrimes 3 m :=
  ⟨{p, q, r}, by simp, by simp [hp, hq, hr], by simp [h]⟩

lemma ex (m : ℕ) (hm : 2 ≤ m) : ∃ k, IsSumOfPrimes k m := by
  rcases Nat.even_or_odd' m with ⟨c, h | h⟩
  · exact ⟨c, Multiset.replicate c 2, by simp, fun p hp => by rw [Multiset.eq_of_mem_replicate hp]; exact Nat.prime_two,
      by simp; omega⟩
  · refine ⟨c, 3 ::ₘ Multiset.replicate (c-1) 2, by simp; omega, fun p hp => ?_, by simp; omega⟩
    rcases Multiset.mem_cons.1 hp with rfl | hp
    · exact Nat.prime_three
    · rw [Multiset.eq_of_mem_replicate hp]; exact Nat.prime_two

lemma att {n : ℕ} (hn : 2 ≤ n) : IsSumOfPrimes (a n) (n^2) :=
  Nat.sInf_mem (s := {k | IsSumOfPrimes k (n ^ 2)}) (ex _ (by nlinarith))

lemma le {n k : ℕ} (h : IsSumOfPrimes k (n^2)) : a n ≤ k := Nat.sInf_le h

lemma ge2 {n : ℕ} (hn : 2 ≤ n) : 2 ≤ a n := by
  obtain ⟨s, h1, h2, h3⟩ := att hn
  by_contra hc
  rcases (by omega : a n = 0 ∨ a n = 1) with h | h
  · rw [h, Multiset.card_eq_zero] at h1
    subst h1
    rw [Multiset.sum_zero] at h3
    nlinarith
  · rw [h, Multiset.card_eq_one] at h1
    obtain ⟨p, rfl⟩ := h1
    have := h2 p (by simp)
    rw [Multiset.sum_singleton] at h3
    rw [h3] at this
    exact Nat.Prime.not_prime_pow le_rfl this

lemma odd2 {n : ℕ} (hn : 2 ≤ n) (ho : Odd n) : a n = 2 ↔ (n^2-2).Prime := by
  have hs : 4 ≤ n^2 := by nlinarith
  constructor
  · intro h
    obtain ⟨s, h1, h2, h3⟩ := att hn
    rw [h, Multiset.card_eq_two] at h1
    obtain ⟨p, q, rfl⟩ := h1
    have hp := h2 p (by simp)
    have hq := h2 q (by simp)
    have h3 : p + q = n^2 := by simpa using h3
    have hon : n^2 % 2 = 1 := Nat.odd_iff.1 ho.pow
    rcases hp.eq_two_or_odd with e | e
    · rw [← h3, e, Nat.add_sub_cancel_left]; exact hq
    · rcases hq.eq_two_or_odd with e' | e'
      · rw [← h3, e', Nat.add_sub_cancel]; exact hp
      · omega
  · intro h
    exact le_antisymm (le (two Nat.prime_two h (by omega))) (ge2 hn)

lemma gold (G : Goldbach) (n : ℕ) (hn : 2 ≤ n) :
      (Odd n ∧ ¬ (n ^ 2 - 2).Prime → a n = 3) ∧ (¬ (Odd n ∧ ¬ (n ^ 2 - 2).Prime) → a n = 2) := by
  constructor
  · rintro ⟨ho, hp⟩
    have h3 : 3 ≤ n := by obtain ⟨t, rfl⟩ := ho; omega
    have h9 : 9 ≤ n^2 := by nlinarith
    have hon : n^2 % 2 = 1 := Nat.odd_iff.1 ho.pow
    obtain ⟨p, q, h1, h2, h⟩ := G (n^2-3) (Nat.even_iff.2 (by omega)) (by omega)
    have a1 := le (three Nat.prime_three h1 h2 (m := n^2) (by omega))
    have a2 := ge2 hn
    have a3 : a n ≠ 2 := fun h => hp ((odd2 hn ho).1 h)
    omega
  · intro h
    by_cases ho : Odd n
    · exact (odd2 hn ho).2 (by by_contra hc; exact h ⟨ho, hc⟩)
    · have he := Nat.not_odd_iff_even.1 ho
      have h9 : 4 ≤ n^2 := by nlinarith
      obtain ⟨p, q, h1, h2, h⟩ := G (n^2) (he.pow_of_ne_zero (by norm_num)) (by omega)
      exact le_antisymm (le (two h1 h2 h.symm)) (ge2 hn)

lemma inf : {n : ℕ | 3 ≤ a n}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 14 * k + 17) (fun i j h => by simp at h; omega) fun k => ?_
  have hn : 2 ≤ 14*k+17 := by omega
  have ho : Odd (14*k+17) := ⟨7*k+8, by ring⟩
  have h2 := ge2 hn
  have h3 : a (14*k+17) ≠ 2 := by
    rw [Ne, odd2 hn ho, show (14*k+17)^2 - 2 = 7 * (28*k^2 + 68*k + 41) by
      have : (14*k+17)^2 = 7 * (28*k^2 + 68*k + 41) + 2 := by ring
      omega]
    exact Nat.not_prime_mul (by norm_num) (by omega)
  show 3 ≤ a (14*k+17)
  omega

lemma v2 (n p q : ℕ) (hn : 2 ≤ n) (hp : p.Prime) (hq : q.Prime) (h : p + q = n^2) : a n = 2 :=
  le_antisymm (le (two hp hq h)) (ge2 hn)

end WG104230

theorem OMA.solution : type_of% @OMA.S_oeis_a104230_c2.main := by
  refine ⟨WG104230.gold, fun n hn => ⟨WG104230.att hn, WG104230.ge2 hn, WG104230.odd2 hn⟩, WG104230.inf,
    WG104230.v2 2 2 2 ?_ ?_ ?_ ?_, WG104230.v2 3 2 7 ?_ ?_ ?_ ?_, WG104230.v2 4 3 13 ?_ ?_ ?_ ?_, WG104230.v2 5 2 23 ?_ ?_ ?_ ?_,
    WG104230.v2 6 5 31 ?_ ?_ ?_ ?_, WG104230.v2 7 2 47 ?_ ?_ ?_ ?_, WG104230.v2 8 3 61 ?_ ?_ ?_ ?_, WG104230.v2 9 2 79 ?_ ?_ ?_ ?_,
    WG104230.v2 10 3 97 ?_ ?_ ?_ ?_, ?_⟩
  on_goal 37 =>
    have h1 := WG104230.le (n := 11) (WG104230.three (p := 3) (q := 5) (r := 113) (by norm_num) (by norm_num) (by norm_num) rfl)
    have h2 := WG104230.ge2 (n := 11) (by norm_num)
    have h3 := WG104230.odd2 (n := 11) (by norm_num) (by decide)
    have h4 : ¬ (11 ^ 2 - 2).Prime := by norm_num
    have h5 : OMA.S_oeis_a104230_c2.a 11 ≠ 2 := fun h => h4 (h3.1 h)
    omega
  all_goals norm_num
