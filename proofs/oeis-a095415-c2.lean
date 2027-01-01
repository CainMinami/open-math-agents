import OMAStatements.S_oeis_a095415_c2
import Mathlib

namespace A095415c2
open OMA.S_oeis_a095415_c2

def s (N : ℕ) : ℕ := ∑ p ∈ N.primeFactors, (Nat.digits 10 p).length

lemma lt_pow_s {N : ℕ} (hs : Squarefree N) (h1 : 1 < N) : N < 10 ^ s N := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hs]
  rw [s, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_lt_prod_of_nonempty
  · intro p hp; exact (Nat.prime_of_mem_primeFactors hp).pos
  · intro p _; exact Nat.lt_base_pow_length_digits (by norm_num)
  · exact Nat.nonempty_primeFactors.2 h1

lemma nine (n : ℕ) : 9 * repunit n + 1 = 10 ^ n := by
  have h : 9 ∣ 10 ^ n - 1 := by simpa using Nat.sub_dvd_pow_sub_pow 10 1 n
  have h2 : 0 < 10 ^ n := by positivity
  have := Nat.mul_div_cancel' h
  rw [repunit]; omega

lemma rep_ge {d : ℕ} (hd : 1 ≤ d) : 10 ^ (d - 1) ≤ repunit d := by
  have h := nine d
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  rw [pow_succ] at h
  have : 0 < 10 ^ e := by positivity
  rw [Nat.add_sub_cancel]; omega

lemma excess {n : ℕ} (hn : 2 ≤ n) (hp : ¬ n.Prime) (hs : Squarefree (repunit n)) : n + 1 ≤ s (repunit n) := by
  obtain ⟨d, hdn, hd2, hlt⟩ := Nat.exists_dvd_of_not_prime2 hn hp
  have hdvd : repunit d ∣ repunit n := by
    have h1 : 10 ^ d - 1 ∣ 10 ^ n - 1 := by
      obtain ⟨k, rfl⟩ := hdn
      rw [pow_mul]; simpa using Nat.sub_dvd_pow_sub_pow (10 ^ d) 1 k
    rw [← nine d, ← nine n, Nat.add_sub_cancel, Nat.add_sub_cancel] at h1
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h1
  obtain ⟨Q, hQ⟩ := hdvd
  have hRd := rep_ge (d := d) (by omega)
  have hRd10 : 1 < repunit d := lt_of_lt_of_le (Nat.one_lt_pow (by omega) (by norm_num)) hRd
  have hQge : 10 ^ (n - d) ≤ Q := by
    have e1 := nine n
    have e2 := nine d
    have e3 : 10 ^ n = 10 ^ (n - d) * 10 ^ d := by rw [← pow_add]; congr 1; omega
    have h4 : 0 < 10 ^ (n - d) := by positivity
    rw [e3, ← e2, hQ] at e1
    by_contra hlt'
    push Not at hlt'
    have h5 : repunit d * (Q + 1) ≤ repunit d * 10 ^ (n - d) := Nat.mul_le_mul_left _ hlt'
    nlinarith
  have hQ1 : 1 < Q := lt_of_lt_of_le (Nat.one_lt_pow (by omega) (by norm_num)) hQge
  rw [hQ] at hs ⊢
  obtain ⟨hc, hs1, hs2⟩ := Nat.squarefree_mul_iff.1 hs
  have hsum : s (repunit d * Q) = s (repunit d) + s Q := by
    rw [s, hc.primeFactors_mul, Finset.sum_union hc.disjoint_primeFactors, s, s]
  have h1 : d - 1 < s (repunit d) :=
    (Nat.pow_lt_pow_iff_right (by norm_num)).1 (hRd.trans_lt (lt_pow_s hs1 hRd10))
  have h2 : n - d < s Q := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (hQge.trans_lt (lt_pow_s hs2 hQ1))
  omega

lemma excess_eq (n : ℕ) : digitExcess n = (s (repunit n) : ℤ) - n := rfl

lemma c2 (n : ℕ) (hn : 2 ≤ n) (hp : ¬ n.Prime) (hs : Squarefree (repunit n)) : 1 ≤ digitExcess n := by
  have := excess hn hp hs
  rw [excess_eq]; omega

lemma c1 (n : ℕ) (h : IsTerm n) (hp : ¬ n.Prime) : ¬ Squarefree (repunit n) := by
  intro hs
  obtain ⟨h1, h2⟩ := h
  by_cases hn : 2 ≤ n
  · have := c2 n hn hp hs; omega
  · obtain rfl : n = 1 := by omega
    revert h2
    have : repunit 1 = 1 := by norm_num [repunit]
    rw [excess_eq, this]
    simp [s]

lemma c3 (n : ℕ) (h : (repunit n).Prime) : IsTerm n := by
  have hn : 1 ≤ n := by
    by_contra h0
    obtain rfl : n = 0 := by omega
    norm_num [repunit] at h
  refine ⟨hn, ?_⟩
  have hs : s (repunit n) = n := by
    rw [s, h.primeFactors, Finset.sum_singleton]
    apply le_antisymm
    · rw [Nat.digits_length_le_iff (by norm_num)]
      have := nine n; omega
    · have h1 := rep_ge hn
      have h2 := (Nat.pow_lt_pow_iff_right (a := 10) (by norm_num)).1
        (h1.trans_lt (Nat.lt_base_pow_length_digits (b := 10) (m := repunit n) (by norm_num)))
      omega
  rw [excess_eq, hs]; ring

lemma c4 : IsTerm 9 ∧ ¬ Nat.Prime 9 ∧ ¬ Squarefree (repunit 9) := by
  have h9 : repunit 9 = 3 ^ 2 * (37 * 333667) := by norm_num [repunit]
  refine ⟨⟨by norm_num, ?_⟩, by norm_num, ?_⟩
  · have hp : (repunit 9).primeFactors = {3, 37, 333667} := by
      rw [h9, Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three, Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      rfl
    rw [excess_eq, s, hp]
    norm_num
  · intro hs
    have := hs 3 ⟨37 * 333667, by rw [h9]; norm_num⟩
    norm_num at this

end A095415c2

theorem OMA.solution : type_of% @OMA.S_oeis_a095415_c2.main :=
  ⟨A095415c2.c1, A095415c2.c2, A095415c2.c3, A095415c2.c4⟩
