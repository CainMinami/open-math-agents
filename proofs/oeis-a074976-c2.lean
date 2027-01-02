import OMAStatements.S_oeis_a074976_c2
import Mathlib

namespace Andrica
open OMA.S_oeis_a074976_c2

lemma gap_pos (n : ℕ) (hn : 1 ≤ n) : 0 < sqrtGap n := by
  unfold sqrtGap prime
  rw [sub_pos]
  apply Real.sqrt_lt_sqrt (by positivity)
  exact_mod_cast Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

lemma second (h : ∀ n : ℕ, 1 ≤ n → sqrtGap n < 1) (n : ℕ) (hn : 1 ≤ n) : 1 ≤ a n := by
  have h1 := gap_pos n hn
  have h2 : 1 ≤ 1 / sqrtGap n := by rw [le_div_iff₀ h1]; linarith [h n hn]
  unfold a
  rw [round_eq, Int.le_floor]
  push_cast
  linarith

lemma no_quadratic (c : ℝ) (hc : 0 < c) (N : ℕ)
    (h : ∀ k : ℕ, c * k ≤ √(Nat.nth Nat.Prime (N + k) : ℝ)) : False := by
  have hs : Summable fun k : ℕ => (1 : ℝ) / (Nat.nth Nat.Prime (k + N) : ℝ) := by
    rw [← summable_nat_add_iff 1]
    have h2 : Summable fun k : ℕ => (1 / c ^ 2) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
      (((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two))).mul_left _
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) h2
    have h3 := h (k + 1)
    have h4 : (c * ((k + 1 : ℕ) : ℝ)) ^ 2 ≤ (Nat.nth Nat.Prime (N + (k + 1)) : ℝ) := by
      rw [← Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Nat.nth Nat.Prime (N + (k + 1))))]
      exact pow_le_pow_left₀ (by positivity) h3 2
    have e : 1 / c ^ 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) = 1 / (c * ((k + 1 : ℕ) : ℝ)) ^ 2 := by
      rw [mul_pow, one_div_mul_one_div]
    rw [show k + 1 + N = N + (k + 1) by ring, e]
    exact one_div_le_one_div_of_le (by positivity) h4
  have hs := (summable_nat_add_iff (f := fun k => (1 : ℝ) / (Nat.nth Nat.Prime k : ℝ)) N).1 hs
  apply not_summable_one_div_on_primes
  have inj : Function.Injective (Nat.nth Nat.Prime) := Nat.nth_injective Nat.infinite_setOfPred_prime
  rw [← inj.summable_iff]
  · refine (summable_congr fun k => ?_).2 hs
    exact Set.indicator_of_mem (show Nat.nth Nat.Prime k ∈ {p : ℕ | p.Prime} from Nat.prime_nth_prime k) _
  · intro x hx
    rw [Nat.range_nth_of_infinite Nat.infinite_setOfPred_prime] at hx
    exact Set.indicator_of_notMem hx _

lemma third (M : ℤ) : {n : ℕ | 1 ≤ n ∧ M ≤ a n}.Infinite := by
  intro hf
  obtain ⟨N, hN⟩ := hf.bddAbove
  have hlt : ∀ n, N < n → a n < M := by
    intro n hn
    by_contra hc
    have := hN (show n ∈ {n : ℕ | 1 ≤ n ∧ M ≤ a n} from ⟨by omega, by omega⟩)
    omega
  have hd : ∀ n, N < n → 1 / sqrtGap n < M := by
    intro n hn
    have h1 := hlt n hn
    have h2 := (abs_le.1 (abs_sub_round (1 / sqrtGap n))).2
    have h3 : (a n : ℝ) + 1 ≤ M := by exact_mod_cast h1
    unfold a at h3
    linarith
  have hM : (0 : ℝ) < M := lt_trans (by have := gap_pos (N + 1) (by omega); positivity) (hd (N + 1) (by omega))
  refine no_quadratic (1 / M) (by positivity) N fun k => ?_
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := hd (N + k + 1) (by omega)
    have h0 := gap_pos (N + k + 1) (by omega)
    rw [div_lt_iff₀ h0] at h1
    have h2 : 1 / (M : ℝ) ≤ sqrtGap (N + k + 1) := by rw [div_le_iff₀ hM]; linarith
    have e : sqrtGap (N + k + 1) = √(Nat.nth Nat.Prime (N + (k + 1)) : ℝ) - √(Nat.nth Nat.Prime (N + k) : ℝ) := rfl
    rw [e] at h2
    push_cast
    linarith

lemma val (x y : ℝ) (m : ℤ) (l u : ℝ) (hm : 1 ≤ m) (h1 : l ≤ √y - √x) (h2 : √y - √x ≤ u) (hl : 0 < l)
    (h3 : (m - 1 / 2) * u ≤ 1) (h4 : 1 < (m + 1 / 2) * l) : round (1 / (√y - √x)) = m := by
  have hp : 0 < √y - √x := by linarith
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [round_eq, Int.floor_eq_iff]
  have a1 : (m : ℝ) - 1 / 2 ≤ 1 / (√y - √x) := by
    rw [le_div_iff₀ hp]; nlinarith
  have a2 : 1 / (√y - √x) < (m : ℝ) + 1 / 2 := by
    rw [div_lt_iff₀ hp]; nlinarith
  constructor <;> linarith

lemma sq_bd (x l u : ℝ) (hl : 0 ≤ l) (hu : 0 ≤ u) (h1 : l ^ 2 ≤ x) (h2 : x ≤ u ^ 2) : l ≤ √x ∧ √x ≤ u :=
  ⟨Real.le_sqrt_of_sq_le h1, Real.sqrt_le_iff.2 ⟨hu, h2⟩⟩

lemma first : a 1 = 3 ∧ a 2 = 2 ∧ a 3 = 2 ∧ a 4 = 1 := by
  have p1 : prime 1 = 2 := Nat.nth_prime_zero_eq_two
  have p2 : prime 2 = 3 := Nat.nth_prime_one_eq_three
  have p3 : prime 3 = 5 := Nat.nth_prime_two_eq_five
  have p4 : prime 4 = 7 := Nat.nth_prime_three_eq_seven
  have p5 : prime 5 = 11 := Nat.nth_prime_four_eq_eleven
  obtain ⟨a2, b2⟩ := sq_bd 2 1.414 1.415 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨a3, b3⟩ := sq_bd 3 1.732 1.733 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨a5, b5⟩ := sq_bd 5 2.236 2.237 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨a7, b7⟩ := sq_bd 7 2.645 2.646 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨a11, b11⟩ := sq_bd 11 3.316 3.317 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold a sqrtGap
  · rw [p1, p2]; push_cast
    exact val 2 3 3 0.317 0.319 (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  · rw [p2, p3]; push_cast
    exact val 3 5 2 0.503 0.505 (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  · rw [p3, p4]; push_cast
    exact val 5 7 2 0.408 0.410 (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  · rw [p4, p5]; push_cast
    exact val 7 11 1 0.67 0.672 (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)

end Andrica

theorem OMA.solution : type_of% @OMA.S_oeis_a074976_c2.main :=
  ⟨Andrica.first, Andrica.second, Andrica.third⟩
