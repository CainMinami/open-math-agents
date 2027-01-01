import OMAStatements.S_oeis_a227017_c2

-- Problem: A227017 (corrected edition): floors of harmonic means over the pentagonal blocks
-- Upstream: open-math-agents statements/oeis-a227017-c2.lean (declaration OMA.S_oeis_a227017_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Block n+1 consists of the m = 3n+1 integers A+1, ..., A+m with A = n(3n-1)/2; their mean is
μ = (3n²+2n+2)/2. Pairing the terms i and m-1-i gives S = ∑ 1/(A+i+1) = μ ∑ 1/(μ² - xᵢ) with
xᵢ = (i - 3n/2)² ≤ (3n/2)². From 1/(μ²-x) = 1/μ² + x/μ⁴ + x²/(μ⁴(μ²-x)) and exact formulas for
∑ xᵢ and ∑ xᵢ², the harmonic mean m/S lies in [μ - 1/2, μ) for every n ≥ 1 (`core`; the last
step is a polynomial in n with positive coefficients). Its floor is then the stated closed form
(`closed`), which gives the recurrence and the generating function.
-/

namespace P227017
open OMA.S_oeis_a227017_c2 Finset

lemma listsum (f : ℕ → ℚ) (m : ℕ) : ((List.range m).map f).sum = ∑ i ∈ range m, f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

lemma p2 (m : ℕ) (c : ℚ) : ∑ i ∈ range m, ((i : ℚ) - c) ^ 2 =
    ((m : ℚ) - 1) * m * (2 * m - 1) / 6 - c * ((m : ℚ) - 1) * m + m * c ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

lemma p4 (m : ℕ) (c : ℚ) : ∑ i ∈ range m, ((i : ℚ) - c) ^ 4 =
    ((m : ℚ) - 1) * m * (2 * m - 1) * (3 * m ^ 2 - 3 * m - 1) / 30
      - 4 * c * (((m : ℚ) - 1) * m / 2) ^ 2 + 6 * c ^ 2 * (((m : ℚ) - 1) * m * (2 * m - 1) / 6)
      - 4 * c ^ 3 * (((m : ℚ) - 1) * m / 2) + m * c ^ 4 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

lemma core (n : ℕ) (hn : 1 ≤ n) :
    (3 * (n : ℚ) ^ 2 + 2 * n + 2) / 2 - 1 / 2 ≤
        (3 * (n : ℚ) + 1) / ∑ i ∈ range (3 * n + 1), 1 / ((n : ℚ) * (3 * n - 1) / 2 + i + 1) ∧
    (3 * (n : ℚ) + 1) / (∑ i ∈ range (3 * n + 1), 1 / ((n : ℚ) * (3 * n - 1) / 2 + i + 1)) <
        (3 * (n : ℚ) ^ 2 + 2 * n + 2) / 2 := by
  have hN : (1 : ℚ) ≤ n := by exact_mod_cast hn
  set N : ℚ := (n : ℚ) with hNdef
  set μ : ℚ := (3 * N ^ 2 + 2 * N + 2) / 2 with hμ
  set c : ℚ := 3 * N / 2 with hc
  set D : ℚ := μ ^ 2 - c ^ 2 with hD
  have hμpos : 0 < μ := by rw [hμ]; positivity
  have hDpos : 0 < D := by
    rw [hD, hμ, hc, show ((3 * N ^ 2 + 2 * N + 2) / 2) ^ 2 - (3 * N / 2) ^ 2 =
      1 + 2 * N + 7 / 4 * N ^ 2 + 3 * N ^ 3 + 9 / 4 * N ^ 4 by ring]
    positivity
  set f : ℕ → ℚ := fun i => 1 / (N * (3 * N - 1) / 2 + i + 1) with hf
  set g : ℕ → ℚ := fun i => 1 / (μ ^ 2 - ((i : ℚ) - c) ^ 2) with hg
  have hxle : ∀ i ∈ range (3 * n + 1), 0 ≤ ((i : ℚ) - c) ^ 2 ∧ ((i : ℚ) - c) ^ 2 ≤ c ^ 2 := by
    intro i hi
    have hi' : (i : ℚ) ≤ 3 * N := by
      have : i ≤ 3 * n := by simp at hi; omega
      rw [hNdef]; exact_mod_cast this
    have hi0 : (0 : ℚ) ≤ i := by positivity
    refine ⟨sq_nonneg _, ?_⟩
    nlinarith [mul_nonneg hi0 (sub_nonneg.mpr hi')]
  have hpair : ∀ i ∈ range (3 * n + 1), f i + f (3 * n + 1 - 1 - i) = 2 * μ * g i := by
    intro i hi
    have hi3 : i ≤ 3 * n := by simp at hi; omega
    have hcast : ((3 * n + 1 - 1 - i : ℕ) : ℚ) = 3 * N - i := by
      rw [show 3 * n + 1 - 1 - i = 3 * n - i by omega, Nat.cast_sub hi3]; push_cast; ring
    have hi' : (i : ℚ) ≤ 3 * N := by rw [hNdef]; exact_mod_cast hi3
    have hi0 : (0 : ℚ) ≤ i := by positivity
    have h1 : 0 < N * (3 * N - 1) / 2 + i + 1 := by nlinarith
    have h2 : 0 < N * (3 * N - 1) / 2 + (3 * N - i) + 1 := by nlinarith
    have h3 : μ ^ 2 - ((i : ℚ) - c) ^ 2 = (N * (3 * N - 1) / 2 + i + 1) * (N * (3 * N - 1) / 2 + (3 * N - i) + 1) := by
      rw [hμ, hc]; ring
    simp only [hf, hg, hcast]
    rw [h3, div_add_div _ _ h1.ne' h2.ne', mul_one_div]
    congr 1
    rw [hμ]; ring
  set S := ∑ i ∈ range (3 * n + 1), f i with hS
  set U := ∑ i ∈ range (3 * n + 1), g i with hU
  have hSU : S = μ * U := by
    have hr : ∑ i ∈ range (3 * n + 1), f (3 * n + 1 - 1 - i) = S := sum_range_reflect f (3 * n + 1)
    have : 2 * S = 2 * μ * U := by
      calc 2 * S = S + ∑ i ∈ range (3 * n + 1), f (3 * n + 1 - 1 - i) := by rw [hr]; ring
        _ = ∑ i ∈ range (3 * n + 1), (f i + f (3 * n + 1 - 1 - i)) := by rw [sum_add_distrib]
        _ = ∑ i ∈ range (3 * n + 1), 2 * μ * g i := sum_congr rfl hpair
        _ = 2 * μ * U := by rw [← mul_sum]
    linarith
  set P2 := ∑ i ∈ range (3 * n + 1), ((i : ℚ) - c) ^ 2 with hP2
  set P4 := ∑ i ∈ range (3 * n + 1), ((i : ℚ) - c) ^ 4 with hP4
  have hterm : ∀ i ∈ range (3 * n + 1),
      1 / μ ^ 2 + ((i : ℚ) - c) ^ 2 / μ ^ 4 ≤ g i ∧
      g i ≤ 1 / μ ^ 2 + ((i : ℚ) - c) ^ 2 / μ ^ 4 + ((i : ℚ) - c) ^ 4 / (μ ^ 4 * D) := by
    intro i hi
    obtain ⟨hx0, hxc⟩ := hxle i hi
    set x := ((i : ℚ) - c) ^ 2 with hx
    have hpos : 0 < μ ^ 2 - x := by nlinarith
    have hDle : D ≤ μ ^ 2 - x := by rw [hD]; linarith
    have e : g i = 1 / μ ^ 2 + x / μ ^ 4 + x ^ 2 / (μ ^ 4 * (μ ^ 2 - x)) := by
      simp only [hg]; rw [← hx]; field_simp; ring
    have h4 : ((i : ℚ) - c) ^ 4 = x ^ 2 := by rw [hx]; ring
    rw [h4, e]
    constructor
    · have : 0 ≤ x ^ 2 / (μ ^ 4 * (μ ^ 2 - x)) := by positivity
      linarith
    · have : x ^ 2 / (μ ^ 4 * (μ ^ 2 - x)) ≤ x ^ 2 / (μ ^ 4 * D) := by
        apply div_le_div_of_nonneg_left (sq_nonneg x) (by positivity)
        exact mul_le_mul_of_nonneg_left hDle (by positivity)
      linarith
  have hlo : (3 * N + 1) / μ ^ 2 + P2 / μ ^ 4 ≤ U := by
    have := sum_le_sum fun i hi => (hterm i hi).1
    rw [sum_add_distrib, sum_const, card_range, ← sum_div] at this
    simp only [nsmul_eq_mul] at this
    push_cast at this
    rw [← hNdef, ← hP2, ← hU, mul_one_div] at this
    linarith
  have hhi : U ≤ (3 * N + 1) / μ ^ 2 + P2 / μ ^ 4 + P4 / (μ ^ 4 * D) := by
    have := sum_le_sum fun i hi => (hterm i hi).2
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, ← sum_div, ← sum_div] at this
    simp only [nsmul_eq_mul] at this
    push_cast at this
    rw [← hNdef, ← hP2, ← hP4, ← hU, mul_one_div] at this
    linarith
  have hP2v : P2 = (3 * N + 1) * (9 * N ^ 2 + 6 * N) / 12 := by
    rw [hP2, p2]; push_cast; rw [hc]; ring
  have hP4v : P4 = (3 * N + 1) * (9 * N ^ 2 + 6 * N) * (3 * (3 * N + 1) ^ 2 - 7) / 240 := by
    rw [hP4, p4]; push_cast; rw [hc]; ring
  have hP2pos : 0 < P2 := by rw [hP2v]; positivity
  have hUpos : 0 < U := lt_of_lt_of_le (by positivity) hlo
  have hSpos : 0 < S := by rw [hSU]; positivity
  constructor
  · rw [le_div_iff₀ hSpos, hSU]
    have hQ : 2 * (3 * N + 1) - (2 * μ - 1) * (μ * ((3 * N + 1) / μ ^ 2 + P2 / μ ^ 4 + P4 / (μ ^ 4 * D))) =
        (1 + 33 / 5 * N + 177 / 10 * N ^ 2 + 1167 / 40 * N ^ 3 + 63 / 2 * N ^ 4 + 891 / 40 * N ^ 5 +
          567 / 40 * N ^ 6 + 243 / 40 * N ^ 7) / (μ ^ 3 * D) := by
      rw [hP2v, hP4v]
      field_simp
      rw [hD, hμ, hc]
      ring
    have hQpos : 0 < (1 + 33 / 5 * N + 177 / 10 * N ^ 2 + 1167 / 40 * N ^ 3 + 63 / 2 * N ^ 4 + 891 / 40 * N ^ 5 +
          567 / 40 * N ^ 6 + 243 / 40 * N ^ 7) / (μ ^ 3 * D) := by positivity
    have hm12 : 0 ≤ μ - 1 / 2 := by rw [hμ]; nlinarith
    have := mul_le_mul_of_nonneg_left hhi (mul_nonneg hm12 hμpos.le)
    nlinarith
  · rw [div_lt_iff₀ hSpos, hSU]
    have h1 : μ * (μ * ((3 * N + 1) / μ ^ 2 + P2 / μ ^ 4)) = (3 * N + 1) + P2 / μ ^ 2 := by
      field_simp
    have h2 : 0 < P2 / μ ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hlo (mul_nonneg hμpos.le hμpos.le)
    nlinarith

end P227017

namespace P227017
open OMA.S_oeis_a227017_c2 Finset

lemma closed (n : ℕ) (hn : 1 ≤ n) :
    4 * a (n + 1) = 1 - (-1 : ℤ) ^ n + 4 * (n : ℤ) + 6 * (n : ℤ) ^ 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have hdvd : 2 ∣ (j + 1) * (3 * j + 2) := by
    rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨(k + k + 1) * (3 * k + 1), by ring⟩
    · exact ⟨(k + 1) * (3 * (2 * k + 1) + 2), by ring⟩
  have hb1 : blockEnd (j + 1) = (j + 1) * (3 * j + 2) / 2 := by
    simp only [blockEnd]; congr 2
  have hb2 : blockEnd (j + 1 + 1) = blockEnd (j + 1) + (3 * j + 4) := by
    have e : (j + 1 + 1) * (3 * (j + 1 + 1) - 1) = (j + 1) * (3 * j + 2) + 2 * (3 * j + 4) := by
      rw [show 3 * (j + 1 + 1) - 1 = 3 * j + 5 by omega]; ring
    simp only [blockEnd] at hb1 ⊢
    rw [e, Nat.add_mul_div_left _ _ (by norm_num), hb1]
  have hA : (blockEnd (j + 1) : ℚ) = ((j : ℚ) + 1) * (3 * ((j : ℚ) + 1) - 1) / 2 := by
    rw [hb1, Nat.cast_div hdvd (by norm_num)]; push_cast; ring
  have hcount : blockEnd (j + 1 + 1) - blockEnd (j + 1 + 1 - 1) = 3 * (j + 1) + 1 := by
    rw [show j + 1 + 1 - 1 = j + 1 from rfl, hb2]; omega
  simp only [a, show j + 1 + 1 - 1 = j + 1 from rfl]
  rw [show j + 1 + 1 - 1 = j + 1 from rfl] at hcount
  rw [hcount, listsum]
  have h := core (j + 1) (by omega)
  have hsum : ∑ i ∈ range (3 * (j + 1) + 1), (1 : ℚ) / ((blockEnd (j + 1) + i + 1 : ℕ) : ℚ) =
      ∑ i ∈ range (3 * (j + 1) + 1), 1 / (((j + 1 : ℕ) : ℚ) * (3 * ((j + 1 : ℕ) : ℚ) - 1) / 2 + i + 1) := by
    apply sum_congr rfl; intro i _; push_cast; rw [hA]
  rw [hsum]
  set HM := ((3 * (j + 1) + 1 : ℕ) : ℚ) /
    ∑ i ∈ range (3 * (j + 1) + 1), 1 / (((j + 1 : ℕ) : ℚ) * (3 * ((j + 1 : ℕ) : ℚ) - 1) / 2 + i + 1) with hHM
  have h1 : (3 * ((j + 1 : ℕ) : ℚ) ^ 2 + 2 * ((j + 1 : ℕ) : ℚ) + 2) / 2 - 1 / 2 ≤ HM := by
    rw [hHM]; push_cast at h ⊢; exact h.1
  have h2 : HM < (3 * ((j + 1 : ℕ) : ℚ) ^ 2 + 2 * ((j + 1 : ℕ) : ℚ) + 2) / 2 := by
    rw [hHM]; push_cast at h ⊢; exact h.2
  push_cast at h1 h2
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · have hfl : ⌊HM⌋ = (6 * (k : ℤ) ^ 2 + 8 * k + 3) := by
      rw [Int.floor_eq_iff]; push_cast at h1 h2 ⊢; constructor <;> nlinarith
    have hm : (-1 : ℤ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hfl, hm]; push_cast; ring
  · have hfl : ⌊HM⌋ = (6 * (k : ℤ) ^ 2 + 14 * k + 8) := by
      rw [Int.floor_eq_iff]; push_cast at h1 h2 ⊢; constructor <;> nlinarith
    have hm : (-1 : ℤ) ^ (2 * k + 1 + 1) = 1 := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]; norm_num
    rw [hfl, hm]; push_cast; ring

end P227017

open OMA.S_oeis_a227017_c2 PowerSeries P227017 in
theorem OMA.solution : type_of% @OMA.S_oeis_a227017_c2.main := by
  have v1 : a 1 = 1 := by decide +kernel
  have v2 : a 2 = 3 := by have := closed 1 le_rfl; norm_num at this; omega
  have v3 : a 3 = 8 := by have := closed 2 (by norm_num); norm_num at this; omega
  have v4 : a 4 = 17 := by have := closed 3 (by norm_num); norm_num at this; omega
  have v5 : a 5 = 28 := by have := closed 4 (by norm_num); norm_num at this; omega
  have hrec : ∀ n : ℕ, 6 ≤ n → a n = 2 * a (n - 1) - 2 * a (n - 3) + a (n - 4) := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
    have e1 := closed (k + 5) (by omega)
    have e2 := closed (k + 4) (by omega)
    have e3 := closed (k + 2) (by omega)
    have e4 := closed (k + 1) (by omega)
    rw [show k + 6 - 1 = k + 4 + 1 by omega, show k + 6 - 3 = k + 2 + 1 by omega,
      show k + 6 - 4 = k + 1 + 1 by omega, show k + 6 = k + 5 + 1 by omega]
    have : 4 * a (k + 5 + 1) = 4 * (2 * a (k + 4 + 1) - 2 * a (k + 2 + 1) + a (k + 1 + 1)) := by
      push_cast at e1 e2 e3 e4
      linear_combination e1 - 2 * e2 + 2 * e3 - e4
    omega
  refine ⟨closed, hrec, ?_⟩
  have hD : ((1 - X) ^ 3 * (1 + X) : PowerSeries ℤ) = 1 - X ^ 1 * C 2 + X ^ 3 * C 2 - X ^ 4 := by
    simp only [map_ofNat]; ring
  have hN : (1 + X + 2 * X ^ 2 + 3 * X ^ 3 - X ^ 4 : PowerSeries ℤ) =
      1 + X + X ^ 2 * C 2 + X ^ 3 * C 3 - X ^ 4 := by
    simp only [map_ofNat]; ring
  rw [hD, hN]
  ext k
  simp only [mul_sub, mul_add, mul_one, ← mul_assoc, map_sub, map_add, coeff_mul_C,
    coeff_mul_X_pow', coeff_mk, coeff_one, coeff_X_pow, coeff_X]
  rcases Nat.lt_or_ge k 5 with h | h
  · interval_cases k <;> simp [v1, v2, v3, v4, v5]
  · have := hrec (k + 1) (by omega)
    rw [show k + 1 - 1 = k - 1 + 1 by omega, show k + 1 - 3 = k - 3 + 1 by omega,
      show k + 1 - 4 = k - 4 + 1 by omega] at this
    simp only [show 1 ≤ k by omega, show 3 ≤ k by omega, show 4 ≤ k by omega, if_true,
      show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
      show k ≠ 4 by omega, if_false]
    simp
    linarith
