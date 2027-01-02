import OMAStatements.S_oeis_a066885_c2
import Mathlib


namespace A66885
open OMA.S_oeis_a066885_c2 Filter Topology

lemma pp (n : ℕ) : (prime n).Prime := Nat.prime_nth_prime _

lemma p3 (n : ℕ) (hn : 2 ≤ n) : 3 ≤ prime n := by
  have : Nat.nth Nat.Prime 1 ≤ Nat.nth Nat.Prime (n - 1) :=
    Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)
  rwa [Nat.nth_prime_one_eq_three] at this

lemma four (n : ℕ) (hn : 2 ≤ n) : ∃ k : ℕ, a n = 4 * k + 1 := by
  have h3 := p3 n hn
  have hodd : prime n % 2 = 1 := (pp n).eq_two_or_odd.resolve_left (by omega)
  obtain ⟨t, ht⟩ : ∃ t, prime n = 2 * t + 1 := ⟨prime n / 2, by omega⟩
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self t
  refine ⟨k, ?_⟩
  have hk' : (t : ℚ) * (t + 1) = k + k := by exact_mod_cast hk
  rw [a, ht]
  push_cast
  linear_combination 2 * hk'

lemma avg (n : ℕ) : a n = (∑ i ∈ Finset.Icc 1 (prime n ^ 2), (i : ℚ)) / (prime n : ℚ) ^ 2 := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.Icc 1 m, (i : ℚ) = m * (m + 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring
  have h0 : (prime n : ℚ) ≠ 0 := by exact_mod_cast (pp n).ne_zero
  rw [h, a]; push_cast
  field_simp

noncomputable def f (k : ℕ) : ℕ →*₀ ℝ where
  toFun n := 1 / (n : ℝ) ^ (k + 1)
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by push_cast; rw [mul_pow]; field_simp

lemma eul (k : ℕ) (c : ℝ) (h : HasSum (fun n : ℕ => 1 / (n : ℝ) ^ (k + 1)) c) :
    Tendsto (fun N : ℕ => ∏ p ∈ Nat.primesBelow N, (1 - 1 / (p : ℝ) ^ (k + 1))⁻¹) atTop (𝓝 c) := by
  have h1 : Summable (fun n => ‖f k n‖) := h.summable.norm
  have := EulerProduct.eulerProduct_completely_multiplicative h1
  have e : ∑' n, f k n = c := h.tsum_eq
  rw [e] at this
  exact this

lemma nthprod (F : ℕ → ℝ) (N : ℕ) : ∏ p ∈ Nat.primesBelow (Nat.nth Nat.Prime N), F p =
    ∏ i ∈ Finset.range N, F (Nat.nth Nat.Prime i) := by
  have hinj : Function.Injective (Nat.nth Nat.Prime) :=
    Nat.nth_injective Nat.infinite_setOfPred_prime
  rw [← Finset.prod_image (f := F) (s := Finset.range N) (g := Nat.nth Nat.Prime) hinj.injOn]
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext p
  simp only [Nat.mem_primesBelow, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨Nat.count Nat.Prime p, ?_, Nat.nth_count h2⟩
    rw [← Nat.nth_count h2] at h1
    exact (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).1 h1
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(Nat.nth_lt_nth Nat.infinite_setOfPred_prime).2 hi, Nat.prime_nth_prime _⟩

lemma prod : Tendsto (fun N : ℕ => ∏ n ∈ Finset.Icc 2 N, (1 - 1 / a n)) atTop (𝓝 (2 / 3)) := by
  have h2 := eul 1 _ hasSum_zeta_two
  have h4 := eul 3 _ hasSum_zeta_four
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h := (h4.div (h2.mul h2) (by positivity)).comp
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have h' : Tendsto (fun N : ℕ => ∏ i ∈ Finset.range N,
      (1 - 2 / ((Nat.nth Nat.Prime i : ℝ) ^ 2 + 1))) atTop (𝓝 (2 / 5)) := by
    convert h using 1
    · funext N
      simp only [Function.comp, Pi.div_apply]
      rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib,
        nthprod (fun p => (1 - 1 / (p : ℝ) ^ (3 + 1))⁻¹ /
          ((1 - 1 / (p : ℝ) ^ (1 + 1))⁻¹ * (1 - 1 / (p : ℝ) ^ (1 + 1))⁻¹))]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hp : (1 : ℝ) < Nat.nth Nat.Prime i := by
        exact_mod_cast (Nat.prime_nth_prime i).one_lt
      generalize (Nat.nth Nat.Prime i : ℝ) = x at hp
      have e1 : x ≠ 0 := by linarith
      have e2 : x ^ 2 - 1 ≠ 0 := by nlinarith
      have e3 : x ^ 4 - 1 ≠ 0 := by
        have : x ^ 4 - 1 = (x ^ 2 - 1) * (x ^ 2 + 1) := by ring
        rw [this]; positivity
      have e4 : x ^ 2 + 1 ≠ 0 := by positivity
      have t1 : (1 - 1 / x ^ (3 + 1))⁻¹ = x ^ 4 / (x ^ 4 - 1) := by field_simp
      have t2 : (1 - 1 / x ^ (1 + 1))⁻¹ = x ^ 2 / (x ^ 2 - 1) := by field_simp
      rw [t1, t2]
      field_simp
      ring
    · congr 1
      field_simp
      norm_num
  have hR : Tendsto (fun N : ℕ => (((∏ n ∈ Finset.Icc 2 N, (1 - 1 / a n)) : ℚ) : ℝ)) atTop
      (𝓝 (((2 / 3 : ℚ)) : ℝ)) := by
    have h3 := h'.mul_const (5 / 3)
    have e : (2 / 5 * (5 / 3) : ℝ) = ((2 / 3 : ℚ) : ℝ) := by norm_num
    rw [e] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    push_cast
    induction N, hN using Nat.le_induction with
    | base => simp [Nat.nth_prime_zero_eq_two]; norm_num
    | succ N hN ih =>
      rw [Finset.prod_range_succ, Finset.prod_Icc_succ_top (by omega), ← ih, a, prime,
        Nat.add_sub_cancel]
      push_cast
      have : (Nat.nth Nat.Prime N : ℝ) ^ 2 + 1 ≠ 0 := by positivity
      field_simp
  exact (Rat.isUniformEmbedding_coe_real.isEmbedding.tendsto_nhds_iff).2 hR

lemma desc : ∀ x : ℕ, ∀ y : ℤ, 0 < x → 0 < y → (x : ℤ) ^ 2 + 1 = 2 * y ^ 2 →
    ∃ m : ℕ, nsw m = x ∧ (nsw (m + 1) = 3 * x + 4 * y) := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro y hx hy h
    by_cases h1 : x = 1
    · subst h1
      have : y = 1 := by push_cast at h; nlinarith
      subst this
      exact ⟨0, by simp [nsw], by simp [nsw]⟩
    have h2 : x ≠ 2 := by
      rintro rfl
      push_cast at h
      omega
    have hx2 : (3 : ℤ) ≤ x := by exact_mod_cast (by omega : 3 ≤ x)
    have g1 : 0 < 3 * (x : ℤ) - 4 * y := by nlinarith
    have g2 : 3 * (x : ℤ) - 4 * y < x := by nlinarith
    have g3 : 0 < 3 * y - 2 * (x : ℤ) := by nlinarith
    have hz : ((3 * (x : ℤ) - 4 * y).toNat : ℤ) = 3 * (x : ℤ) - 4 * y :=
      Int.toNat_of_nonneg g1.le
    obtain ⟨m, hm1, hm2⟩ := ih (3 * (x : ℤ) - 4 * y).toNat (by omega) (3 * y - 2 * x)
      (by omega) g3 (by rw [hz]; linear_combination h)
    rw [hz] at hm1 hm2
    refine ⟨m + 1, by rw [hm2]; ring, ?_⟩
    rw [nsw, hm1, hm2]; ring

lemma sq (n : ℕ) (_ : 2 ≤ n) (c : ℤ) (h : a n = (c : ℚ) ^ 2) :
    (∃ m : ℕ, nsw m = prime n) ∧
      (∑ d ∈ (prime n).divisors, (d : ℚ) ^ 2) / (prime n).divisors.card = (c : ℚ) ^ 2 := by
  refine ⟨?_, by
    rw [Nat.Prime.sum_divisors (pp n), (pp n).divisors, Finset.card_pair (pp n).one_lt.ne, ← h, a]
    push_cast; ring⟩
  have h1 : ((prime n : ℤ)) ^ 2 + 1 = 2 * |c| ^ 2 := by
    rw [sq_abs, a] at *
    have : ((prime n : ℚ)) ^ 2 + 1 = 2 * (c : ℚ) ^ 2 := by linear_combination 2 * h
    exact_mod_cast this
  have hp := (pp n).pos
  have hc : 0 < |c| := by
    refine abs_pos.2 ?_
    rintro rfl
    simp at h1
    nlinarith
  obtain ⟨m, hm, _⟩ := desc _ _ hp hc h1
  exact ⟨m, hm⟩

lemma vals : a 2 = 5 ∧ a 3 = 13 ∧ a 4 = 25 := by
  have h3 : Nat.nth Nat.Prime 3 = 7 := Nat.nth_count (p := Nat.Prime) (n := 7) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [a, prime, Nat.nth_prime_one_eq_three]; norm_num
  · rw [a, prime, Nat.nth_prime_two_eq_five]; norm_num
  · rw [a, prime, h3]; norm_num
end A66885

theorem OMA.solution : type_of% @OMA.S_oeis_a066885_c2.main :=
  ⟨A66885.vals, A66885.prod, A66885.sq, A66885.four, fun n _ => A66885.avg n⟩
