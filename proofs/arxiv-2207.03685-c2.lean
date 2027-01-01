import OMAStatements.S_arxiv_2207_03685_c2
import Mathlib

namespace PfTor
open OMA.S_arxiv_2207_03685_c2 Filter Topology Finset

lemma split (g : ℕ → ℕ → ℝ) (m : ℕ) : ∏ b ∈ range (m + 2), ∏ a ∈ range b, g a b =
    g 0 1 * ∏ b ∈ range m, (g 0 (b + 2) * g 1 (b + 2) * ∏ a ∈ range b, g (a + 2) (b + 2)) := by
  rw [prod_range_succ', prod_range_succ']
  simp only [range_zero, prod_empty, mul_one, zero_add, range_one, prod_singleton]
  rw [mul_comm]
  congr 1
  apply prod_congr rfl
  intro b _
  rw [prod_range_succ', prod_range_succ']
  ring

lemma factor {q : ℝ} (hq : 0 < q) (c : ℝ) : q ^ (c / 2) - q ^ (-(c / 2)) = -q ^ (-(c / 2)) * (1 - q ^ c) := by
  have : q ^ (c / 2) = q ^ (-(c / 2)) * q ^ c := by rw [← Real.rpow_add hq]; congr 1; ring
  rw [this]; ring

lemma ratio {q : ℝ} (hq : 0 < q) (c d : ℝ) :
    (q ^ ((c + d) / 2) - q ^ (-((c + d) / 2))) / (q ^ (d / 2) - q ^ (-(d / 2))) =
      q ^ (-(c / 2)) * ((1 - q ^ (c + d)) / (1 - q ^ d)) := by
  rw [factor hq, factor hq]
  have h1 : q ^ (-((c + d) / 2)) = q ^ (-(d / 2)) * q ^ (-(c / 2)) := by
    rw [← Real.rpow_add hq]; congr 1; ring
  have h2 : q ^ (-(d / 2)) ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
  rw [h1, show -(q ^ (-(d / 2)) * q ^ (-(c / 2))) * (1 - q ^ (c + d)) =
    -q ^ (-(d / 2)) * (q ^ (-(c / 2)) * (1 - q ^ (c + d))) by ring, mul_div_mul_left _ _ (neg_ne_zero.2 h2),
    mul_div_assoc]

/-- The part of the quantum dimension without monomials. -/
noncomputable def R (m n j : ℕ) (q : ℝ) : ℝ := (1 - q ^ (2 * j + 1)) / (1 - q) *
  ∏ b ∈ range m, ((1 - q ^ (n + j + (b + 2))) / (1 - q ^ (b + 2)) * ((1 - q ^ (n - j + (b + 1))) / (1 - q ^ (b + 1))))

lemma qdim_eq {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (m n j : ℕ) (hj : j ≤ n) :
    qdim (m + 2) (wt n (n - j)) q = q ^ (-(j : ℝ) - m * n) * R m n j q := by
  have hc : ((n - j : ℕ) : ℝ) = (n : ℝ) - j := Nat.cast_sub hj
  unfold qdim
  simp only [ratio hq]
  rw [split]
  have e0 : q ^ (-((wt n (n - j) 0 - wt n (n - j) 1) / 2)) *
      ((1 - q ^ (wt n (n - j) 0 - wt n (n - j) 1 + (((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)))) /
        (1 - q ^ (((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)))) =
      q ^ (-(j : ℝ)) * ((1 - q ^ (2 * j + 1)) / (1 - q)) := by
    have h1 : -((wt n (n - j) 0 - wt n (n - j) 1) / 2) = -(j : ℝ) := by simp [wt, hc]; ring
    have h2 : wt n (n - j) 0 - wt n (n - j) 1 + (((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) = ((2 * j + 1 : ℕ) : ℝ) := by
      simp [wt, hc]; ring
    have h3 : (((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) = 1 := by simp
    rw [h1, h2, h3, Real.rpow_natCast, Real.rpow_one]
  rw [e0, R]
  have e1 : ∀ b ∈ range m,
      (q ^ (-((wt n (n - j) 0 - wt n (n - j) (b + 2)) / 2)) *
        ((1 - q ^ (wt n (n - j) 0 - wt n (n - j) (b + 2) + (((b + 2 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)))) /
          (1 - q ^ (((b + 2 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)))) *
      (q ^ (-((wt n (n - j) 1 - wt n (n - j) (b + 2)) / 2)) *
        ((1 - q ^ (wt n (n - j) 1 - wt n (n - j) (b + 2) + (((b + 2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)))) /
          (1 - q ^ (((b + 2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)))))  *
      ∏ a ∈ range b, q ^ (-((wt n (n - j) (a + 2) - wt n (n - j) (b + 2)) / 2)) *
        ((1 - q ^ (wt n (n - j) (a + 2) - wt n (n - j) (b + 2) + (((b + 2 : ℕ) : ℝ) - ((a + 2 : ℕ) : ℝ)))) /
          (1 - q ^ (((b + 2 : ℕ) : ℝ) - ((a + 2 : ℕ) : ℝ))))) =
      q ^ (-(n : ℝ)) * ((1 - q ^ (n + j + (b + 2))) / (1 - q ^ (b + 2)) *
        ((1 - q ^ (n - j + (b + 1))) / (1 - q ^ (b + 1)))) := by
    intro b _
    have hp : ∏ a ∈ range b, q ^ (-((wt n (n - j) (a + 2) - wt n (n - j) (b + 2)) / 2)) *
        ((1 - q ^ (wt n (n - j) (a + 2) - wt n (n - j) (b + 2) + (((b + 2 : ℕ) : ℝ) - ((a + 2 : ℕ) : ℝ)))) /
          (1 - q ^ (((b + 2 : ℕ) : ℝ) - ((a + 2 : ℕ) : ℝ)))) = 1 := by
      apply prod_eq_one
      intro a ha
      have hab := mem_range.1 ha
      have h0 : wt n (n - j) (a + 2) - wt n (n - j) (b + 2) = 0 := by simp [wt]
      have h1 : q ^ (((b + 2 : ℕ) : ℝ) - ((a + 2 : ℕ) : ℝ)) < 1 := by
        apply Real.rpow_lt_one hq.le hq1
        push_cast
        have : (a : ℝ) < b := by exact_mod_cast hab
        linarith
      rw [h0, zero_add, div_self (by linarith)]
      simp
    have h1 : -((wt n (n - j) 0 - wt n (n - j) (b + 2)) / 2) = -((n + j : ℝ) / 2) := by
      simp [wt, hc]; ring
    have h2 : wt n (n - j) 0 - wt n (n - j) (b + 2) + (((b + 2 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) =
        ((n + j + (b + 2) : ℕ) : ℝ) := by simp [wt, hc]; ring
    have h3 : (((b + 2 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) = ((b + 2 : ℕ) : ℝ) := by simp
    have h4 : -((wt n (n - j) 1 - wt n (n - j) (b + 2)) / 2) = -((n - j : ℝ) / 2) := by
      simp [wt, hc]
    have h5 : wt n (n - j) 1 - wt n (n - j) (b + 2) + (((b + 2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) =
        ((n - j + (b + 1) : ℕ) : ℝ) := by simp [wt, hc]; ring
    have h6 : (((b + 2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) = ((b + 1 : ℕ) : ℝ) := by push_cast; ring
    have h7 : q ^ (-(n : ℝ)) = q ^ (-((n + j : ℝ) / 2)) * q ^ (-((n - j : ℝ) / 2)) := by
      rw [← Real.rpow_add hq]; congr 1; ring
    rw [hp, h1, h2, h3, h4, h5, h6, h7, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
    ring
  rw [prod_congr rfl e1, prod_mul_distrib, prod_const, card_range]
  have e2 : q ^ (-(j : ℝ) - m * n) = q ^ (-(j : ℝ)) * (q ^ (-(n : ℝ))) ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le, ← Real.rpow_add hq]; congr 1; ring
  rw [e2]; ring

lemma sum_wt (f : ℕ → ℝ → ℝ) (hf : ∀ i, f i 0 = 0) (m n k : ℕ) :
    ∑ i ∈ range (m + 2), f i (wt n k i) = f 0 (2 * n - k) + f 1 k := by
  rw [sum_range_succ', sum_range_succ', sum_eq_zero]
  · simp [wt]; ring
  · intro i _; simp [wt, hf]

lemma pair_eq (m n k : ℕ) : pairing (m + 2) (wt n k) = (2 * n - k) * ((m + 1) / 2) + k * ((m + 1) / 2 - 1) := by
  rw [pairing, sum_wt (fun i x => x * ((((m + 2 : ℕ) : ℝ) - 1) / 2 - i)) (by simp)]
  push_cast; ring

lemma twist_eq (m n k : ℕ) : twist (m + 2) (wt n k) =
    ((2 * n - k) ^ 2 + k ^ 2 - (2 * n) ^ 2 / (m + 2)) / 2 + pairing (m + 2) (wt n k) := by
  rw [twist, sum_wt (fun _ x => x ^ 2) (by simp), sum_wt (fun _ x => x) (by simp)]
  push_cast; ring

lemma tri (j : ℕ) : ((j * (j + 1) / 2 : ℕ) : ℝ) = (j : ℝ) * (j + 1) / 2 := by
  have h := Nat.div_mul_cancel (Nat.even_mul_succ_self j).two_dvd
  have : ((j * (j + 1) / 2 : ℕ) : ℝ) * 2 = (j : ℝ) * (j + 1) := by exact_mod_cast h
  linarith

def e (p' j : ℕ) : ℕ := p' * (j * (j + 1) / 2) - j

lemma tri_ge (j : ℕ) : j ≤ j * (j + 1) / 2 := by
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  rcases j with _ | j
  · simp
  · nlinarith

lemma e_le (p' j : ℕ) (hp : 3 ≤ p') : 2 * j ≤ p' * (j * (j + 1) / 2) - j := by
  have := tri_ge j
  have : 3 * j ≤ p' * (j * (j + 1) / 2) := Nat.mul_le_mul hp this
  omega

lemma e_cast (p' j : ℕ) (hp : 3 ≤ p') : ((e p' j : ℕ) : ℝ) = p' * ((j : ℝ) * (j + 1) / 2) - j := by
  have := e_le p' j hp
  have h2 : j ≤ p' * (j * (j + 1) / 2) := by omega
  rw [e, Nat.cast_sub h2, Nat.cast_mul, tri]

/-- The normalised invariant. -/
noncomputable def f (m p' n : ℕ) (q : ℝ) : ℝ := ∑ j ∈ range (n + 1), (-1) ^ j * q ^ e p' j * R m n j q

lemma jones_eq (m p' n : ℕ) (hp : 3 ≤ p') {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    jones (m + 2) p' n q / trail (m + 2) p' n q = f m p' n q := by
  have ht : trail (m + 2) p' n q ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (Real.rpow_pos_of_pos hq _).ne'
  rw [div_eq_iff ht, jones, f, ← sum_range_reflect, sum_mul]
  apply sum_congr rfl
  intro j hj
  have hj : j ≤ n := by have := mem_range.1 hj; omega
  have hc : ((n - j : ℕ) : ℝ) = (n : ℝ) - j := Nat.cast_sub hj
  rw [show n + 1 - 1 - j = n - j by omega, qdim_eq hq hq1 m n j hj, trail, ← Real.rpow_mul hq.le]
  have hs : (-1 : ℝ) ^ n = (-1) ^ (n - j) * (-1) ^ j := by rw [← pow_add]; congr 1; omega
  have hs2 : (-1 : ℝ) ^ j * (-1) ^ j = 1 := by rw [← mul_pow]; simp
  have hx : q ^ (-(j : ℝ) - m * n) * q ^ (twist (m + 2) (wt n (n - j)) * ((p' : ℝ) / 2)) =
      q ^ e p' j * q ^ ((p' : ℝ) / 2 * twist (m + 2) (wt n n) - pairing (m + 2) (wt n n)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hq, ← Real.rpow_add hq, e_cast p' j hp, twist_eq, twist_eq, pair_eq,
      pair_eq, hc]
    congr 1
    ring
  rw [hs]
  calc _ = (-1 : ℝ) ^ (n - j) * R m n j q *
        (q ^ (-(j : ℝ) - m * n) * q ^ (twist (m + 2) (wt n (n - j)) * ((p' : ℝ) / 2))) := by ring
    _ = (-1 : ℝ) ^ (n - j) * R m n j q * ((-1 : ℝ) ^ j * (-1) ^ j) * (q ^ e p' j *
        q ^ ((p' : ℝ) / 2 * twist (m + 2) (wt n n) - pairing (m + 2) (wt n n))) := by rw [hx, hs2, mul_one]
    _ = _ := by ring

lemma trailing (m p' n : ℕ) (hp : 3 ≤ p') : Tendsto (f m p' n) (𝓝 0) (𝓝 1) := by
  have h0 : f m p' n 0 = 1 := by
    rw [f, sum_range_succ', sum_eq_zero]
    · simp [e, R]
    · intro j _
      have := e_le p' (j + 1) hp
      have : e p' (j + 1) ≠ 0 := by unfold e; omega
      simp [this]
  have hc : ContinuousAt (f m p' n) 0 := by
    unfold f R
    have hx : ∀ k : ℕ, (1 : ℝ) - 0 ^ (k + 1) ≠ 0 := by intro k; simp
    apply tendsto_finsetSum
    intro j _
    apply ContinuousAt.mul (by fun_prop)
    apply ContinuousAt.mul
    · exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
    · apply tendsto_finsetProd
      intro b _
      exact ContinuousAt.mul (ContinuousAt.div (by fun_prop) (by fun_prop) (hx (b + 1)))
        (ContinuousAt.div (by fun_prop) (by fun_prop) (hx b))
  have := hc.tendsto
  rwa [h0] at this

/-- The common denominator. -/
noncomputable def D (m : ℕ) (q : ℝ) : ℝ := (1 - q) * ∏ b ∈ range m, ((1 - q ^ (b + 2)) * (1 - q ^ (b + 1)))

lemma rootProd_split (m : ℕ) (q : ℝ) : rootProd (m + 2) q = D m q * rootProd m q := by
  rw [rootProd, split (fun a b => 1 - q ^ (b - a)), D, rootProd, mul_assoc, ← prod_mul_distrib]
  simp

lemma one_sub_pos {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (k : ℕ) : 0 < 1 - q ^ (k + 1) := by
  have := pow_lt_one₀ hq.le hq1 (Nat.succ_ne_zero k)
  simpa using this

lemma limit_f (m p' : ℕ) (hp : 3 ≤ p') {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    Tendsto (fun n => f m p' n q) atTop
      (𝓝 (∑' j : ℕ, (-1) ^ j * q ^ e p' j * ((1 - q ^ (2 * j + 1)) / D m q))) := by
  have hR : ∀ n j, R m n j q = (1 - q ^ (2 * j + 1)) / D m q *
      ∏ b ∈ range m, ((1 - q ^ (n + j + (b + 2))) * (1 - q ^ (n - j + (b + 1)))) := by
    intro n j
    rw [R, D, prod_congr rfl (fun b _ => div_mul_div_comm _ _ _ _), prod_div_distrib]
    rw [div_mul_div_comm, div_mul_eq_mul_div]
  have hDpos : 0 < D m q := by
    refine mul_pos (by linarith) (prod_pos fun b _ => mul_pos (one_sub_pos hq hq1 _) (one_sub_pos hq hq1 _))
  have hD : f m p' = fun n q => f m p' n q := rfl
  have hs : ∀ n, f m p' n q = ∑' j : ℕ, if j ∈ range (n + 1) then (-1) ^ j * q ^ e p' j * R m n j q else 0 := by
    intro n
    rw [tsum_eq_sum (s := range (n + 1)) (fun j hj => if_neg hj), f]
    exact sum_congr rfl (fun j hj => (if_pos hj).symm)
  simp only [hs]
  have b01 : ∀ k : ℕ, 0 ≤ 1 - q ^ k ∧ 1 - q ^ k ≤ 1 := fun k =>
    ⟨by have := pow_le_one₀ (n := k) hq.le hq1.le; linarith, by have := pow_pos hq k; linarith⟩
  apply tendsto_tsum_of_dominated_convergence (bound := fun j => q ^ j * (1 / D m q))
  · exact (summable_geometric_of_lt_one hq.le hq1).mul_right _
  · intro j
    have ht : Tendsto (fun n => (-1) ^ j * q ^ e p' j * R m n j q) atTop
        (𝓝 ((-1) ^ j * q ^ e p' j * ((1 - q ^ (2 * j + 1)) / D m q))) := by
      apply Tendsto.const_mul
      simp only [hR]
      have hq0 := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1
      have : Tendsto (fun n => ∏ b ∈ range m, ((1 - q ^ (n + j + (b + 2))) * (1 - q ^ (n - j + (b + 1))))) atTop
          (𝓝 (∏ b ∈ range m, ((1 - 0) * (1 - 0)))) := by
        apply tendsto_finsetProd
        intro b _
        apply Tendsto.mul
        · apply Tendsto.const_sub
          exact hq0.comp (tendsto_atTop_mono (f := fun n => n) (fun n => by omega) tendsto_id)
        · apply Tendsto.const_sub
          refine hq0.comp (tendsto_atTop_mono (f := fun n => n - j) (fun n => by omega) (tendsto_sub_atTop_nat j))
      have h2 := this.const_mul ((1 - q ^ (2 * j + 1)) / D m q)
      simpa using h2
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop j] with n hn
    rw [if_pos (mem_range.2 (by omega))]
  · refine Eventually.of_forall fun n j => ?_
    have hb : 0 ≤ q ^ j * (1 / D m q) := by positivity
    split_ifs with h
    · rw [hR, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have h1 : ‖q ^ e p' j‖ ≤ q ^ j := by
        rw [Real.norm_of_nonneg (by positivity)]
        have := e_le p' j hp
        exact pow_le_pow_of_le_one hq.le hq1.le (by unfold e; omega)
      have h2 : ‖(1 - q ^ (2 * j + 1)) / D m q *
          ∏ b ∈ range m, ((1 - q ^ (n + j + (b + 2))) * (1 - q ^ (n - j + (b + 1))))‖ ≤ 1 / D m q := by
        have hp0 : 0 ≤ ∏ b ∈ range m, ((1 - q ^ (n + j + (b + 2))) * (1 - q ^ (n - j + (b + 1)))) :=
          prod_nonneg fun b _ => mul_nonneg (b01 _).1 (b01 _).1
        have hp1 : ∏ b ∈ range m, ((1 - q ^ (n + j + (b + 2))) * (1 - q ^ (n - j + (b + 1)))) ≤ 1 :=
          prod_le_one (fun b _ => mul_nonneg (b01 _).1 (b01 _).1)
            (fun b _ => mul_le_one₀ (b01 _).2 (b01 _).1 (b01 _).2)
        rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (b01 _).1 hDpos.le) hp0)]
        calc _ ≤ (1 - q ^ (2 * j + 1)) / D m q * 1 :=
              mul_le_mul_of_nonneg_left hp1 (div_nonneg (b01 _).1 hDpos.le)
          _ ≤ _ := by rw [mul_one]; exact div_le_div_of_nonneg_right (b01 _).2 hDpos.le
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    · simpa using hb

/-- The two-sided theta series. -/
noncomputable def u (p' : ℕ) (q : ℝ) (i : ℤ) : ℝ := (-1) ^ i * q ^ ((p' : ℤ) * (i * (i + 1) / 2) - i)

lemma tri_int (i : ℤ) : i * (i + 1) / 2 * 2 = i * (i + 1) := Int.ediv_mul_cancel (Int.even_mul_succ_self i).two_dvd

lemma u_nat (p' : ℕ) (hp : 3 ≤ p') (q : ℝ) (j : ℕ) : u p' q j = (-1) ^ j * q ^ e p' j := by
  have h1 : ((j * (j + 1) / 2 : ℕ) : ℤ) = (j : ℤ) * (j + 1) / 2 := by push_cast; rfl
  have h2 : j ≤ p' * (j * (j + 1) / 2) := by have := e_le p' j hp; omega
  have : (p' : ℤ) * ((j : ℤ) * (j + 1) / 2) - j = ((e p' j : ℕ) : ℤ) := by
    rw [e, Nat.cast_sub h2, Nat.cast_mul, h1]
  rw [u, this, zpow_natCast, zpow_natCast]

lemma u_neg (p' : ℕ) (hp : 3 ≤ p') {q : ℝ} (hq : 0 < q) (j : ℕ) :
    u p' q (-((j : ℤ) + 1)) = -((-1) ^ j * q ^ (e p' j + (2 * j + 1))) := by
  have h1 : ((j * (j + 1) / 2 : ℕ) : ℤ) = (j : ℤ) * (j + 1) / 2 := by push_cast; rfl
  have h2 : j ≤ p' * (j * (j + 1) / 2) := by have := e_le p' j hp; omega
  have h3 : (-((j : ℤ) + 1)) * (-((j : ℤ) + 1) + 1) / 2 = (j : ℤ) * (j + 1) / 2 := by congr 1; ring
  have : (p' : ℤ) * ((-((j : ℤ) + 1)) * (-((j : ℤ) + 1) + 1) / 2) - (-((j : ℤ) + 1)) =
      ((e p' j + (2 * j + 1) : ℕ) : ℤ) := by
    rw [h3, Nat.cast_add, e, Nat.cast_sub h2, Nat.cast_mul, h1]; push_cast; ring
  rw [u, this, zpow_natCast, zpow_neg, ← Nat.cast_succ, zpow_natCast, ← inv_pow, pow_succ]
  norm_num

lemma hcomp : IsCompl (Set.range (fun m : ℤ => -2 * m)) (Set.range (fun m : ℤ => 2 * m - 1)) := by
  constructor
  · rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    simp only at hb
    omega
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    change x ∈ _ ∪ _
    rcases Int.even_or_odd' x with ⟨k, rfl | rfl⟩
    · exact Or.inl ⟨-k, by simp⟩
    · exact Or.inr ⟨k + 1, by simp only; ring⟩

lemma charSum_eq (p' : ℕ) (q : ℝ) : charSum p' q = ∑' m : ℤ, (u p' q (-2 * m) + u p' q (2 * m - 1)) := by
  unfold charSum
  apply tsum_congr
  intro m
  have t1 : (-2 * m) * (-2 * m + 1) / 2 = 2 * m ^ 2 - m :=
    Int.ediv_eq_of_eq_mul_left (by norm_num) (by ring)
  have t2 : (2 * m - 1) * (2 * m - 1 + 1) / 2 = 2 * m ^ 2 - m :=
    Int.ediv_eq_of_eq_mul_left (by norm_num) (by ring)
  have s1 : (-1 : ℝ) ^ (-2 * m) = 1 := Even.neg_one_zpow ⟨-m, by ring⟩
  have s2 : (-1 : ℝ) ^ (2 * m - 1) = -1 := Odd.neg_one_zpow ⟨m - 1, by ring⟩
  have r1 : (2 * p' * m ^ 2 - p' * m + 2 * m : ℤ) = p' * (2 * m ^ 2 - m) - -2 * m := by ring
  have r2 : (2 * p' * m ^ 2 - p' * m - 2 * m + 1 : ℤ) = p' * (2 * m ^ 2 - m) - (2 * m - 1) := by ring
  rw [u, u, t1, t2, s1, s2, one_mul, neg_one_mul, ← sub_eq_add_neg, r1, r2]

lemma two_sided (v : ℤ → ℝ) (A : ℝ) (hu : HasSum v A) : ∑' m : ℤ, (v (-2 * m) + v (2 * m - 1)) = A := by
  have i1 : Function.Injective (fun m : ℤ => -2 * m) := fun a b h => by simpa using h
  have i2 : Function.Injective (fun m : ℤ => 2 * m - 1) := fun a b h => by simpa using h
  have h1 := (hu.summable.comp_injective i1).hasSum
  have h2 := (hu.summable.comp_injective i2).hasSum
  have h3 := HasSum.add_isCompl hcomp (i1.hasSum_range_iff.2 h1) (i2.hasSum_range_iff.2 h2)
  rw [← h3.unique hu]
  exact (h1.add h2).tsum_eq

lemma theta (p' : ℕ) (hp : 3 ≤ p') {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    ∑' j : ℕ, (-1) ^ j * q ^ e p' j * (1 - q ^ (2 * j + 1)) = charSum p' q := by
  have g := summable_geometric_of_lt_one hq.le hq1
  have sa : Summable (fun j : ℕ => u p' q j) := by
    refine Summable.of_norm_bounded g fun j => ?_
    rw [u_nat p' hp, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_of_nonneg (by positivity)]
    have := e_le p' j hp
    exact pow_le_pow_of_le_one hq.le hq1.le (by unfold e; omega)
  have sb : Summable (fun j : ℕ => u p' q (-((j : ℤ) + 1))) := by
    refine Summable.of_norm_bounded g fun j => ?_
    rw [u_neg p' hp hq, norm_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_of_le_one hq.le hq1.le (by omega)
  have hu := HasSum.of_nat_of_neg_add_one sa.hasSum sb.hasSum
  rw [charSum_eq, two_sided _ _ hu, ← (sa.hasSum.add sb.hasSum).tsum_eq]
  apply tsum_congr
  intro j
  rw [u_nat p' hp, u_neg p' hp hq, pow_add]
  ring

end PfTor

open OMA.S_arxiv_2207_03685_c2 PfTor Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2207_03685_c2.main := by
  intro r p' hr _ hp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ r by omega)
  constructor
  · intro q hq hq1
    simp only [jones_eq m p' _ hp hq hq1]
    have h := limit_f m p' hp hq hq1
    have hr0 : rootProd m q ≠ 0 := by
      refine Finset.prod_ne_zero_iff.2 fun b _ => Finset.prod_ne_zero_iff.2 fun a ha => ?_
      have := Finset.mem_range.1 ha
      obtain ⟨k, hk⟩ : ∃ k, b - a = k + 1 := ⟨b - a - 1, by omega⟩
      rw [hk]; exact (one_sub_pos hq hq1 k).ne'
    have e1 : rootProd (m + 2 - 2) q / rootProd (m + 2) q * charSum p' q =
        ∑' j : ℕ, (-1) ^ j * q ^ e p' j * ((1 - q ^ (2 * j + 1)) / D m q) := by
      rw [rootProd_split, Nat.add_sub_cancel, div_mul_cancel_right₀ hr0, ← theta p' hp hq hq1, mul_comm, ← tsum_mul_right]
      apply tsum_congr
      intro j
      rw [div_eq_mul_inv]; ring
    rw [e1]
    exact h
  · intro n
    have h := (trailing m p' n hp).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with q hq
    exact (jones_eq m p' n hp hq.1 hq.2).symm
