import OMAStatements.S_mo_319168_c2

open Filter Topology Finset OMA.S_mo_319168_c2

namespace Bucket

noncomputable def avg (n : ℕ) (f : ℕ → ℝ) :=
  ∑ i ∈ range (n+1), mass n i * f i

variable {n d k j : ℕ} {f g : ℕ → ℝ}

lemma mono (h : ∀ i ≤ n, f i ≤ g i) : avg n f ≤ avg n g := by
  apply sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (h i (by simpa using hi)) (by unfold mass; positivity)

lemma constAvg (n : ℕ) (b : ℝ) : avg n (fun _ => b) = b := by
  unfold avg mass
  rw [← sum_mul, ← sum_div, ← Nat.cast_sum, Nat.sum_range_choose]
  simp

lemma plusAvg (n : ℕ) (f g : ℕ → ℝ) :
    avg n (fun i => f i + g i) = avg n f + avg n g := by
  simp [avg, mul_add, sum_add_distrib]

lemma symAvg (n : ℕ) (f : ℕ → ℝ) :
    avg n (fun i => f (n-i)) = avg n f := by
  unfold avg
  conv => rhs; rw [← sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  simp only [Nat.add_sub_cancel, mass, Nat.choose_symm (show i ≤ n by simpa using hi)]

lemma split (A : Set ℕ) (d : ℕ) (h : k < n) :
    law k A (d+1) n = avg n (fun i => law k A d i * law k A d (n-i)) := by
  rw [law, if_neg (by omega : ¬ n ≤ k)]
  rfl

lemma bounds (k : ℕ) (A : Set ℕ) (d n : ℕ) :
    law k A d n ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  induction d generalizing n with
  | zero => rw [law]; split_ifs <;> simp
  | succ d ih =>
    by_cases h : n ≤ k
    · rw [law, if_pos h]; split_ifs <;> simp
    rw [split A d (by omega : k < n)]
    constructor
    · nth_rw 1 [← constAvg n 0]
      exact mono fun i _ => mul_nonneg (ih i).1 (ih _).1
    · rw [← constAvg n 1]
      exact mono fun i _ => mul_le_one₀ (ih i).2 (ih _).1 (ih _).2

lemma capacity (h : k * 2 ^ d < n) : law k Set.univ d n = 0 := by
  induction d generalizing n with
  | zero => simp only [pow_zero, mul_one] at h; simp [law, h.not_ge]
  | succ d ih =>
    rw [pow_succ, ← mul_assoc] at h
    rw [split _ d (show k < n from lt_of_le_of_lt
      (by rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)) h)]
    apply sum_eq_zero
    intro i _
    by_cases hi : k * 2 ^ d < i
    · simp [ih hi]
    simp [ih (show k * 2 ^ d < n-i by omega)]

lemma moment (r n : ℕ) :
    avg n (fun i => (i.choose r : ℝ)) = (n.choose r : ℝ) / 2 ^ r := by
  by_cases h : n < r
  · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_div]
    apply sum_eq_zero
    intro i hi
    rw [mem_range] at hi
    simp [Nat.choose_eq_zero_of_lt (show i < r by omega)]
  have e : ∑ i ∈ range (n+1), n.choose i * i.choose r =
      n.choose r * 2^(n-r) := by
    rw [show n+1 = r + (n-r+1) by omega, sum_range_add,
      sum_eq_zero (s := range r) (by
        intro i hi
        simp [Nat.choose_eq_zero_of_lt (mem_range.mp hi)]), zero_add,
      ← Nat.sum_range_choose, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [Nat.choose_mul (by omega : r ≤ r+i), Nat.add_sub_cancel_left]
  unfold avg mass
  simp_rw [div_mul_eq_mul_div, ← Nat.cast_mul]
  rw [← sum_div, ← Nat.cast_sum, e, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]

lemma tail (k n d : ℕ) :
    1 - law k Set.univ d n ≤ (n.choose (k+1) : ℝ) / (2 ^ k) ^ d := by
  induction d generalizing n with
  | zero =>
    by_cases h : n ≤ k
    · simp [law, h]
    simp only [law, if_neg (show ¬(n ≤ k ∧ n ∈ Set.univ) by tauto), sub_zero,
      pow_zero, div_one]
    exact_mod_cast Nat.choose_pos (show k+1 ≤ n by omega)
  | succ d ih =>
    by_cases h : n ≤ k
    · simp [law, h]; positivity
    rw [split _ d (show k < n by omega), sub_le_comm]
    let F := fun i : ℕ => (i.choose (k+1) : ℝ) / (2 ^ k) ^ d
    have m : avg n F = (n.choose (k+1) : ℝ) / 2 ^ (k+1) / (2 ^ k) ^ d := by
      rw [← moment]
      simp [avg, F, sum_div, mul_div_assoc]
    have b : avg n (fun _ => 1) ≤ avg n (fun i =>
        law k Set.univ d i * law k Set.univ d (n-i) + (F i + F (n-i))) := by
      apply mono
      intro i _
      have u : 1 - law k Set.univ d i ≤ F i := ih i
      have v : 1 - law k Set.univ d (n-i) ≤ F (n-i) := ih _
      linarith [mul_nonneg (sub_nonneg.mpr (bounds k Set.univ d i).2)
        (sub_nonneg.mpr (bounds k Set.univ d (n-i)).2)]
    rw [constAvg, plusAvg, plusAvg, symAvg, m] at b
    rw [sub_le_iff_le_add]
    convert b using 2
    rw [pow_succ, pow_succ]
    field_simp
    ring

lemma gap (hj : j ≤ k) (h : k < n) (d : ℕ) :
    law k {j}ᶜ (d+1) n ≤ 1 - mass n j := by
  let f := fun i => law k {j}ᶜ d i * law k {j}ᶜ d (n-i)
  have z : law k {j}ᶜ d j = 0 := by
    cases d <;> simp [law, hj]
  have e : mass n j * (1 - f j) = mass n j := by simp [f, z]
  have b : mass n j * (1 - f j) ≤ avg n (fun i => 1 - f i) := by
    apply single_le_sum (f := fun i => mass n i * (1 - f i)) _ (mem_range.mpr (by omega))
    intro i _
    exact mul_nonneg (by unfold mass; positivity) (sub_nonneg.mpr
      (mul_le_one₀ (bounds k {j}ᶜ d i).2 (bounds k {j}ᶜ d _).1 (bounds k {j}ᶜ d _).2))
  have t : avg n (fun i => 1 - f i) = avg n (fun _ => 1) - avg n f := by
    simp only [avg, mul_sub, sum_sub_distrib]
  rw [e, t, constAvg] at b
  rw [split _ d h]
  exact le_sub_comm.mp b

lemma uniformGap (hj : j ≤ k) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ d n, k < n → law k {j}ᶜ d n ≤ q := by
  let q : ℝ := 1 - 1 / 2^(2*k)
  have hq : 0 ≤ q := sub_nonneg.mpr (one_div_le_one_div_of_le
    (by norm_num : (0:ℝ) < 1) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := 2*k)) |>.trans
      (by norm_num))
  refine ⟨q, hq, sub_lt_self _ (by positivity), ?_⟩
  intro d
  induction d with
  | zero =>
    intro n h
    simpa [law, h.not_ge] using hq
  | succ d ih =>
    intro n h
    by_cases hn : n ≤ 2*k
    · apply (gap hj h d).trans
      apply sub_le_sub_left
      unfold mass
      apply div_le_div₀ (by positivity) _ (by positivity) (pow_le_pow_right₀ (by norm_num) hn)
      exact_mod_cast Nat.choose_pos (hj.trans h.le)
    rw [split _ d h]
    conv => rhs; rw [← constAvg n q]
    apply mono
    intro i _
    by_cases hi : k < i
    · exact (mul_le_of_le_one_right (bounds k {j}ᶜ d i).1 (bounds k {j}ᶜ d _).2).trans (ih i hi)
    exact (mul_le_of_le_one_left (bounds k {j}ᶜ d (n-i)).1 (bounds k {j}ᶜ d i).2).trans
      (ih _ (by omega))

noncomputable def err (k i : ℕ) : ℝ := 2 ^ k * (1/2 : ℝ) ^ i

lemma errAvg (n k : ℕ) : avg n (err k) = 2 ^ k * (3/4 : ℝ) ^ n := by
  rw [show (3/4 : ℝ) = (1/2 + 1)/2 by norm_num, div_pow, add_pow, sum_div, mul_sum]
  apply sum_congr rfl
  intro i _
  unfold mass err
  rw [one_pow]
  ring

lemma errLarge (h : j ≤ k) : 1 ≤ err k j := by
  unfold err
  rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
  exact pow_le_pow_right₀ (by norm_num) h

lemma avoid (hj : j ≤ k) (D : ℕ → ℕ) :
    Tendsto (fun n => law k {j}ᶜ (D n) n) atTop (𝓝 0) := by
  obtain ⟨q,hq,h1,hu⟩ := uniformGap hj
  let a := (q+1)/2
  have ha : 0 < a := by unfold a; linarith
  have hqa : q < a := by unfold a; linarith
  have ha1 : a < 1 := by unfold a; linarith
  have step : ∀ r : ℕ, ∀ᶠ n in atTop, ∀ d, law k {j}ᶜ d n ≤ a^r := by
    intro r
    induction r with
    | zero => exact Eventually.of_forall fun n d => by simpa using (bounds k {j}ᶜ d n).2
    | succ r ih =>
      obtain ⟨N,hN⟩ := eventually_atTop.1 ih
      have small : Tendsto (fun n : ℕ => (2:ℝ)^k * (3/4:ℝ)^n) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).const_mul ((2:ℝ)^k)
      filter_upwards [eventually_ge_atTop (2*N+k+1),
        small.eventually (gt_mem_nhds (show 0 < a^r * (a-q)/2 by
          have := sub_pos.mpr hqa
          positivity))] with n hn he
      change (2:ℝ)^k * (3/4:ℝ)^n < a^r * (a-q)/2 at he
      intro d
      cases d with
      | zero =>
        rw [law, if_neg (by omega : ¬ (n ≤ k ∧ n ∈ ({j}ᶜ : Set ℕ)))]
        positivity
      | succ d =>
        rw [split _ d (show k < n by omega)]
        apply le_trans (b := avg n (fun i => a^r*q + (err k i + err k (n-i))))
        · apply mono
          intro i _
          have ei : 0 ≤ err k i := by unfold err; positivity
          have ej : 0 ≤ err k (n-i) := by unfold err; positivity
          have p : 0 ≤ a^r*q := by positivity
          have u := bounds k {j}ᶜ d i
          have v := bounds k {j}ᶜ d (n-i)
          have w := mul_le_one₀ u.2 v.1 v.2
          by_cases hi : i ≤ k
          · exact w.trans (by linarith [errLarge hi])
          by_cases ht : n-i ≤ k
          · exact w.trans (by linarith [errLarge ht])
          apply le_add_of_le_of_nonneg _ (add_nonneg ei ej)
          by_cases hni : N ≤ i
          · exact mul_le_mul (hN i hni d) (hu d _ (by omega)) v.1 (by positivity)
          rw [mul_comm (law _ _ _ _)]
          exact mul_le_mul (hN _ (by omega) d) (hu d _ (by omega)) u.1 (by positivity)
        rw [plusAvg, plusAvg, constAvg, symAvg, errAvg, pow_succ]
        linarith
  apply tendsto_order.2
  constructor
  · intro b hb
    exact Eventually.of_forall fun n => hb.trans_le (bounds k {j}ᶜ _ n).1
  intro b hb
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one hb ha1
  filter_upwards [step r] with n hn
  exact (hn _).trans_lt hr

lemma schedule (hk : 0 < k) :
    Tendsto (fun n : ℕ => (n.choose (k+1) : ℝ) /
      (2 ^ k) ^ (3 * (Nat.log 2 n + 1))) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_one_div_atTop_nhds_zero_nat (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  apply (div_le_div_iff₀ (by positivity) hp).2
  rw [one_mul]
  exact_mod_cast calc
    n.choose (k+1) * n ≤ n^(k+1) * n := Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)
    _ = n^(k+2) := (pow_succ n (k+1)).symm
    _ ≤ n^(k*3) := Nat.pow_le_pow_right hn (by omega)
    _ ≤ (2^(Nat.log 2 n + 1))^(k*3) :=
      Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le _
    _ = (2^k)^(3*(Nat.log 2 n + 1)) := by
      rw [← pow_mul, ← pow_mul, mul_comm (Nat.log 2 n + 1), mul_assoc]

lemma finish {N D : ℕ → ℕ}
    (h : Tendsto (fun i => ((N i).choose (k+1) : ℝ) / (2 ^ k) ^ D i) atTop (𝓝 0)) :
    Tendsto (fun i => law k Set.univ (D i) (N i)) atTop (𝓝 1) := by
  have t := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  rw [sub_zero] at t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le t tendsto_const_nhds
    (fun i => sub_le_comm.mp (tail k (N i) (D i))) (fun i => (bounds k Set.univ _ _).2)

end Bucket

open Bucket

theorem OMA.solution : type_of% @OMA.S_mo_319168_c2.main := by
  intro k hk
  refine ⟨?_, fun _ _ h => capacity h, tail k, fun D h =>
    finish (N := id) (D := D) h, fun _ hj => avoid hj, ?_⟩
  · intro n
    apply finish (N := fun _ => n) (D := id)
    have hp : (1 : ℝ) < 2^k := one_lt_pow₀ (by norm_num) hk.ne'
    have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ ((2:ℝ)^k)⁻¹)
      (inv_lt_one_of_one_lt₀ hp)).const_mul (n.choose (k+1) : ℝ)
    simpa [div_eq_mul_inv, inv_pow] using t
  · intro j hj
    let D := fun n => 3 * (Nat.log 2 n + 1)
    have t := (finish (N := id) (D := D) (schedule hk)).sub (avoid hj D)
    rw [sub_zero] at t
    exact t
