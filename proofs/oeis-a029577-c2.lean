import OMAStatements.S_oeis_a029577_c2

open Finset Equiv Equiv.Perm OMA.S_oeis_a029577_c2

namespace A029577

noncomputable section

def types (n : ℕ) : Finset (Multiset ℕ) :=
  univ.image (fun σ : Perm (Fin n) => σ.cycleType)

lemma mem_types (n : ℕ) (m : Multiset ℕ) :
    m ∈ types n ↔ m.sum ≤ n ∧ ∀ i ∈ m, 2 ≤ i := by
  simp only [types, mem_image, mem_univ, true_and]
  rw [exists_with_cycleType_iff, Fintype.card_fin]

def weight (n : ℕ) (m : Multiset ℕ) : ℚ :=
  ((univ.filter fun σ : Perm (Fin n) => σ.cycleType = m).card : ℚ) / n.factorial

def den (n : ℕ) (m : Multiset ℕ) : ℕ :=
  (n - m.sum).factorial * m.prod * ∏ i ∈ m.toFinset, (m.count i).factorial

lemma weight_den {n : ℕ} {m : Multiset ℕ} (h : m ∈ types n) :
    weight n m * den n m = 1 := by
  have he := card_of_cycleType_mul_eq (Fin n) m
  rw [Fintype.card_fin, if_pos ((mem_types n m).mp h)] at he
  unfold weight den
  rw [div_mul_eq_mul_div, ← Nat.cast_mul, he, div_self (by positivity)]

lemma cons_types (n : ℕ) (m : Multiset ℕ) :
    (10 ::ₘ m) ∈ types (n + 10) ↔ m ∈ types n := by
  simp only [mem_types, Multiset.sum_cons, Multiset.mem_cons]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨by omega, fun i hi => h' i (.inr hi)⟩
  · rintro ⟨h, h'⟩
    refine ⟨by omega, ?_⟩
    rintro i (rfl | hi)
    · decide
    · exact h' i hi

lemma mult_factor (m : Multiset ℕ) :
    (∏ i ∈ (10 ::ₘ m).toFinset, ((10 ::ₘ m).count i).factorial) =
      (m.count 10 + 1) * ∏ i ∈ m.toFinset, (m.count i).factorial := by
  have he : (∏ i ∈ insert 10 m.toFinset, (m.count i).factorial) =
      ∏ i ∈ m.toFinset, (m.count i).factorial := by
    apply prod_insert_of_eq_one_if_notMem
    intro h
    rw [Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr h), Nat.factorial_zero]
  rw [Multiset.toFinset_cons, ← he]
  have hmem : 10 ∈ insert 10 m.toFinset := mem_insert_self _ _
  rw [← mul_prod_erase _ _ hmem, ← mul_prod_erase _ (fun i => (m.count i).factorial) hmem,
    Multiset.count_cons_self, Nat.factorial_succ, mul_assoc]
  congr 2
  apply prod_congr rfl
  intro i hi
  rw [Multiset.count_cons_of_ne (mem_erase.mp hi).1]

lemma den_cons (n : ℕ) (m : Multiset ℕ) :
    den (n + 10) (10 ::ₘ m) = den n m * (10 * (m.count 10 + 1)) := by
  unfold den
  rw [mult_factor, Multiset.sum_cons, Multiset.prod_cons,
    show n + 10 - (10 + m.sum) = n - m.sum by omega]
  ring

lemma weight_cons {n : ℕ} {m : Multiset ℕ} (h : m ∈ types n) :
    weight (n + 10) (10 ::ₘ m) * (10 * ((m.count 10 : ℚ) + 1)) = weight n m := by
  have hw := weight_den h
  have hc := weight_den ((cons_types n m).mpr h)
  rw [den_cons, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hc
  apply mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hw)
  rw [hw, mul_assoc, mul_comm (10 * _), hc]

/-- 按循环类型分组，权重就是该类型在所有排列中的比例。 -/
lemma weighted_sum (n : ℕ) (f : Multiset ℕ → ℚ) :
    ∑ m ∈ types n, weight n m * f m =
      (∑ σ : Perm (Fin n), f σ.cycleType) / n.factorial := by
  have h : ∀ σ ∈ (univ : Finset (Perm (Fin n))), σ.cycleType ∈ types n :=
    fun σ hσ => mem_image_of_mem _ hσ
  rw [← sum_fiberwise_of_maps_to' h f]
  simp only [weight, div_mul_eq_mul_div, ← sum_div, sum_const, nsmul_eq_mul]

lemma total_weight (n : ℕ) : ∑ m ∈ types n, weight n m = 1 := by
  simpa [Fintype.card_perm, Nat.factorial_ne_zero] using weighted_sum n (fun _ => 1)

lemma event_weight (n : ℕ) :
    (∑ m ∈ types n, weight n m * (if 10 ∈ m then 1 else 0)) = a n / n.factorial := by
  rw [weighted_sum n (fun m => if 10 ∈ m then 1 else 0)]
  simp [a]

/-- 在均匀随机排列中，选出 j 个不同的 10-循环（不计顺序）的平均方法数。 -/
def moment (n j : ℕ) : ℚ :=
  ∑ m ∈ types n, weight n m * ((m.count 10).choose j : ℚ)

lemma moment_step (n j : ℕ) :
    moment n j = 10 * ((j : ℚ) + 1) * moment (n + 10) (j + 1) := by
  unfold moment
  rw [mul_sum]
  let t := (types (n + 10)).filter (fun m => 10 ∈ m)
  refine Eq.trans ?_ (sum_subset (show t ⊆ types (n + 10) from filter_subset _ _) ?_)
  · refine sum_bij (fun m _ => 10 ::ₘ m) ?_ ?_ ?_ ?_
    · intro m hm
      exact mem_filter.mpr ⟨(cons_types n m).mpr hm, Multiset.mem_cons_self _ _⟩
    · intro m _ m' _ he
      exact (Multiset.cons_inj_right 10).mp he
    · intro m hm
      obtain ⟨ha, hb⟩ := mem_filter.mp hm
      refine ⟨m.erase 10, (cons_types n _).mp ?_, Multiset.cons_erase hb⟩
      rwa [Multiset.cons_erase hb]
    · intro m hm
      have hj : ((m.count 10 : ℚ) + 1) * ((m.count 10).choose j : ℚ) =
          (((m.count 10 + 1).choose (j + 1)) : ℚ) * ((j : ℚ) + 1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq (m.count 10) j
      rw [Multiset.count_cons_self, ← weight_cons hm]
      linear_combination 10 * weight (n + 10) (10 ::ₘ m) * hj
  · intro m hm hmt
    have h : 10 ∉ m := fun he => hmt (mem_filter.mpr ⟨hm, he⟩)
    rw [Multiset.count_eq_zero.mpr h, Nat.choose_zero_succ]
    simp

def D (j : ℕ) : ℚ := 10 ^ j * (j.factorial : ℚ)

lemma D_pos (j : ℕ) : 0 < D j := by
  unfold D
  positivity

lemma D_succ (j : ℕ) : D (j + 1) = 10 * ((j : ℚ) + 1) * D j := by
  simp only [D, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

lemma moment_eq (n j : ℕ) (hj : 10 * j ≤ n) : moment n j = 1 / D j := by
  induction j generalizing n with
  | zero => simp [moment, D, total_weight]
  | succ j ih =>
    have hs := moment_step (n - 10) j
    rw [Nat.sub_add_cancel (by omega : 10 ≤ n), ih _ (by omega)] at hs
    rw [eq_div_iff (D_pos (j + 1)).ne', D_succ]
    calc
      _ = (10 * ((j : ℚ) + 1) * moment n (j + 1)) * D j := by ring
      _ = 1 := by rw [← hs, one_div_mul_cancel (D_pos j).ne']

lemma count_bound (m : Multiset ℕ) : 10 * m.count 10 ≤ m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons i m ih =>
    rw [Multiset.sum_cons]
    by_cases hi : 10 = i
    · subst i
      rw [Multiset.count_cons_self]
      omega
    · rw [Multiset.count_cons_of_ne hi]
      omega

lemma alternating (c b : ℕ) (h : c ≤ b) :
    (∑ j ∈ range (b + 1), (-1 : ℚ) ^ j * c.choose j) = if c = 0 then 1 else 0 := by
  have he : (∑ j ∈ range (c + 1), (-1 : ℚ) ^ j * c.choose j) = (0 : ℚ) ^ c := by
    simpa using (add_pow (-1 : ℚ) 1 c).symm
  rw [← sum_subset (range_mono (Nat.succ_le_succ h)) ?_, he]
  · split_ifs with hc
    · simp [hc]
    · exact zero_pow hc
  · intro j _ hj
    rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hj; omega)]
    simp

def B (b : ℕ) : ℚ :=
  1 - ∑ j ∈ range (b + 1), (-1 : ℚ) ^ j / D j

/-- 对每个循环类型应用容斥，再将求和次序交换。 -/
lemma proportion (n : ℕ) : a n / n.factorial = B (n / 10) := by
  have hsum : (∑ j ∈ range (n / 10 + 1), (-1 : ℚ) ^ j / D j) =
      ∑ m ∈ types n, weight n m * (if 10 ∈ m then 0 else 1) := by
    calc
      _ = ∑ j ∈ range (n / 10 + 1), (-1 : ℚ) ^ j * moment n j := by
        refine sum_congr rfl fun j hj => ?_
        rw [moment_eq n j (by rw [mem_range] at hj; omega), ← mul_div_assoc, mul_one]
      _ = ∑ m ∈ types n, weight n m *
            ∑ j ∈ range (n / 10 + 1), (-1 : ℚ) ^ j * (m.count 10).choose j := by
        simp only [moment, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun m _ => sum_congr rfl fun j _ => ?_
        ring
      _ = _ := by
        refine sum_congr rfl fun m hm => ?_
        have h := (count_bound m).trans ((mem_types n m).mp hm).1
        rw [alternating _ _ (by omega)]
        simp only [Multiset.count_eq_zero, ite_not]
  rw [← event_weight, B, hsum, eq_sub_iff_add_eq, ← sum_add_distrib]
  refine Eq.trans (sum_congr rfl ?_) (total_weight n)
  intro m _
  by_cases h : 10 ∈ m <;> simp [h]

lemma S_eq (k : ℕ) : S k = D k * B k := by
  induction k with
  | zero => simp [S, B, D]
  | succ k ih =>
    have hb : B (k + 1) = B k - (-1 : ℚ) ^ (k + 1) / D (k + 1) := by
      rw [B, B, sum_range_succ _ (k + 1), ← sub_sub]
    rw [S, ih, hb, mul_sub, mul_div_cancel₀ _ (D_pos (k + 1)).ne', D_succ]
    ring

lemma S_ge (k : ℕ) : 1 ≤ S (k + 1) := by
  induction k with
  | zero => norm_num [S]
  | succ k ih =>
    have hsign : (-1 : ℚ) ^ (k + 1 + 1) ≤ 1 := by
      simpa using le_abs_self ((-1 : ℚ) ^ (k + 1 + 1))
    have hmul := mul_le_mul_of_nonneg_left ih
      (by positivity : 0 ≤ 10 * (((k + 1 : ℕ) : ℚ) + 1))
    rw [S]
    linarith [show (0 : ℚ) ≤ ((k + 1 : ℕ) : ℚ) by positivity]

lemma count_eq (n : ℕ) :
    a n = (n.factorial : ℚ) * (S (n / 10) / D (n / 10)) := by
  rw [S_eq, mul_div_cancel_left₀ _ (D_pos _).ne', mul_comm]
  exact (div_eq_iff (by positivity : (n.factorial : ℚ) ≠ 0)).mp (proportion n)

lemma fact_step {n : ℕ} (hn : 0 < n) :
    (n.factorial : ℚ) = (n : ℚ) * ((n - 1).factorial : ℚ) := by
  cases n with
  | zero => omega
  | succ n => rw [Nat.factorial_succ, Nat.cast_mul, Nat.succ_sub_one]

end

end A029577

open A029577

theorem OMA.solution : type_of% @OMA.S_oeis_a029577_c2.main := by
  constructor
  · intro n hn hr
    rw [count_eq n, count_eq (n - 1), fact_step (by omega : 0 < n),
      show n / 10 = (n - 1) / 10 by omega, mul_assoc]
  · rintro (_ | k) hk
    · omega
    have hs : S k ≠ 0 := by
      cases k with
      | zero => omega
      | succ j => exact ne_of_gt (lt_of_lt_of_le zero_lt_one (S_ge j))
    rw [count_eq (10 * (k + 1)), count_eq (10 * (k + 1) - 1),
      fact_step (by omega : 0 < 10 * (k + 1)),
      show 10 * (k + 1) / 10 = k + 1 by omega,
      show (10 * (k + 1) - 1) / 10 = k by omega,
      Nat.succ_sub_one, D_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    have hd := (D_pos k).ne'
    field_simp
