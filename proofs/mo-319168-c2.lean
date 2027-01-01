import OMAStatements.S_mo_319168_c2

section

open Filter Topology Finset OMA.S_mo_319168_c2

noncomputable def avg (n : ℕ) (f : ℕ → ℝ) :=
  ∑ i ∈ range (n+1), mass n i * f i

variable {n d k j : ℕ} {f g : ℕ → ℝ}

lemma avg_mono (h : ∀ i ≤ n, f i ≤ g i) : avg n f ≤ avg n g :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i (by simpa using hi)) (by unfold mass; positivity)

lemma constAvg (n : ℕ) (b : ℝ) : avg n (fun _ => b) = b := by
  simp [avg, mass, ← sum_mul, ← sum_div, ← Nat.cast_sum, Nat.sum_range_choose]

lemma plusAvg (n : ℕ) (f g : ℕ → ℝ) :
    avg n (fun i => f i + g i) = avg n f + avg n g := by
  simp [avg, mul_add, sum_add_distrib]

lemma symAvg (n : ℕ) (f : ℕ → ℝ) :
    avg n (fun i => f (n-i)) = avg n f := by
  rw [avg, avg, ← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range_succ_iff.1 hi
  simp [mass, Nat.choose_symm h, Nat.sub_sub_self h]

lemma law_split (A : Set ℕ) (d : ℕ) (h : k < n) :
    law k A (d+1) n = avg n (fun i => law k A d i * law k A d (n-i)) :=
  if_neg h.not_ge

lemma law_bounds (k : ℕ) (A : Set ℕ) (d n : ℕ) :
    law k A d n ∈ Set.Icc (0 : ℝ) 1 := by
  induction d generalizing n with
  | zero => rw [law]; split_ifs <;> simp
  | succ d ih =>
    by_cases h : n ≤ k
    · rw [law, if_pos h]; split_ifs <;> simp
    rw [law_split A d (by omega : k < n)]
    exact ⟨(constAvg n 0).ge.trans (avg_mono fun i _ => mul_nonneg (ih i).1 (ih _).1),
      (avg_mono fun i _ => mul_le_one₀ (ih i).2 (ih _).1 (ih _).2).trans_eq (constAvg n 1)⟩

lemma law_capacity (h : k * 2 ^ d < n) : law k Set.univ d n = 0 := by
  induction d generalizing n with
  | zero => simpa [law] using h
  | succ d ih =>
    rw [pow_succ, ← mul_assoc] at h
    have := Nat.le_mul_of_pos_right k (Nat.two_pow_pos d)
    rw [law_split _ d (by omega : k < n)]
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : k * 2 ^ d < i
    · simp [ih hi]
    simp [ih (show k * 2 ^ d < n-i by omega)]

lemma pascal (n : ℕ) (f : ℕ → ℝ) : avg (n+1) f = (avg n f + avg n fun i => f (i+1)) / 2 := by
  simp only [avg, mass, div_mul_eq_mul_div, ← sum_div]
  rw [sum_choose_succ_mul (fun i _ => f i), pow_succ]
  ring

lemma moment (c : ℝ) (r n : ℕ) :
    avg n (fun i => i.choose r / c) = n.choose r / 2 ^ r / c := by
  induction n generalizing r with
  | zero => cases r <;> simp [avg, mass]
  | succ n ih =>
    cases r with
    | zero => simp [constAvg]
    | succ r =>
      simp only [pascal, Nat.choose_succ_succ', Nat.cast_add, add_div, plusAvg, ih]
      ring

lemma law_tail (k n d : ℕ) :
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
    rw [law_split _ d (by omega : k < n)]
    let F := fun i : ℕ => (i.choose (k+1) : ℝ) / (2 ^ k) ^ d
    have b : avg n (fun _ => 1) ≤ avg n (fun i =>
        law k Set.univ d i * law k Set.univ d (n-i) + (F i + F (n-i))) :=
      avg_mono fun i _ => by
        linarith [show _ ≤ F i from ih i, show _ ≤ F (n-i) from ih _,
          mul_nonneg (sub_nonneg.2 (law_bounds k Set.univ d i).2)
            (sub_nonneg.2 (law_bounds k Set.univ d (n-i)).2)]
    rw [constAvg, plusAvg, plusAvg, symAvg, moment] at b
    linear_combination b

lemma gap (hj : j ≤ k) (h : k < n) (d : ℕ) :
    law k {j}ᶜ (d+1) n ≤ 1 - mass n j := by
  have z : law k {j}ᶜ d j = 0 := by cases d <;> simp [law, hj]
  have e := constAvg n 1
  simp only [avg, mul_one] at e
  rw [law_split _ d h]
  refine (avg_mono (g := fun i => 1 - if j = i then 1 else 0) fun i _ => ?_).trans_eq
    (by simp [avg, mul_sub, sum_sub_distrib, e, show j < n+1 by omega])
  split_ifs with hij
  · simp [← hij, z]
  simpa using mul_le_one₀ (law_bounds k {j}ᶜ d i).2 (law_bounds k {j}ᶜ d _).1 (law_bounds k {j}ᶜ d _).2

lemma uniformGap (hj : j ≤ k) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ d n, k < n → law k {j}ᶜ d n ≤ q := by
  let q : ℝ := 1 - 1 / 2^(2*k)
  have hq : 0 ≤ q := sub_nonneg.2 <| div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)
  refine ⟨q, hq, sub_lt_self _ (by positivity), fun d n h => ?_⟩
  induction d generalizing n with
  | zero => simpa [law, h.not_ge] using hq
  | succ d ih =>
    by_cases hn : n ≤ 2*k
    · refine (gap hj h d).trans (sub_le_sub_left (div_le_div₀ (by positivity) ?_ (by positivity)
        (pow_le_pow_right₀ one_le_two hn)) _)
      exact_mod_cast Nat.choose_pos (hj.trans h.le)
    rw [law_split _ d h]
    refine (avg_mono fun i _ => ?_).trans_eq (constAvg n q)
    by_cases hi : k < i
    · exact (mul_le_of_le_one_right (law_bounds k {j}ᶜ d i).1 (law_bounds k {j}ᶜ d _).2).trans (ih i hi)
    exact (mul_le_of_le_one_left (law_bounds k {j}ᶜ d (n-i)).1 (law_bounds k {j}ᶜ d i).2).trans
      (ih _ (by omega))

lemma errAvg (n k : ℕ) : avg n (fun i => 2^k/2^i) = 2^k * (3/4 : ℝ) ^ n := by
  rw [show (3/4 : ℝ) = (1/2 + 1)/2 by norm_num, div_pow, add_pow, sum_div, mul_sum]
  exact sum_congr rfl fun i _ => by simp [mass]; ring

lemma avoid (hj : j ≤ k) (D : ℕ → ℕ) :
    Tendsto (fun n => law k {j}ᶜ (D n) n) atTop (𝓝 0) := by
  obtain ⟨q,hq,h1,hu⟩ := uniformGap hj
  obtain ⟨a,hqa,ha1⟩ := exists_between h1
  have ha := hq.trans_lt hqa
  have el : ∀ i ≤ k, (1:ℝ) ≤ 2^k/2^i := fun i h =>
    (one_le_div (by positivity)).2 (pow_le_pow_right₀ one_le_two h)
  have step : ∀ r : ℕ, ∀ᶠ n in atTop, ∀ d, law k {j}ᶜ d n ≤ a^r := by
    intro r
    induction r with
    | zero => exact .of_forall fun n d => by simpa using (law_bounds k {j}ᶜ d n).2
    | succ r ih =>
      obtain ⟨N,hN⟩ := eventually_atTop.1 ih
      have small := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
        (by norm_num)).const_mul ((2:ℝ)^k)
      rw [mul_zero] at small
      filter_upwards [eventually_ge_atTop (2*N+k+1), small.eventually_lt_const
        (half_pos (mul_pos (pow_pos ha r) (sub_pos.2 hqa)))] with n hn he d
      cases d with
      | zero =>
        rw [law, if_neg (by omega : ¬ (n ≤ k ∧ n ∈ ({j}ᶜ : Set ℕ)))]
        positivity
      | succ d =>
        rw [law_split _ d (by omega : k < n)]
        refine (avg_mono (g := fun i => a^r*q + (2^k/2^i + 2^k/2^(n-i))) fun i _ => ?_).trans ?_
        · have u := law_bounds k {j}ᶜ d i
          have v := law_bounds k {j}ᶜ d (n-i)
          have w := mul_le_one₀ u.2 v.1 v.2
          have E : ∀ i, (0:ℝ) ≤ 2^k/2^i := fun i => by positivity
          have p : 0 ≤ a^r*q := by positivity
          by_cases hi : i ≤ k
          · linarith [el _ hi, E (n-i)]
          by_cases ht : n-i ≤ k
          · linarith [el _ ht, E i]
          refine le_add_of_le_of_nonneg ?_ (add_nonneg (E _) (E _))
          by_cases hni : N ≤ i
          · exact mul_le_mul (hN i hni d) (hu d _ (by omega)) v.1 (by positivity)
          rw [mul_comm (law _ _ _ _)]
          exact mul_le_mul (hN _ (by omega) d) (hu d _ (by omega)) u.1 (by positivity)
        rw [plusAvg, plusAvg, constAvg, symAvg n fun i => 2^k/2^i, errAvg, pow_succ]
        linarith
  refine tendsto_order.2 ⟨fun b hb => .of_forall fun n => hb.trans_le (law_bounds k {j}ᶜ _ n).1,
    fun b hb => ?_⟩
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one hb ha1
  exact (step r).mono fun n hn => (hn _).trans_lt hr

lemma schedule (hk : 0 < k) :
    Tendsto (fun n : ℕ => (n.choose (k+1) : ℝ) /
      (2 ^ k) ^ (3 * (Nat.log 2 n + 1))) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun n => by positivity) ?_ tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast (Nat.mul_le_mul_right n (Nat.choose_le_pow n (k+1))).trans <|
    (Nat.pow_le_pow_right hn (by omega : k+2 ≤ k*3)).trans <|
    (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two n).le _).trans_eq <| by
      rw [← pow_mul, ← pow_mul, Nat.succ_eq_add_one]; ring_nf

lemma finish {N D : ℕ → ℕ}
    (h : Tendsto (fun i => ((N i).choose (k+1) : ℝ) / (2 ^ k) ^ D i) atTop (𝓝 0)) :
    Tendsto (fun i => law k Set.univ (D i) (N i)) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using h.const_sub 1) tendsto_const_nhds
    (fun i => sub_le_comm.mp (law_tail k (N i) (D i))) fun i => (law_bounds k Set.univ _ _).2

theorem OMA.solution : type_of% @OMA.S_mo_319168_c2.main := by
  intro k hk
  exact ⟨fun n => finish (N := fun _ => n) (tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ one_lt_two hk.ne'))),
    fun _ _ => law_capacity, law_tail k, fun _ => finish, fun _ => avoid,
    fun j hj => by simpa using (finish (schedule hk)).sub (avoid hj _)⟩

end
