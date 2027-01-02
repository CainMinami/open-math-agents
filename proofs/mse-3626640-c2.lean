import OMAStatements.S_mse_3626640_c2

open OMA.S_mse_3626640_c2

private theorem mem_bases {H q y : ℕ} (hq : 0 < q) :
    y ∈ bases H q ↔ 0 < y ∧ y ^ q ≤ H := by
  rw [bases, List.mem_range', ← Nat.le_nthRoot_iff hq.ne']
  simp only [one_mul]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨hy, h⟩
    exact ⟨y - 1, by omega, by omega⟩

private theorem recover_pow {p : ℕ} (hp : 0 < p) (x : ℕ) :
    recover p (x ^ p) = x := by
  unfold recover
  split
  · subst p
    exact Nat.sqrt_eq' x
  · exact Nat.nthRoot_pow hp.ne' x

private theorem map_order {α β : Type} (f : α → β) {a b c x y z : α}
    (h : (a,b,c) ∈ orders x y z) :
    (f a, f b, f c) ∈ orders (f x) (f y) (f z) := by
  simpa only [orders, List.map_cons, List.map_nil] using
    List.mem_map_of_mem (f := fun s : α × α × α => (f s.1, f s.2.1, f s.2.2)) h

/- 给出两个枚举位置，利用整根的唯一性恢复第三个底数。 -/
private theorem hit {H p q r a b c m n k : ℕ}
    (hs : IsSolution a b c m n k) (hcH : c ^ k ≤ H)
    (x y z : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hy : 0 < y) (hz : 0 < z) (hyH : y ^ q ≤ H) (hzH : z ^ r ≤ H)
    (ht : x ^ p ∈ targets (y ^ q) (z ^ r))
    (ho : ((a,m),(b,n),(c,k)) ∈ orders (x,p) (y,q) (z,r)) :
    ((a,m),(b,n),(c,k)) ∈ search H p q r := by
  simp only [search, List.mem_flatMap]
  refine ⟨y, (mem_bases hq).mpr ⟨hy, hyH⟩, z, (mem_bases hr).mpr ⟨hz, hzH⟩,
    x ^ p, ht, ?_⟩
  simp only [emit, recover_pow hp, if_true, List.mem_filter]
  exact ⟨ho, decide_eq_true ⟨hs, hcH⟩⟩

private theorem search_spec (H p q r a b c m n k : ℕ) :
    ((a,m),(b,n),(c,k)) ∈ search H p q r ↔
      (m,n,k) ∈ orders p q r ∧ IsSolution a b c m n k ∧ c ^ k ≤ H := by
  constructor
  · simp only [search, List.mem_flatMap]
    rintro ⟨y, _, z, _, t, _, he⟩
    simp only [emit] at he
    split at he
    · rw [List.mem_filter] at he
      exact ⟨map_order Prod.snd he.1, of_decide_eq_true he.2⟩
    · simp at he
  · rintro ⟨ho, hs, hcH⟩
    have hs' := hs
    obtain ⟨ha,hb,hc,hm,hn,hk,_,_,_,_,he⟩ := hs'
    have haH : a ^ m ≤ H := by omega
    have hbH : b ^ n ≤ H := by omega
    simp [orders] at ho
    rcases ho with ⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_⟩ <;>
      subst p q r
    · refine hit hs hcH a b c hm hn hk hb hc hbH hcH ?_ (by simp [orders])
      simp [targets]
      omega
    · refine hit hs hcH a c b hm hk hn hc hb hcH hbH ?_ (by simp [orders])
      simp [targets]
      omega
    · refine hit hs hcH b a c hn hm hk ha hc haH hcH ?_ (by simp [orders])
      simp [targets]
      omega
    · refine hit hs hcH c a b hk hm hn ha hb haH hbH ?_ (by simp [orders])
      simp [targets]
      omega
    · refine hit hs hcH b c a hn hk hm hc ha hcH haH ?_ (by simp [orders])
      simp [targets]
      omega
    · refine hit hs hcH c b a hk hn hm hb ha hbH haH ?_ (by simp [orders])
      simp [targets]
      omega

private theorem count_spec (H q r : ℕ) :
    probeCount H q r = 2 * Nat.nthRoot q H * Nat.nthRoot r H := by
  simp only [probeCount, targets, List.length_cons, List.length_nil, List.map_const',
    List.sum_replicate, smul_eq_mul, bases, List.length_range']
  ring

private theorem count_first :
    probeCount (10 ^ 15) 3 7 + probeCount (10 ^ 15) 3 8 = 42400000 := by
  have h3 : Nat.nthRoot 3 (10 ^ 15) = 100000 :=
    Nat.nthRoot_eq_of_le_of_lt (by norm_num) (by norm_num)
  have h7 : Nat.nthRoot 7 (10 ^ 15) = 138 :=
    Nat.nthRoot_eq_of_le_of_lt (by norm_num) (by norm_num)
  have h8 : Nat.nthRoot 8 (10 ^ 15) = 74 :=
    Nat.nthRoot_eq_of_le_of_lt (by norm_num) (by norm_num)
  rw [count_spec, count_spec, h3, h7, h8]

private theorem reciprocal_mono {p q r i j k : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hi : p ≤ i) (hj : q ≤ j) (hk : r ≤ k) :
    reciprocalSum i j k ≤ reciprocalSum p q r := by
  have single (x y : ℕ) (hx : 0 < x) (hxy : x ≤ y) :
      1 / (y : ℚ) ≤ 1 / (x : ℚ) :=
    one_div_le_one_div_of_le (by exact_mod_cast hx) (by exact_mod_cast hxy)
  exact add_le_add (add_le_add (single p i hp hi) (single q j hq hj)) (single r k hr hk)

/- 在有序指数上利用倒数和的单调性，依次排除越界的指数。 -/
private theorem priority (p q r : ℕ) (hp : 0 < p) (hpq : p ≤ q) (hqr : q ≤ r) :
    23 / 24 ≤ reciprocalSum p q r ∧ reciprocalSum p q r < 1 ↔
      p = 2 ∧ q = 3 ∧ (r = 7 ∨ r = 8) := by
  constructor
  · rintro ⟨lo, hi⟩
    have above (i j k : ℕ) (h₁ : p ≤ i) (h₂ : q ≤ j) (h₃ : r ≤ k) :
        reciprocalSum i j k < 1 :=
      lt_of_le_of_lt (reciprocal_mono hp (by omega) (by omega) h₁ h₂ h₃) hi
    have below (i j k : ℕ) (h₁ : 0 < i) (h₂ : 0 < j) (h₃ : 0 < k)
        (h₄ : i ≤ p) (h₅ : j ≤ q) (h₆ : k ≤ r) : 23 / 24 ≤ reciprocalSum i j k :=
      lo.trans (reciprocal_mono h₁ h₂ h₃ h₄ h₅ h₆)
    have nn (v : ℕ) : (0 : ℚ) ≤ (v : ℚ)⁻¹ := by positivity
    have p2 : 2 ≤ p := by
      by_contra! h
      have bad := above 1 q r (by omega) le_rfl le_rfl
      norm_num [reciprocalSum] at bad
      linarith only [bad, nn q, nn r]
    have r4 : 4 ≤ r := by
      by_contra! h
      have bad := above 3 3 3 (by omega) (by omega) (by omega)
      norm_num [reciprocalSum] at bad
    have p3 : p < 3 := by
      by_contra! h
      have bad := below 3 3 4 (by decide) (by decide) (by decide) h (by omega) r4
      norm_num [reciprocalSum] at bad
    have q3 : 3 ≤ q := by
      by_contra! h
      have bad := above 2 2 r (by omega) (by omega) le_rfl
      norm_num [reciprocalSum] at bad
      linarith only [bad, nn r]
    have q4 : q < 4 := by
      by_contra! h
      have r5 : 5 ≤ r := by
        by_contra! h'
        have bad := above 2 4 4 (by omega) (by omega) (by omega)
        norm_num [reciprocalSum] at bad
      have bad := below 2 4 5 (by decide) (by decide) (by decide) p2 h r5
      norm_num [reciprocalSum] at bad
    have r7 : 7 ≤ r := by
      by_contra! h
      have bad := above 2 3 6 (by omega) (by omega) (by omega)
      norm_num [reciprocalSum] at bad
    have r9 : r < 9 := by
      by_contra! h
      have bad := below 2 3 9 (by decide) (by decide) (by decide) p2 q3 h
      norm_num [reciprocalSum] at bad
    omega
  · rintro ⟨rfl,rfl,rfl | rfl⟩ <;> norm_num [reciprocalSum]

theorem OMA.solution : type_of% @OMA.S_mse_3626640_c2.main := by
  refine ⟨search_spec, priority, count_spec, count_first, ?_⟩
  intro H hH
  simp only [firstPass, List.mem_append, search_spec]
  refine ⟨Or.inr ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inr ?_⟩
  all_goals
    exact ⟨by decide, by decide, le_trans (by norm_num) hH⟩
