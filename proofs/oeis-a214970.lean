import OMAStatements.S_oeis_a214970

namespace OMA.S_oeis_a214970

open Real

/-! ### Powers of phi -/

lemma phi_pos : 0 < goldenRatio := goldenRatio_pos

lemma phi_ne : goldenRatio ≠ 0 := goldenRatio_ne_zero

lemma zpow_two_step (i : ℤ) : goldenRatio ^ (i + 2) = goldenRatio ^ (i + 1) + goldenRatio ^ i := by
  rw [zpow_add₀ phi_ne, zpow_add₀ phi_ne]
  have h := goldenRatio_sq
  simp only [zpow_ofNat]
  rw [h]
  ring_nf

lemma even_power (x : ℝ) (k : ℕ) :
    x ^ (2 * (k:ℤ)) = x ^ (2*k) ∧ x ^ (-(2 * (k:ℤ))) = x⁻¹ ^ (2*k) := by
  rw [zpow_neg, ← inv_zpow, show 2*(k:ℤ) = (↑(2*k:ℕ):ℤ) by omega]
  simp only [zpow_natCast, and_self]

/-! ### The greedy algorithm on sums with gaps of at least 2 -/

/-- A set of exponents with gaps of at least 2. -/
def Adm (S : Finset ℤ) : Prop := ∀ i ∈ S, ∀ j ∈ S, i < j → i + 2 ≤ j

lemma tail_lt (S : Finset ℤ) (hS : Adm S) (q : ℤ) (hq : ∀ i ∈ S, i ≤ q) :
    ∑ i ∈ S, goldenRatio ^ i < goldenRatio ^ (q + 1) := by
  induction S using Finset.induction_on_max generalizing q with
  | empty => simpa using zpow_pos phi_pos (q + 1)
  | insert a s ha ih =>
    have hadm : Adm s := fun i hi j hj hij =>
      hS i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hs2 : ∀ i ∈ s, i ≤ a - 2 := fun i hi => by
      have := hS i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self a s) (ha i hi)
      omega
    have haq : a ≤ q := hq a (Finset.mem_insert_self a s)
    have hnot : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [Finset.sum_insert hnot]
    have h1 := ih hadm (a - 2) hs2
    have h2 : goldenRatio ^ (a + 1) = goldenRatio ^ a + goldenRatio ^ (a - 2 + 1) := by
      have := zpow_two_step (a - 1)
      rw [show a - 1 + 2 = a + 1 by ring, show a - 1 + 1 = a by ring] at this
      rw [this, show a - 2 + 1 = a - 1 by ring]
    have h3 : goldenRatio ^ (a + 1) ≤ goldenRatio ^ (q + 1) :=
      zpow_le_zpow_right₀ one_lt_goldenRatio.le (by omega)
    linarith

lemma sum_nonneg' (S : Finset ℤ) : 0 ≤ ∑ i ∈ S, goldenRatio ^ i :=
  Finset.sum_nonneg (fun i _ => (zpow_pos phi_pos i).le)

theorem top_eq (S : Finset ℤ) (hS : Adm S) (hne : S.Nonempty) :
    top goldenRatio (∑ i ∈ S, goldenRatio ^ i) = S.max' hne := by
  unfold top
  apply IsGreatest.csSup_eq
  constructor
  · show goldenRatio ^ (S.max' hne) ≤ ∑ i ∈ S, goldenRatio ^ i
    exact Finset.single_le_sum (f := fun i => goldenRatio ^ i)
      (fun i _ => (zpow_pos phi_pos i).le) (S.max'_mem hne)
  · intro i hi
    have hi' : goldenRatio ^ i ≤ ∑ i ∈ S, goldenRatio ^ i := hi
    have ht := tail_lt S hS (S.max' hne) (fun j hj => S.le_max' j hj)
    have : goldenRatio ^ i < goldenRatio ^ (S.max' hne + 1) := lt_of_le_of_lt hi' ht
    have := (zpow_lt_zpow_iff_right₀ one_lt_goldenRatio).mp this
    omega

/-- One greedy step at the exponent p, for the part of the sum at or below p. -/
lemma step (S : Finset ℤ) (hS : Adm S) (p : ℤ) :
    ⌊(∑ i ∈ S.filter (· ≤ p), goldenRatio ^ i) / goldenRatio ^ p⌋₊ = (if p ∈ S then 1 else 0) ∧
      (∑ i ∈ S.filter (· ≤ p), goldenRatio ^ i) -
        (if p ∈ S then 1 else 0 : ℕ) * goldenRatio ^ p = ∑ i ∈ S.filter (· ≤ p - 1), goldenRatio ^ i := by
  have hpos : 0 < goldenRatio ^ p := zpow_pos phi_pos p
  have hadm : Adm (S.filter (· ≤ p - 1)) := fun i hi j hj hij =>
    hS i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij
  have ht := tail_lt _ hadm (p-1) (fun _ hi => (Finset.mem_filter.mp hi).2)
  rw [sub_add_cancel] at ht
  have h0 := sum_nonneg' (S.filter (· ≤ p-1))
  have e : (∑ i ∈ S.filter (· ≤ p), goldenRatio ^ i) =
      (if p ∈ S then 1 else 0 : ℕ) * goldenRatio ^ p +
      ∑ i ∈ S.filter (· ≤ p-1), goldenRatio ^ i := by
    by_cases hp : p ∈ S
    · have h : S.filter (· ≤ p) = insert p (S.filter (· ≤ p-1)) := by
        ext; simp only [Finset.mem_filter, Finset.mem_insert]; grind
      rw [h, Finset.sum_insert (by simp), if_pos hp, Nat.cast_one, one_mul]
    · have h : S.filter (· ≤ p) = S.filter (· ≤ p-1) := by
        ext; simp only [Finset.mem_filter]; grind
      simp [h,hp]
  rw [e]
  refine ⟨?_, by ring⟩
  rw [Nat.floor_eq_iff (by positivity), le_div_iff₀ hpos, div_lt_iff₀ hpos]
  constructor <;> linarith

theorem rem_eq (S : Finset ℤ) (hS : Adm S) (hne : S.Nonempty) (k : ℕ) :
    rem goldenRatio (∑ i ∈ S, goldenRatio ^ i) k =
      ∑ i ∈ S.filter (· ≤ S.max' hne - k), goldenRatio ^ i := by
  have htop := top_eq S hS hne
  induction k with
  | zero =>
    simp only [rem, Nat.cast_zero, sub_zero]
    congr 1
    ext i
    simp only [Finset.mem_filter, iff_self_and]
    exact fun hi => S.le_max' i hi
  | succ k ih =>
    rw [rem, ih, htop]
    obtain ⟨h1, h2⟩ := step S hS (S.max' hne - k)
    rw [h1, h2]
    congr 2
    push_cast
    ring_nf

theorem digit_eq (S : Finset ℤ) (hS : Adm S) (hne : S.Nonempty) (k : ℕ) :
    digit goldenRatio (∑ i ∈ S, goldenRatio ^ i) k = if S.max' hne - k ∈ S then 1 else 0 := by
  unfold digit
  rw [rem_eq S hS hne k, top_eq S hS hne]
  exact (step S hS (S.max' hne - k)).1

theorem chg_eq (S : Finset ℤ) (hS : Adm S) (hne : S.Nonempty) (c : ℝ) :
    chg goldenRatio c (∑ i ∈ S, goldenRatio ^ i) = ∑ i ∈ S, c ^ i := by
  unfold chg
  set N := S.max' hne with hN
  have htop := top_eq S hS hne
  have hle : ∀ i ∈ S, i ≤ N := fun i hi => S.le_max' i hi
  rw [tsum_eq_sum (s := S.image (fun i => (N - i).toNat))]
  · rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro i hi
      have hNi : ((N - i).toNat : ℤ) = N - i := Int.toNat_of_nonneg (by linarith [hle i hi])
      rw [digit_eq S hS hne, htop, ← hN, hNi, show N - (N - i) = i by ring, if_pos hi]
      simp
    · intro i hi j hj hij
      have := hle i hi; have := hle j hj
      change (N-i).toNat = (N-j).toNat at hij
      omega
  · intro k hk
    rw [digit_eq S hS hne, htop, ← hN]
    have : ¬ (N - k ∈ S) := by
      intro h
      apply hk
      refine Finset.mem_image.mpr ⟨N - k, h, ?_⟩
      rw [show N - (N - (k : ℤ)) = k by ring]
      simp
    simp [this]

/-! ### Lucas and Fibonacci numbers -/

lemma lucas_binet (n : ℕ) : (lucas n : ℝ) = goldenRatio ^ n + goldenConj ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lucas]
  | one => simp [lucas, goldenRatio_add_goldenConj]
  | more n ih jh =>
    rw [lucas, Nat.cast_add, ih, jh, pow_add goldenRatio n 2, pow_add goldenConj n 2,
      goldenRatio_sq, goldenConj_sq]
    ring

lemma lucas_pos (n : ℕ) : 1 ≤ lucas n := by
  induction n using Nat.twoStepInduction with
  | zero | one => decide
  | more n h g => rw [lucas]; omega

/-! ### The two families -/

/-- S1(k) = {2j : -(k - 1) <= j <= k - 1}. -/
noncomputable def S1 (k : ℕ) : Finset ℤ :=
  (Finset.Icc (-(k : ℤ) + 1) ((k : ℤ) - 1)).image (fun j => 2 * j)

lemma S1_adm (k : ℕ) : Adm (S1 k) := by
  intro i hi j hj hij
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
  omega

lemma S1_ne (k : ℕ) (hk : 1 ≤ k) : (S1 k).Nonempty :=
  ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩⟩

lemma Icc_succ (k : ℕ) (hk : 1 ≤ k) :
    Finset.Icc (-((k + 1 : ℕ) : ℤ) + 1) (((k + 1 : ℕ) : ℤ) - 1) =
      insert (k : ℤ) (insert (-(k : ℤ)) (Finset.Icc (-(k : ℤ) + 1) ((k : ℤ) - 1))) := by
  ext j
  simp only [Finset.mem_Icc, Finset.mem_insert]
  push_cast
  omega

lemma sum_S1 (k : ℕ) (c : ℝ) :
    ∑ i ∈ S1 k, c ^ i = ∑ j ∈ Finset.Icc (-(k : ℤ) + 1) ((k : ℤ) - 1), c ^ (2 * j) := by
  unfold S1
  rw [Finset.sum_image]
  intro a _ b _ h
  have h' : 2 * a = 2 * b := h
  omega

-- The same geometric sum handles the expansion in both bases.
lemma symmetric (k : ℕ) (hk : 1 ≤ k) (x : ℝ) (hx : x ≠ 0) :
    (∑ j ∈ S1 k, x ^ j) * (x - x⁻¹) = x^(2*k-1) - x⁻¹^(2*k-1) := by
  rw [sum_S1]
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Icc_succ k hk, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
      add_mul, add_mul, ih, mul_neg, (even_power x k).1, (even_power x k).2]
    have step (c : ℝ) : c^(2*k-1) * c = c^(2*k) := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [show 2*(k+1)-1=2*k+1 by omega, pow_succ, pow_succ, ← step x, ← step x⁻¹]
    field_simp
    ring

/-- S2(k) = {2k, 0, -2k}. -/
def S2 (k : ℕ) : Finset ℤ := {2 * (k : ℤ), 0, -(2 * (k : ℤ))}

lemma S2_adm (k : ℕ) : Adm (S2 k) := by
  intro i hi j hj hij
  simp only [S2, Finset.mem_insert, Finset.mem_singleton] at hi hj
  omega

lemma S2_ne (k : ℕ) : (S2 k).Nonempty := ⟨0, by simp [S2]⟩

lemma sum_S2 (k : ℕ) (hk : 1 ≤ k) (c : ℝ) :
    ∑ i ∈ S2 k, c ^ i = c ^ (2 * (k : ℤ)) + 1 + c ^ (-(2 * (k : ℤ))) := by
  unfold S2
  rw [Finset.sum_insert (by simp; try omega), Finset.sum_insert (by simp; try omega),
    Finset.sum_singleton]
  simp
  ring_nf

/-! ### The conjecture -/

end OMA.S_oeis_a214970

open Real OMA.S_oeis_a214970 in
theorem OMA.solution : type_of% @OMA.S_oeis_a214970.main := by
  intro k hk
  constructor
  · let m := 2*k-1
    have odd : Odd m := ⟨k-1,by unfold m; omega⟩
    have h := symmetric k hk goldenRatio goldenRatio_ne_zero
    rw [inv_goldenRatio, sub_neg_eq_add, goldenRatio_add_goldenConj, mul_one, odd.neg_pow,
      sub_neg_eq_add, ← lucas_binet] at h
    refine ⟨lucas_pos _, Nat.fib m, ?_⟩
    rw [← h, chg_eq _ (S1_adm k) (S1_ne k hk), h, Int.cast_natCast, coe_fib_eq, lucas_binet,
      ← mul_div_assoc, eq_div_iff (by positivity)]
    have he : goldenRatio^2 - (goldenRatio^2)⁻¹ = √5 := by
      rw [← inv_pow, inv_goldenRatio, neg_sq, goldenRatio_sq, goldenConj_sq]
      linarith [goldenRatio_sub_goldenConj]
    rw [← he, symmetric k hk _ (pow_ne_zero _ goldenRatio_ne_zero), ← inv_pow,
      inv_goldenRatio, neg_sq, pow_right_comm goldenRatio 2, pow_right_comm goldenConj 2]
    unfold m
    ring
  · refine ⟨by omega, (lucas (2*k) : ℤ) - 1, ?_⟩
    have v (x : ℝ) : ∑ i ∈ S2 k, x^i = x^(2*k) + 1 + x⁻¹^(2*k) := by
      rw [sum_S2 k hk, (even_power x k).1, (even_power x k).2]
    have h : (↑(lucas (2*k)+1 : ℕ) : ℝ) = ∑ i ∈ S2 k, goldenRatio^i := by
      rw [v, inv_goldenRatio, (even_two_mul k).neg_pow, Nat.cast_add, Nat.cast_one, lucas_binet]
      ring
    rw [h, chg_eq _ (S2_adm k) (S2_ne k), v, ← h]
    push_cast
    rw [lucas_binet, ← inv_pow, inv_goldenRatio, neg_sq, pow_right_comm goldenRatio 2,
      pow_right_comm goldenConj 2]
    have p : (goldenRatio * goldenConj) ^ (2*k) = 1 := by
      rw [goldenRatio_mul_goldenConj, pow_mul]; simp
    rw [mul_pow] at p
    linear_combination -2 * p
