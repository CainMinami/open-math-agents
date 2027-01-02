import OMAStatements.S_oeis_a089588_c2
open OMA.S_oeis_a089588_c2 Finset

/-!
取素数 p = 22697。相邻幂的差取最小非负余数后求和，每次下降恰好多计 p，
其余项首尾相消。若底数的某次幂为 -1，则余数两两互补。否则除去底数 1，
底数的阶为 2837，与 2 生成同一子群。只需核算该子群的八个陪集，
用 3 的前八个幂作代表元。
-/

namespace Counter
local instance : Fact (Nat.Prime 22697) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 2837) := ⟨by norm_num⟩
abbrev F := ZMod 22697

def S (n : ℕ) (a x : F) := ∑ i ∈ range n, (a ^ i * x).val

lemma shift {n : ℕ} {a : F} (h : a ^ n = 1) (x : F) (j : ℕ) :
    S n a (a ^ j * x) = S n a x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, ← ih]
    generalize a ^ j * x = y
    have e := sum_range_succ' (fun i => (a ^ i * y).val) n
    rw [sum_range_succ, h, one_mul, pow_zero, one_mul] at e
    simp only [pow_succ, mul_assoc] at e
    exact (Nat.add_right_cancel e).symm

def run : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => x + run n (2*x%22697)

lemma run_eq (n : ℕ) (x : F) : S n 2 x = run n x.val := by
  induction n generalizing x with
  | zero => simp [S, run]
  | succ n ih =>
    unfold S
    rw [sum_range_succ', run, Nat.add_comm x.val]
    simp only [pow_succ, mul_assoc, pow_zero, one_mul]
    rw [← show (2*x).val = 2*x.val%22697 by rw [ZMod.val_mul]; rfl]
    exact congrArg (· + x.val) (ih _)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma value : run 2837 1 = 33137620 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma two : (2 : F)^2837 = 1 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma eight : IsPrimitiveRoot ((3 : F)^2837) 8 := by
  apply IsPrimitiveRoot.mk_of_lt _ (by decide)
  · rw [← pow_mul]
    exact ZMod.pow_card_sub_one_eq_one (by decide : (3 : F) ≠ 0)
  intro i hi hl
  interval_cases i <;> decide +kernel

lemma root {a : F} (h : a^2837 = 1) (ha : a ≠ 1) : IsPrimitiveRoot a 2837 := by
  have e := IsPrimitiveRoot.orderOf a
  rwa [orderOf_eq_prime h ha] at e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma bound2 (x : F) (hx : x ≠ 0) : S 2837 2 x ≤ 33137620 := by
  obtain ⟨i, hi, he⟩ := eight.eq_pow_of_pow_eq_one
    (ξ := x^2837) (by rw [← pow_mul]; exact ZMod.pow_card_sub_one_eq_one hx)
  rw [← pow_mul, Nat.mul_comm, pow_mul] at he
  obtain ⟨j, _, hj⟩ := (root two (by decide)).eq_pow_of_pow_eq_one
    (ξ := x / 3^i) (by rw [div_pow, he, div_self (pow_ne_zero _ hx)])
  have ex := (eq_div_iff (pow_ne_zero i (by decide : (3 : F) ≠ 0))).mp hj
  rw [← ex, shift two, run_eq]
  interval_cases i <;> decide +kernel

lemma oddBound (a x : F) (ha : a ≠ 0) (hx : x ≠ 0) (h : a^2837 = 1)
    (hn : a ≠ 1) : S 22696 a x ≤ 265100960 := by
  obtain ⟨j, _, hj⟩ := (root h hn).eq_pow_of_pow_eq_one two
  have hp : a^22696 = 1 := ZMod.pow_card_sub_one_eq_one ha
  have e (i : ℕ) : S 22696 a (2^i * x) = S 22696 a x := by
    rw [← hj, ← pow_mul, shift hp]
  have u : (∑ i ∈ range 2837, S 22696 a (2^i * x)) ≤ 22696 * 33137620 := by
    unfold S
    rw [sum_comm]
    calc
      _ ≤ ∑ _i ∈ range 22696, 33137620 := by
        apply sum_le_sum
        intro k _
        simp only [mul_left_comm (a^k)]
        exact bound2 _ (mul_ne_zero (pow_ne_zero _ ha) hx)
      _ = _ := by rw [sum_const, card_range, smul_eq_mul]
  simp only [e, sum_const, card_range, smul_eq_mul] at u
  omega

lemma minusPower {a : F} (m : ℕ) (h : a^(2837 * 2^m) = 1) (hn : a^2837 ≠ 1) :
    ∃ j : ℕ, a^j = -1 := by
  induction m with
  | zero => simp [hn] at h
  | succ m ih =>
    rw [pow_succ, ← Nat.mul_assoc, pow_mul, sq_eq_one_iff] at h
    exact h.elim ih (fun e => ⟨_, e⟩)

lemma evenBound (a x : F) (ha : a ≠ 0) (hx : x ≠ 0) (hn : a^2837 ≠ 1) :
    S 22696 a x ≤ 265100960 := by
  have hp : a^22696 = 1 := ZMod.pow_card_sub_one_eq_one ha
  obtain ⟨j,hj⟩ := minusPower 3 hp hn
  have e := shift hp x j
  rw [hj, neg_one_mul] at e
  have u : S 22696 a x + S 22696 a (-x) = 22696 * 22697 := by
    unfold S
    rw [← sum_add_distrib]
    calc
      _ = ∑ _i ∈ range 22696, 22697 := by
        apply sum_congr rfl
        intro i _
        let : NeZero (a^i*x) := ⟨mul_ne_zero (pow_ne_zero _ ha) hx⟩
        rw [mul_neg, ZMod.val_neg_of_ne_zero, Nat.add_sub_of_le (ZMod.val_lt _).le]
      _ = _ := by rw [sum_const, card_range, smul_eq_mul]
  omega

lemma step (x y : F) :
    (y-x).val + x.val = y.val + 22697 * (if y.val < x.val then 1 else 0) := by
  split
  · rename_i h
    let : NeZero (x-y) := ⟨sub_ne_zero.mpr (by intro e; rw [e] at h; omega)⟩
    have l := x.val_lt
    rw [← neg_sub, ZMod.val_neg_of_ne_zero, ZMod.val_sub h.le]
    omega
  · rename_i h
    rw [ZMod.val_sub (le_of_not_gt h)]
    omega

lemma score (k : ℕ) (ha : (k : F) ≠ 0) :
    S 22696 k ((k - 1 : F) * k) = 22697 * descCount 22697 k := by
  let f := fun i : ℕ => ((k : F)^(i+1)).val
  have e : ∑ i ∈ range 22696, f (i+1) = ∑ i ∈ range 22696, f i := by
    have u := sum_range_succ' f 22696
    rw [sum_range_succ] at u
    have b : f 22696 = f 0 := by
      unfold f
      rw [pow_succ, show (k : F)^22696 = 1 from ZMod.pow_card_sub_one_eq_one ha, one_mul, pow_one]
    rw [b] at u
    exact (Nat.add_right_cancel u).symm
  refine Nat.add_right_cancel (show _ + (∑ i ∈ range 22696, f i) = _ + (∑ i ∈ range 22696, f i) from ?_)
  unfold S descCount
  change _ = 22697 * (∑ i ∈ range 22696, _) + _
  rw [Nat.add_comm (22697 * _)]
  nth_rw 2 [← e]
  rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have u := step ((k : F)^(i+1)) ((k : F)^(i+2))
  rw [show (k : F)^i * ((k - 1 : F)*k) = (k : F)^(i+2) - (k : F)^(i+1) by ring]
  unfold f
  simpa only [← Nat.cast_pow, ZMod.val_natCast] using u

lemma repeatS (m : ℕ) : S (2837*m) 2 1 = m * 33137620 := by
  induction m with
  | zero => simp [S]
  | succ m ih =>
    rw [Nat.mul_succ, Nat.succ_mul m 33137620, ← ih]
    unfold S
    rw [sum_range_add]
    simp only [pow_add, pow_mul, two, one_pow, one_mul]
    exact congrArg (_ + ·) ((run_eq 2837 1).trans value)

lemma best : 22697 * descCount 22697 2 = 265100960 := by
  rw [← score 2 (by decide)]
  rw [show ((↑(2 : ℕ) - 1 : F) * ↑(2 : ℕ)) = 2^1 * 1 by decide, Nat.cast_ofNat]
  rw [shift (show (2 : F)^22696 = 1 from ZMod.pow_card_sub_one_eq_one (by decide))]
  exact repeatS 8

lemma oneScore : descCount 22697 1 = 0 := by
  simp [descCount]

lemma maximumScore (k : ℕ) (hk : 0 < k) (hl : k < 22697) :
    descCount 22697 k ≤ descCount 22697 2 := by
  have hv : (k : F).val = k := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hl]
  have ha : (k : F) ≠ 0 := by
    intro e
    rw [e, ZMod.val_zero] at hv
    omega
  by_cases h : (k : F) = 1
  · rw [h, ZMod.val_one] at hv
    rw [← hv, oneScore]
    exact Nat.zero_le _
  have hx := mul_ne_zero (sub_ne_zero.mpr h) ha
  have b : S 22696 k ((k - 1 : F)*k) ≤ 265100960 := by
    by_cases hp : (k : F)^2837 = 1
    · exact oddBound _ _ ha hx hp h
    · exact evenBound _ _ ha hx hp
  rw [score k ha] at b
  have := best
  omega

lemma winner : A089587 22697 = 2 := by
  let s := {k : ℕ | 0 < k ∧ k < 22697 ∧ ∀ j : ℕ, 0 < j → j < 22697 →
    descCount 22697 j ≤ descCount 22697 k}
  have hm : 2 ∈ s := ⟨by decide, by decide, maximumScore⟩
  change sInf s = 2
  have h := Nat.sInf_le hm
  obtain ⟨hp, _, hu⟩ := Nat.sInf_mem (show s.Nonempty from ⟨2, hm⟩)
  by_contra hn
  have e : sInf s = 1 := by omega
  specialize hu 2 (by decide) (by decide)
  rw [e, oneScore] at hu
  have := best
  omega

end Counter

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a089588_c2.main) := by
  intro h
  obtain ⟨j, hj⟩ := h 22697 (by decide) Counter.winner
  by_cases l : 2^j ≤ 14
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) l
    omega
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 15 ≤ 2^j by omega)
    omega
