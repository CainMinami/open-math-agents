import OMAStatements.S_oeis_a271591

/-!
Proof of the run-length statement for A271591 (second most significant bit of tribonacci numbers).

Outline: for n ≥ 9 the ratio T(n+1)/T(n) lies in [1.838, 1.841] (induction on the recurrence).
If 2 * 2^k ≤ T(n) < 3 * 2^k then a(n) = 0 and if 3 * 2^k ≤ T(n) < 4 * 2^k then a(n) = 1.
At a run start i ≥ 10 take P = 2^k with 2P ≤ T(i-1) < 4P and propagate the brackets of
T(i), ..., T(i+5) in units of P with the ratio bounds. The run starts 6 and 9 are computed.
-/

namespace A271591P

open OMA.S_oeis_a271591

theorem T_rec (n : ℕ) : T (n + 3) = T (n + 2) + T (n + 1) + T n := by
  rw [T]

theorem ratio : ∀ n : ℕ, 9 ≤ n →
    (1838 * T n ≤ 1000 * T (n + 1) ∧ 1000 * T (n + 1) ≤ 1841 * T n) ∧
    (1838 * T (n + 1) ≤ 1000 * T (n + 2) ∧ 1000 * T (n + 2) ≤ 1841 * T (n + 1)) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h := T_rec n
    have h' := T_rec (n + 1)
    simp only [Nat.add_assoc, Nat.reduceAdd] at h h' ih ⊢
    refine ⟨ih.2, ?_, ?_⟩ <;> omega

theorem T_ge : ∀ n : ℕ, 1 ≤ T (n + 2) ∧ 1 ≤ T (n + 3) ∧ 2 ≤ T (n + 4) := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    have h := T_rec (n + 2)
    simp only [Nat.add_assoc, Nat.reduceAdd] at h ih ⊢
    refine ⟨ih.2.1, ?_, ?_⟩ <;> omega

theorem a_eq (k n d : ℕ) (h1 : d * 2 ^ k ≤ T n) (h2 : T n < (d + 1) * 2 ^ k)
    (hd : 2 ≤ d ∧ d ≤ 3 := by omega) : a n = d - 2 := by
  rw [a, Nat.log_eq_of_pow_le_of_lt_pow (by rw [pow_succ]; nlinarith) (by rw [pow_succ, pow_succ]; nlinarith),
    Nat.add_sub_cancel, Nat.div_eq_of_lt_le h1 h2]
  omega

theorem a_lt (n : ℕ) : a n < 2 := Nat.mod_lt _ (by norm_num)

theorem bracket (x : ℕ) (hx : 2 ≤ x) : ∃ k : ℕ, 2 * 2 ^ k ≤ x ∧ x < 4 * 2 ^ k := by
  have h1 : 0 < Nat.log 2 x := Nat.log_pos (by norm_num) hx
  obtain ⟨l, hl⟩ : ∃ l, Nat.log 2 x = l + 1 := ⟨Nat.log 2 x - 1, by omega⟩
  have h2 : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 (by omega)
  have h3 : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
  rw [hl] at h2 h3
  rw [pow_succ] at h2
  rw [pow_succ, pow_succ] at h3
  exact ⟨l, by omega, by omega⟩

end A271591P

open OMA.S_oeis_a271591 A271591P in
set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a271591.main := by
  refine ⟨by decide,by decide,by decide,fun i hi hne => ?_⟩
  by_cases h : i<10
  · interval_cases i
    · exact ⟨3,by decide⟩
    · exact (hne (by decide)).elim
    · exact (hne (by decide)).elim
    · exact ⟨4,by decide⟩
  obtain ⟨m,rfl⟩ : ∃ m,i=m+1 := ⟨i-1,by omega⟩
  have hm : 9 ≤ m := by omega
  rw [Nat.add_sub_cancel] at hne
  obtain ⟨r0,r1⟩ := ratio m hm
  obtain ⟨r2,r3⟩ := ratio (m+2) (by omega)
  obtain ⟨r4,r5⟩ := ratio (m+4) (by omega)
  have hT : 2 ≤ T m := by
    simpa [Nat.sub_add_cancel (show 4 ≤ m by omega)] using (T_ge (m-4)).2.2
  obtain ⟨k, hk1, hk2⟩ := bracket (T m) hT
  have e1 : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by ring
  have e2 : (2 : ℕ) ^ (k + 2) = 4 * 2 ^ k := by ring
  have e3 : (2 : ℕ) ^ (k + 3) = 8 * 2 ^ k := by ring
  have e4 : (2 : ℕ) ^ (k + 4) = 16 * 2 ^ k := by ring
  have e5 : (2 : ℕ) ^ (k + 5) = 32 * 2 ^ k := by ring
  have z := fun j n => a_eq (k + j) n 2
  have o := fun j n => a_eq (k + j) n 3
  simp only [Nat.add_assoc, Nat.reduceAdd] at r2 r3 r4 r5
  have l0 := a_lt m
  have l1 := a_lt (m + 1)
  rcases lt_or_ge (T m) (3 * 2 ^ k) with h | h
  case' inl => -- a m = 0, a run of ones starts at m + 1
    have am := a_eq k m 2 hk1 h
    have a1 : a (m + 1) = 1 := by omega
    have b1 : T (m + 1) < 4 * 2 ^ k := by
      by_contra hc
      have := z 1 (m + 1) (by omega) (by omega)
      omega
    have a2 : a (m + 2) = 1 := o 1 (m + 2) (by omega) (by omega)
    have a3 : a (m + 3) = 1 := o 2 (m + 3) (by omega) (by omega)
    rcases lt_or_ge (T (m + 4)) (24 * 2 ^ k) with h4 | h4
    case' inl =>
      have a4 : a (m + 4) = 0 := z 3 (m + 4) (by omega) (by omega)
      refine ⟨3,?_,?_,?_⟩
    case' inr =>
      have a4 : a (m + 4) = 1 := o 3 (m + 4) (by omega) (by omega)
      have a5 : a (m + 5) = 0 := z 4 (m + 5) (by omega) (by omega)
      refine ⟨4,?_,?_,?_⟩
  case' inr => -- a m = 1, a run of zeros starts at m + 1
    have am := a_eq k m 3 h hk2
    have a1 : a (m + 1) = 0 := by omega
    have b1 : T (m + 1) < 6 * 2 ^ k := by
      by_contra hc
      have := o 1 (m + 1) (by omega) (by omega)
      omega
    have a2 : a (m + 2) = 0 := z 2 (m + 2) (by omega) (by omega)
    have a3 : a (m + 3) = 0 := z 3 (m + 3) (by omega) (by omega)
    have a4 : a (m + 4) = 0 := z 4 (m + 4) (by omega) (by omega)
    rcases lt_or_ge (T (m + 5)) (64 * 2 ^ k) with h5 | h5
    case' inl =>
      have a5 : a (m + 5) = 1 := o 4 (m + 5) (by omega) (by omega)
      refine ⟨4,?_,?_,?_⟩
    case' inr =>
      have a5 : a (m + 5) = 0 := z 5 (m + 5) (by omega) (by omega)
      have a6 : a (m + 6) = 1 := o 5 (m + 6) (by omega) (by omega)
      refine ⟨5,?_,?_,?_⟩

  all_goals
    try intro j hj; interval_cases j
    all_goals simp [Nat.add_assoc] <;> omega
