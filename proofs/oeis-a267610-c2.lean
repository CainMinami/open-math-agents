import OMAStatements.S_oeis_a267610_c2
open OMA.S_oeis_a267610_c2 Finset

namespace Rule182
def f (l c r : Bool) := (182 : ℕ).testBit (4*l.toNat + 2*c.toNat + r.toNat)

lemma outside (t : ℕ) (i : ℤ) (h : i < -(t : ℤ) ∨ t < i) : cell t i = false := by
  induction t generalizing i with
  | zero => simp [cell, show i ≠ 0 by omega]
  | succ t ih =>
    simp only [cell]
    rw [ih (i-1) (by omega), ih i (by omega), ih (i+1) (by omega)]
    decide

lemma row (t : ℕ) :
    (∀ k : ℕ, k ≤ t → cell t (2*(k : ℤ)-t) = true) ∧
    (∀ k : ℕ, k ≤ t+1 →
      (cell t (2*(k : ℤ)-1-t)).toNat + (t+1).choose k % 2 = 1) := by
  induction t with
  | zero =>
    constructor <;> intro k hk <;> interval_cases k <;> decide
  | succ t ih =>
    constructor
    · intro k hk
      rw [cell]
      change f _ _ _ = true
      by_cases h : k = 0
      · subst k
        rw [outside t _ (by omega), outside t _ (by omega)]
        convert (show f false false (cell t (2*↑(0 : ℕ)-t)) = true by
          rw [ih.1 0 (by omega)]; decide) using 2 <;> congr 1 <;> omega
      by_cases e : k = t+1
      · have L := ih.1 t le_rfl
        rw [show 2*(k : ℤ)-↑(t+1 : ℕ)-1 = 2*(t : ℤ)-t by omega, L,
          outside t _ (by omega), outside t _ (by omega)]
        decide
      rw [show 2*(k : ℤ)-↑(t+1 : ℕ)-1 = 2*((k-1 : ℕ) : ℤ)-t by omega,
          show 2*(k : ℤ)-↑(t+1 : ℕ)+1 = 2*(k : ℤ)-t by omega,
          ih.1 (k-1) (by omega), ih.1 k (by omega)]
      exact (show ∀ b, f true b true = true by decide) _
    · intro k hk
      by_cases h : k = 0
      · subst k
        rw [outside (t+1) _ (by omega), Nat.choose_zero_right]
        decide
      by_cases e : k = t+2
      · subst k
        rw [outside (t+1) _ (by omega), Nat.choose_self]
        decide
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
      have L := ih.2 j (by omega)
      have R := ih.2 (j+1) (by omega)
      rw [cell, Nat.choose_succ_succ]
      change (f _ _ _).toNat + _ = _
      rw [show 2*(↑(j+1 : ℕ) : ℤ)-1-↑(t+1 : ℕ)-1 = 2*(j : ℤ)-1-t by omega,
          show 2*(↑(j+1 : ℕ) : ℤ)-1-↑(t+1 : ℕ)+1 = 2*(↑(j+1 : ℕ) : ℤ)-1-t by omega,
          show 2*(↑(j+1 : ℕ) : ℤ)-1-↑(t+1 : ℕ) = 2*(j : ℤ)-t by omega,
          ih.1 j (by omega)]
      have rule : ∀ l r, (f l true r).toNat + (l.toNat+r.toNat)%2 = 1 := by decide
      have q := rule (cell t (2*(j : ℤ)-1-t)) (cell t (2*(↑(j+1 : ℕ) : ℤ)-1-t))
      simp only [Nat.succ_eq_add_one] at *
      rw [Nat.add_mod]
      rcases Nat.mod_two_eq_zero_or_one ((t+1).choose j) with h|h <;>
        rcases Nat.mod_two_eq_zero_or_one ((t+1).choose (j+1)) with b|b <;> omega

lemma bits (m k : ℕ) : (contained k m).toNat = m.choose k % 2 := by
  induction m using Nat.strong_induction_on generalizing k with
  | h m ih =>
    rw [contained]
    split
    · subst m
      cases k <;> simp
    · have H := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := m) (k := k)
      unfold Nat.ModEq at H
      rw [H, ← Nat.mod_mul_mod, Nat.mul_mod, ← ih (m/2) (by omega)]
      have a : m % 2 < 2 := by omega
      have b : k % 2 < 2 := by omega
      generalize m % 2 = u at *
      generalize k % 2 = v at *
      interval_cases u <;> interval_cases v <;> cases contained (k/2) (m/2) <;> decide

lemma pairs (g : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ range (2*n), g j = ∑ k ∈ range n, (g (2*k) + g (2*k+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

lemma count (t : ℕ) :
    off t = ∑ j ∈ range t, (t+1).choose (j+1) % 2 := by
  unfold off
  rw [sum_range_succ, pairs]
  simp only [Nat.cast_mul, Nat.cast_ofNat, (row t).1 t le_rfl, if_true, add_zero]
  apply sum_congr rfl
  intro j hj
  have h := (row t).2 (j+1) (by simp at hj; omega)
  rw [show 2*(↑(j+1 : ℕ) : ℤ)-1-t = ↑(2*j+1 : ℕ)-(t : ℤ) by omega] at h
  have e := (row t).1 j (by simp at hj; omega)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h ⊢
  rw [e, if_pos rfl, zero_add]
  split <;> rename_i he <;> simp_all only [Bool.not_eq_true, Bool.toNat_true, Bool.toNat_false] <;> omega

lemma gf (n : ℕ) : a n + (2*n+3) = A006046 (n+2) := by
  have step (t : ℕ) : A006046 (t+2) = A006046 (t+1) + (off t + 2) := by
    unfold A006046
    rw [sum_range_succ, count]
    congr 1
    rw [sum_range_succ', sum_range_succ, Nat.choose_self, Nat.choose_zero_right]
  induction n with
  | zero => rw [step]; simp [a, A006046]; omega
  | succ n ih =>
    rw [step]
    unfold a at *
    rw [sum_range_succ]
    rw [show n+1+1 = n+2 by rfl]
    omega

lemma shift (n : ℕ) : A267700 (n+1) = a n + (n+1) := by
  unfold A267700 a
  simp_rw [bits, count]
  have h (t : ℕ) : (∑ j ∈ range (t+1), (t+1).choose (j+1) % 2) =
      (∑ j ∈ range t, (t+1).choose (j+1) % 2) + 1 := by
    rw [sum_range_succ, Nat.choose_self]
  simp_rw [h]
  simp [sum_add_distrib]

end Rule182

theorem OMA.solution : type_of% @OMA.S_oeis_a267610_c2.main := by
  refine ⟨Rule182.gf, ?_, ?_⟩
  · intro h
    have e := h 2
    have u := Rule182.shift 1
    have v := Rule182.gf 1
    have w := Rule182.gf 2
    have i : A006046 (1+2) = 5 := by decide
    have j : A006046 (2+2) = 9 := by decide
    rw [i] at v
    rw [j] at w
    have one : a 1 = 0 := by omega
    have two : a 2 = 2 := by omega
    rw [one] at u
    rw [two, show A267700 2 = 2 from u] at e
    norm_num at e
  · intro n
    have := Rule182.shift n
    omega
