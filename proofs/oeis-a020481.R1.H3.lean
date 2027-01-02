import OMAReductions.R_oeis_a020481_R1

open Finset

private lemma spacing {a b k n : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hk : 2 ≤ k) (hn : n ≤ a ^ k) : a ^ k + n.sqrt ≤ b ^ k := by
  have hs : n.sqrt ≤ a ^ (k-1) := by
    have h : n.sqrt ^ 2 ≤ (a ^ (k-1)) ^ 2 := by
      rw [← pow_mul]
      exact (Nat.sqrt_le' n).trans (hn.trans (Nat.pow_le_pow_right ha (by omega)))
    by_contra! hlt
    exact (Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)).not_ge h
  calc
    _ ≤ a ^ (k-1) * a + a ^ (k-1) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
      omega
    _ = a ^ (k-1) * (a+1) := by ring
    _ ≤ b ^ (k-1) * b := Nat.mul_le_mul (Nat.pow_le_pow_left hab.le _) hab
    _ = _ := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]

theorem OMA.solution : OMA.R_oeis_a020481_R1.H3 := by
  classical
  intro n
  let S := (Icc 1 n.sqrt).filter fun m => IsPrimePow (2*n-m) ∧ ¬ (2*n-m).Prime
  have repr (m : ↥S) : ∃ a k : ℕ, 2 ≤ a ∧ 2 ≤ k ∧ a^k = 2*n-m.val := by
    obtain ⟨_, hp, hnp⟩ := mem_filter.mp m.property
    obtain ⟨a,k,ha,hk,e⟩ := (isPrimePow_nat_iff _).mp hp
    refine ⟨a,k,ha.two_le,?_,e⟩
    by_contra! h
    rw [show k = 1 by omega, pow_one] at e
    exact hnp (e ▸ ha)
  choose a k h₁ h₂ he using repr
  have bounds (m : ↥S) : 1 ≤ m.val ∧ m.val ≤ n.sqrt :=
    mem_Icc.mp (mem_filter.mp m.property).1
  let f : ↥S → Fin (Nat.log 2 (2*n)) := fun m => ⟨k m - 1, by
    have := Nat.le_log_of_pow_le (by decide : 1 < 2)
      ((Nat.pow_le_pow_left (h₁ m) (k m)).trans ((he m).le.trans (Nat.sub_le _ _)))
    have := h₂ m
    omega⟩
  have small := Nat.sqrt_le_self n
  have aux (i j : ↥S) (h : k i = k j) : a j ≤ a i := by
    by_contra! hlt
    have := bounds i
    have := bounds j
    have hi := he i
    have hj := he j
    rw [← h] at hj
    have := spacing (by have := h₁ i; omega) hlt (h₂ i) (by omega : n ≤ a i ^ k i)
    omega
  have inj : Function.Injective f := by
    intro i j e
    have h : k i = k j := by
      have hh : k i - 1 = k j - 1 := congrArg Fin.val e
      have := h₂ i
      have := h₂ j
      omega
    have hi := he i
    rw [h, le_antisymm (aux j i h.symm) (aux i j h)] at hi
    have := bounds i
    have := bounds j
    have := he j
    exact Subtype.ext (by omega)
  simpa [S] using Fintype.card_le_of_injective f inj

