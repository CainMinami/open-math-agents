import OMAReductions.R_oeis_a399572_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Idea: a solution of the cubic with 600 < a <= 1200 is a Padovan coefficient triple
(p n, p (n+2), p (n+1)) by norm_one_orbit. The bounds on a force n in {29,30,31}, and in
each of these three cases 2*(b^2+2ac+c^2) is a concrete non-pronic number (decide +kernel),
contradicting the pronic hypothesis.
-/

namespace Aux

open OMA.S_oeis_a399572

private def P : ℕ → ℕ × ℕ × ℕ
  | 0 => (1,0,0)
  | i+1 =>
    let (x,y,z) := P i
    (y,z,x+y)

private theorem coeff (n : ℕ) : P n = (padovan n, padovan (n+1), padovan (n+2)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [P, ih]
    change (_,_,padovan n + padovan (n+1)) = (_, _, padovan (n+1) + padovan n)
    rw [Nat.add_comm (padovan n) (padovan (n+1))]

private theorem vals29 : padovan 29 = 616 ∧ padovan 30 = 816 ∧ padovan 31 = 1081 := by
  have h : P 29 = (616, 816, 1081) := by decide +kernel
  rw [coeff] at h
  simp only [Prod.mk.injEq] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

private theorem vals32 : padovan 32 = 1432 ∧ padovan 33 = 1897 ∧ padovan 34 = 2513 := by
  have h : P 32 = (1432, 1897, 2513) := by decide +kernel
  rw [coeff] at h
  simp only [Prod.mk.injEq] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

private theorem low_table : ∀ i : Fin 29, (P i.val).1 ≤ 600 := by decide +kernel

private theorem above32 (n : ℕ) (hn : 32 ≤ n) : 1200 < padovan n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  suffices ∀ i, 1200 < padovan (32+i) ∧ 1200 < padovan (32+i+1) ∧ 1200 < padovan (32+i+2) from
    (this m).1
  intro i
  induction i with
  | zero =>
    simp [vals32.1, vals32.2.1, vals32.2.2]
  | succ i ih =>
    refine ⟨ih.2.1, ih.2.2, ?_⟩
    change 1200 < padovan (32+i+1) + padovan (32+i)
    omega

private theorem key_mod5 (k : ℕ) : (k * (k + 1)) % 5 = ((k % 5) * ((k % 5) + 1)) % 5 := by
  have h1 : (k + 1) % 5 = (k % 5 + 1) % 5 := by rw [Nat.add_mod]
  rw [Nat.mul_mod, h1, Nat.mul_mod_mod]

end Aux

open OMA.S_oeis_a399572 in
theorem OMA.solution :
    OMA.R_oeis_a399572_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a b c k ha hA _ _ _ _ _ _ hr h hk
  obtain ⟨n, rfl, rfl, rfl⟩ := OMA.R_oeis_a399572_R2.norm_one_orbit a b c h
  have hn29 : 29 ≤ n := by
    by_contra hlt
    have h1 : padovan n ≤ 600 := by
      have := Aux.low_table ⟨n, by omega⟩
      rw [Aux.coeff] at this
      exact this
    omega
  have hn31 : n ≤ 31 := by
    by_contra hlt
    have := Aux.above32 n (by omega)
    omega
  obtain ⟨v29a, v30, v31⟩ := Aux.vals29
  obtain ⟨v32, v33, -⟩ := Aux.vals32
  have hn : n = 29 ∨ n = 30 ∨ n = 31 := by omega
  rcases hn with rfl | rfl | rfl
  · simp only [Nat.reduceAdd] at hk
    rw [v29a, v31, v30] at hk
    have e : 2 * (1081 ^ 2 + 2 * 616 * 816 + 816 ^ 2) = 5679458 := by norm_num
    rw [e] at hk
    have hmod : (k * (k + 1)) % 5 = 5679458 % 5 := by rw [← hk]
    rw [Aux.key_mod5] at hmod
    have hnd : ∀ j : Fin 5, (j.val * (j.val + 1)) % 5 ≠ 5679458 % 5 := by decide +kernel
    exact absurd hmod (hnd ⟨k % 5, Nat.mod_lt k (by decide)⟩)
  · simp only [Nat.reduceAdd] at hk
    rw [v30, v32, v31] at hk
    have e : 2 * (1432 ^ 2 + 2 * 816 * 1081 + 1081 ^ 2) = 9966754 := by norm_num
    rw [e] at hk
    have hmod : (k * (k + 1)) % 5 = 9966754 % 5 := by rw [← hk]
    rw [Aux.key_mod5] at hmod
    have hnd : ∀ j : Fin 5, (j.val * (j.val + 1)) % 5 ≠ 9966754 % 5 := by decide +kernel
    exact absurd hmod (hnd ⟨k % 5, Nat.mod_lt k (by decide)⟩)
  · simp only [Nat.reduceAdd] at hk
    rw [v31, v33, v32] at hk
    have e : 2 * (1897 ^ 2 + 2 * 1081 * 1432 + 1432 ^ 2) = 17490434 := by norm_num
    rw [e] at hk
    have hmod : (k * (k + 1)) % 5 = 17490434 % 5 := by rw [← hk]
    rw [Aux.key_mod5] at hmod
    have hnd : ∀ j : Fin 5, (j.val * (j.val + 1)) % 5 ≠ 17490434 % 5 := by decide +kernel
    exact absurd hmod (hnd ⟨k % 5, Nat.mod_lt k (by decide)⟩)
