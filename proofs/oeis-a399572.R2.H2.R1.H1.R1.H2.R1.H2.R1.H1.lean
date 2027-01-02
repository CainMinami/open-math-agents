import OMAReductions.R_oeis_a399572_R2_H2_R1_H1_R1_H2_R1_H2_R1

-- Credit: @huurou
-- Source: https://oeis.org/A399572 (statement formalized by @keiichisince1986-bot)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403438
-- P, coeff and the bound argument are adapted from @PythonProgrammer77.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403433
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e867ed0caef4d11e6d294983f314082ddce446a6/reductions/oeis-a399572.R2.lean
-- norm_one_orbit is due to @icypeppers.

namespace OMA.Padovan1200
open OMA.S_oeis_a399572 OMA.R_oeis_a399572_R2

-- 連続する3項をまとめて計算する。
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

private theorem above (n : ℕ) (hn : 32 ≤ n) : 1200 < padovan n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  suffices ∀ i, 1200 < padovan (32+i) ∧ 1200 < padovan (32+i+1) ∧ 1200 < padovan (32+i+2) from
    (this m).1
  intro i
  induction i with
  | zero =>
    have h : P 32 = (1432,1897,2513) := by decide +kernel
    rw [coeff, Prod.mk.injEq, Prod.mk.injEq] at h
    simp [h.1,h.2.1,h.2.2]
  | succ i ih =>
    refine ⟨ih.2.1,ih.2.2,?_⟩
    change 1200 < padovan (32+i+1) + padovan (32+i)
    omega

end OMA.Padovan1200

open OMA.S_oeis_a399572 OMA.R_oeis_a399572_R2 OMA.Padovan1200 in
theorem OMA.solution : OMA.R_oeis_a399572_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro a b c k ha hu _ _ _ _ _ _ hr h hk
  obtain ⟨n,rfl,rfl,rfl⟩ := norm_one_orbit a b c h
  have hn : n < 32 := by
    by_contra! H
    exact (above n H).not_ge hu
  -- 600を超え、法3の条件を満たすのはn=29の(616,1081,816)だけである。
  have f : ∀ i : Fin 32, 600 < (P i.val).1 →
      ((P i.val).1%3, (P i.val).2.2%3, (P i.val).2.1%3) ∈
        ({(0,1,0),(1,0,0),(1,1,0),(2,1,0)} : Finset (ℕ × ℕ × ℕ)) →
      2 * ((P i.val).2.2 ^ 2 + 2 * (P i.val).1 * (P i.val).2.1 + (P i.val).2.1 ^ 2)
        = 5679458 := by decide +kernel
  have e := f ⟨n,hn⟩
  simp only [coeff] at e
  have hm : k * (k + 1) % 5 = 3 := by
    rw [← hk, e ha hr]
  -- 連続する2数の積を5で割った余りに3は現れない。
  rw [Nat.mul_mod, Nat.add_mod k 1 5] at hm
  have bad : ∀ j : Fin 5, j.val * ((j.val + 1 % 5) % 5) % 5 ≠ 3 := by decide +kernel
  exact (bad ⟨k % 5, by omega⟩ hm).elim
