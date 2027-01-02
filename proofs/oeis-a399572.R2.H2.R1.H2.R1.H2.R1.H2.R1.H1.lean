import OMAReductions.R_oeis_a399572_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Source: OEIS A399572. Uses norm_one_orbit from OMA.R_oeis_a399572_R2.

namespace OMA.PadovanRange1200

open OMA.S_oeis_a399572 OMA.R_oeis_a399572_R2

private def P : ℕ → ℕ × ℕ × ℕ
  | 0 => (1, 0, 0)
  | i + 1 =>
    let (x, y, z) := P i
    (y, z, x + y)

private theorem coeff (n : ℕ) : P n = (padovan n, padovan (n + 1), padovan (n + 2)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [P, ih]
    change (_, _, padovan n + padovan (n + 1)) = (_, _, padovan (n + 1) + padovan n)
    rw [Nat.add_comm (padovan n) (padovan (n + 1))]

private theorem above1200 (n : ℕ) (hn : 32 ≤ n) : 1200 < padovan n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  suffices ∀ i, 1200 < padovan (32 + i) ∧ 1200 < padovan (32 + i + 1) ∧ 1200 < padovan (32 + i + 2) from
    (this m).1
  intro i
  induction i with
  | zero =>
    have h : P 32 = (1432, 1897, 2513) := by decide +kernel
    rw [coeff, Prod.mk.injEq, Prod.mk.injEq] at h
    simp [h.1, h.2.1, h.2.2]
  | succ i ih =>
    refine ⟨ih.2.1, ih.2.2, ?_⟩
    change 1200 < padovan (32 + i + 1) + padovan (32 + i)
    omega

end OMA.PadovanRange1200

open OMA.S_oeis_a399572 OMA.R_oeis_a399572_R2 OMA.PadovanRange1200 in
theorem OMA.solution : OMA.R_oeis_a399572_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a b c k ha hu _ _ _ _ _ _ hr h hk
  obtain ⟨n, rfl, rfl, rfl⟩ := norm_one_orbit a b c h
  have hn : n < 32 := by by_contra! H; exact (above1200 n H).not_ge hu
  have f : ∀ i : Fin 32, 600 < (P i.val).1 →
      ((P i.val).1 % 3, (P i.val).2.2 % 3, (P i.val).2.1 % 3) ∈
        ({(0, 0, 1), (1, 1, 1), (1, 1, 2), (1, 2, 1), (1, 2, 2), (2, 0, 2)} : Finset (ℕ × ℕ × ℕ)) →
      i.val = 31 := by decide +kernel
  have e := f ⟨n, hn⟩
  simp only [coeff] at e
  have hn' : n = 31 := e ha hr
  subst hn'
  have h31 : P 31 = (1081, 1432, 1897) := by decide +kernel
  rw [coeff, Prod.mk.injEq, Prod.mk.injEq] at h31
  rw [h31.1, h31.2.1, h31.2.2] at hk
  exfalso
  by_cases hkle : k ≤ 4181
  · nlinarith
  · nlinarith
