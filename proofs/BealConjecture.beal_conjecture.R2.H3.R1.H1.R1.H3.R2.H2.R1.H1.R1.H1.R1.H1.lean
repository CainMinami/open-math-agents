import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H3_R2_H2_R1_H1_R1_H1_R1

/-!
Idea: from d + p*a^2 = 2^t and c = p*a^2 >= 17 we get 2^(p*t) = (d + c)^p.
The binomial bound (d+c)^p >= d^p + c^p, together with c^p >= 17^4 > 75^2 >= u^2,
gives u^2 + d^p < 2^(p*t), so the two sides are not equal.
-/

namespace Aux

lemma beal_add_pow_ge (d c p : ℕ) (hp : 1 ≤ p) : d ^ p + c ^ p ≤ (d + c) ^ p := by
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  subst hq
  clear hp
  induction q with
  | zero => simp
  | succ q ih =>
    calc d ^ (q + 1 + 1) + c ^ (q + 1 + 1)
        = d ^ (q + 1) * d + c ^ (q + 1) * c := by ring
      _ ≤ (d ^ (q + 1) + c ^ (q + 1)) * (d + c) := by
          have e : (d ^ (q + 1) + c ^ (q + 1)) * (d + c)
              = d ^ (q + 1) * d + c ^ (q + 1) * c
                + (d ^ (q + 1) * c + c ^ (q + 1) * d) := by ring
          rw [e]
          exact Nat.le_add_right _ _
      _ ≤ (d + c) ^ (q + 1) * (d + c) := Nat.mul_le_mul_right _ ih
      _ = (d + c) ^ (q + 1 + 1) := by ring

end Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H3_R2_H2_R1_H1_R1_H1_R1.H1 := by
  rintro u d p t a z hle _ _ _ _ _ hp _ _ _ ha _ _ _ _ _ heq _ _ _ _ _ _ _ _ _ _
  have h1a : 1 ≤ a := by omega
  have ha2 : 1 ≤ a ^ 2 := by
    calc 1 = 1 * 1 := by norm_num
      _ ≤ a * a := Nat.mul_le_mul h1a h1a
      _ = a ^ 2 := by ring
  have hc17 : 17 ≤ p * a ^ 2 := by
    calc 17 = 17 * 1 := by norm_num
      _ ≤ p * a ^ 2 := Nat.mul_le_mul hp ha2
  have hp1 : 1 ≤ p := by omega
  have h45 : u ^ 2 ≤ (75 : ℕ) ^ 2 := Nat.pow_le_pow_left hle 2
  have h67 : (75 : ℕ) ^ 2 < (17 : ℕ) ^ 4 := by norm_num
  have h89 : (17 : ℕ) ^ 4 ≤ (p * a ^ 2) ^ 4 := Nat.pow_le_pow_left hc17 4
  have h910 : (p * a ^ 2) ^ 4 ≤ (p * a ^ 2) ^ p := by
    refine Nat.pow_le_pow_right ?_ ?_
    · omega
    · omega
  have hup : u ^ 2 < (p * a ^ 2) ^ p :=
    lt_of_le_of_lt h45 (lt_of_lt_of_le h67 (le_trans h89 h910))
  have key : u ^ 2 + d ^ p < d ^ p + (p * a ^ 2) ^ p := by omega
  have h2 : (d + p * a ^ 2) ^ p = 2 ^ (p * t) := by
    rw [heq, ← pow_mul, Nat.mul_comm]
  have hle2 : d ^ p + (p * a ^ 2) ^ p ≤ 2 ^ (p * t) := by
    have h := Aux.beal_add_pow_ge d (p * a ^ 2) p hp1
    rw [h2] at h
    exact h
  exact (lt_of_lt_of_le key hle2).ne
