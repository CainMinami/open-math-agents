import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H3_R2_H2_R1_H2_R1_H2_R1

/-!
# The small case u <= 1200

With `d + p * a^2 = 2^t` and `u = p * a * z`, the equality `u^2 + d^p = 2^(p*t)`
reads `u^2 = (d + p*a^2)^p - d^p`.  Since `(d + x)^p >= d^p + x^p` and `p >= 17`,
`a >= 1`, we get `u^2 >= (p*a^2)^p >= 17^17 > 1200^2`, contradicting `u <= 1200`.
-/

private lemma add_pow_ge (d x p : ℕ) (hp : 1 ≤ p) : d ^ p + x ^ p ≤ (d + x) ^ p := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have h1 : d ^ q ≤ (d + x) ^ q := Nat.pow_le_pow_left (Nat.le_add_right d x) q
  have h2 : x ^ q ≤ (d + x) ^ q := Nat.pow_le_pow_left (Nat.le_add_left x d) q
  calc d ^ (q + 1) + x ^ (q + 1) = d ^ q * d + x ^ q * x := by rw [pow_succ, pow_succ]
    _ ≤ (d + x) ^ q * d + (d + x) ^ q * x :=
        add_le_add (Nat.mul_le_mul_right d h1) (Nat.mul_le_mul_right x h2)
    _ = (d + x) ^ q * (d + x) := by rw [mul_add]
    _ = (d + x) ^ (q + 1) := by rw [pow_succ]

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H3_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro u d p t a z hlo hhi _ _ _ _ _ hp17 _ _ _ hapos _ _ _ _ _ hsum _ _ _ _ _ _ _ _ _ _
    heq
  have h1 : (2 ^ t) ^ p = 2 ^ (p * t) := by
    rw [← pow_mul, mul_comm]
  have h2 : u ^ 2 + d ^ p = (d + p * a ^ 2) ^ p := by
    rw [heq, ← h1, hsum]
  have hadd := add_pow_ge d (p * a ^ 2) p (by omega)
  have hsq : (p * a ^ 2) ^ p ≤ u ^ 2 := by omega
  have hx : 17 ^ 17 ≤ (p * a ^ 2) ^ p := by
    have hpp : 17 ^ 17 ≤ p ^ p := by
      have ha : 17 ^ 17 ≤ 17 ^ p := Nat.pow_le_pow_right (by decide : 0 < 17) hp17
      have hb : 17 ^ p ≤ p ^ p := Nat.pow_le_pow_left hp17 p
      exact ha.trans hb
    have ha1 : 1 ≤ a ^ (2 * p) := Nat.one_le_pow _ _ hapos
    calc 17 ^ 17 ≤ p ^ p := hpp
      _ = p ^ p * 1 := (mul_one _).symm
      _ ≤ p ^ p * a ^ (2 * p) := Nat.mul_le_mul_left _ ha1
      _ = (p * a ^ 2) ^ p := by rw [mul_pow, ← pow_mul]
  have hu2 : 17 ^ 17 ≤ u ^ 2 := hx.trans hsq
  have hle : u ^ 2 ≤ 1200 ^ 2 := Nat.pow_le_pow_left hhi 2
  have hbig : (17 : ℕ) ^ 17 = 827240261886336764177 := by norm_num
  have hsmall : (1200 : ℕ) ^ 2 = 1440000 := by norm_num
  rw [hbig] at hu2
  rw [hsmall] at hle
  omega
