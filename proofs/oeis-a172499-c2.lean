import OMAStatements.S_oeis_a172499_c2

namespace OMA.S_oeis_a172499_c2

/-- 首位是 1，故整块严格小于同长度的全 9 数。 -/
private theorem block_bound (n : ℕ) (hn : 1 ≤ n) : block n + 1 < scale n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      norm_num [block, scale, width, Nat.digits_of_lt 10 1 (by decide) (by decide)]
    have hd : n + 1 < 10 ^ (Nat.digits 10 (n + 1)).length :=
      Nat.lt_base_pow_length_digits (by decide)
    have hs : scale (n + 1) = scale n * 10 ^ (Nat.digits 10 (n + 1)).length := by
      rw [scale, width, pow_add, scale]
    rw [hs, block]
    have hmul := Nat.mul_lt_mul_of_pos_right (ih (by omega))
      (show 0 < 10 ^ (Nat.digits 10 (n + 1)).length by omega)
    rw [add_mul, one_mul] at hmul
    omega

/-- 每追加一块，乘上 D 后的截断值与精确值之间仍相差同一个块。 -/
private theorem truncation_eq (n m D : ℕ) (hs : scale n = D + 1) (k : ℕ) :
    (m * D + block n) * scale n ^ k = truncation n m k * D + block n := by
  induction k with
  | zero => simp [truncation]
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ih, truncation, hs]
    ring

private theorem construct (n m D : ℕ) (hs : scale n = D + 1) (hc : block n < D) :
    let g := Nat.gcd (block n) D
    Represents n m ((m * D + block n) / g) (D / g) := by
  let A := m * D + block n
  let g := Nat.gcd (block n) D
  have hD : 0 < D := by omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hD
  have he : Nat.gcd A D = g := Nat.gcd_mul_right_add_left D (block n) m
  have ha : A / g * g = A := Nat.div_mul_cancel (he ▸ Nat.gcd_dvd_left A D)
  have hb : D / g * g = D := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  change Represents n m (A / g) (D / g)
  refine ⟨Nat.div_pos (Nat.le_of_dvd hD (Nat.gcd_dvd_right _ _)) hg, ?_, ?_⟩
  · rw [← he]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hD)
  intro k
  have h : A / g * scale n ^ k * g = truncation n m k * (D / g) * g + block n := by
    rw [mul_right_comm (A / g), ha, mul_assoc (truncation n m k), hb]
    exact truncation_eq n m D hs k
  apply Nat.div_eq_of_lt_le
  · apply Nat.le_of_mul_le_mul_right _ hg
    rw [h]
    exact Nat.le_add_right _ _
  · apply Nat.lt_of_mul_lt_mul_right (a := g)
    rw [h, add_mul, one_mul, add_mul, hb]
    exact Nat.add_lt_add_left hc _

/-- 取足够多的块使放大倍数超过两分母之积，截断误差便小于最小可能间距。 -/
private theorem cross_le {n m a b c d : ℕ} (hs : 1 < scale n)
    (x : Represents n m a b) (y : Represents n m c d) : a * d ≤ c * b := by
  let k := b * d
  have hpow : b * d < scale n ^ k := Nat.lt_pow_self hs
  have hu : a * scale n ^ k < (truncation n m k + 1) * b := by
    rw [← Nat.div_lt_iff_lt_mul x.1, x.2.2 k]
    omega
  have hl : truncation n m k * d ≤ c * scale n ^ k := by
    rw [← Nat.le_div_iff_mul_le y.1, y.2.2 k]
  by_contra! hbad
  have gap := Nat.mul_le_mul_right (scale n ^ k) (show c * b + 1 ≤ a * d from hbad)
  nlinarith only [gap, hpow, Nat.mul_lt_mul_of_pos_right hu y.1, Nat.mul_le_mul_right b hl]

private theorem unique_pair {n m a b c d : ℕ} (hs : 1 < scale n)
    (x : Represents n m a b) (y : Represents n m c d) : a = c ∧ b = d := by
  have h := le_antisymm (cross_le hs x y) (cross_le hs y x)
  have hbd : b = d := by
    apply Nat.dvd_antisymm
    · apply x.2.1.symm.dvd_of_dvd_mul_left
      rw [h]
      exact dvd_mul_left _ _
    · apply y.2.1.symm.dvd_of_dvd_mul_left
      rw [← h]
      exact dvd_mul_left _ _
  subst d
  exact ⟨Nat.mul_right_cancel x.1 h, rfl⟩

private theorem characterize (n m : ℕ) (hn : 1 ≤ n) :
    let D := scale n - 1
    let g := Nat.gcd (block n) D
    ∀ a b : ℕ, Represents n m a b ↔ a = (m * D + block n) / g ∧ b = D / g := by
  have hc := block_bound n hn
  have hx := construct n m (scale n - 1) (by omega) (by omega)
  intro D g a b
  constructor
  · intro h
    exact unique_pair (by omega) h hx
  · rintro ⟨rfl, rfl⟩
    exact hx

end OMA.S_oeis_a172499_c2

open OMA.S_oeis_a172499_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a172499_c2.main := by
  intro n hn
  exact ⟨characterize n n hn, by simpa only [zero_mul, zero_add] using characterize n 0 hn⟩
