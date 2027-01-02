import OMAReductions.R_oeis_a260406_R1_H2_R1_H2_R1

-- Binary modular powers follow reductions/oeis-a253176.R2.lean.
-- Credit: @JeremyDevs for that modular-power block.

private def modPower (a n m : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
    (fun b _ t => (if b then a * (t * t) else t * t) % m) n

private theorem cast_modPower (a n m : ℕ) :
    (modPower a n m : ZMod m) = (a : ZMod m) ^ n := by
  induction n using Nat.binaryRec with
  | zero => simp [modPower, ZMod.natCast_mod]
  | bit b n ih =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    change (((if b then a * (modPower a n m * modPower a n m)
      else modPower a n m * modPower a n m) % m : ℕ) : ZMod m) =
      (a : ZMod m) ^ (n.bit b)
    rw [ZMod.natCast_mod]
    cases b
    · simp [Nat.bit, two_mul, pow_add, ih]
    · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]

private theorem modPower_lt (a n m : ℕ) (hm : 0 < m) : modPower a n m < m := by
  induction n using Nat.binaryRec with
  | zero => exact Nat.mod_lt _ hm
  | bit b n _ =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    exact Nat.mod_lt _ hm

private theorem not_dvd_pow {a n M : ℕ} (ha : 0 < a) (hn : 0 < n) (hM : 1 < M)
    (h : modPower a n M ≠ 1) : ¬ M ∣ a ^ n - 1 := by
  intro hdiv
  have hle : 1 ≤ a ^ n := Nat.one_le_pow n a ha
  have hzero : ((a ^ n - 1 : ℕ) : ZMod M) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 hdiv
  rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one] at hzero
  have hpow : (a : ZMod M) ^ n = 1 := sub_eq_zero.mp hzero
  have hmodZ : (modPower a n M : ZMod M) = ((1 : ℕ) : ZMod M) := by
    rw [cast_modPower, hpow]
    exact Nat.cast_one.symm
  have hlt := modPower_lt a n M (by omega)
  have hcong : modPower a n M % M = 1 % M :=
    (ZMod.natCast_eq_natCast_iff _ _ _).1 hmodZ
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hM] at hcong
  exact h hcong

private theorem classified :
    ∀ i < 300,
      let m := 301 + i
      m % 2 = 1 ∨ (∃ e : ℕ, e < 12 ∧ m = 2 ^ e) ∨
        (m ≠ 456 ∧ modPower 2 m (m ^ 2 - 1) ≠ 1) ∨
        (m = 456 ∧ modPower 2 m (m ^ 4 - 1) ≠ 1) := by
  set_option maxHeartbeats 2000000 in
  set_option maxRecDepth 8000 in
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a260406_R1_H2_R1_H2_R1.H1 := by
  intro m hlo hhi heven hpow
  have hle301 : 301 ≤ m := by omega
  have hi : m - 301 < 300 := by omega
  have hm : 301 + (m - 301) = m := Nat.add_sub_of_le hle301
  have hclass := classified (m - 301) hi
  simp only [hm] at hclass
  rcases hclass with hodd | ⟨e, _, he⟩ | ⟨_, hmod⟩ | ⟨_, hmod4⟩
  · rw [Nat.even_iff] at heven
    rw [hodd] at heven
    exact absurd heven (by decide)
  · exact (hpow ⟨e, he⟩).elim
  · intro hboth
    have hM : 1 < m ^ 2 - 1 := by
      have h2 : (2 : ℕ) ≤ m := by omega
      have h4 : 4 ≤ m * m := by
        calc
          4 = 2 * 2 := by decide
          _ ≤ m * m := Nat.mul_le_mul h2 h2
      have : m ^ 2 = m * m := by ring
      omega
    exact not_dvd_pow (a := 2) (n := m) (M := m ^ 2 - 1) (by decide) (by omega) hM hmod hboth.1
  · intro hboth
    have hM : 1 < m ^ 4 - 1 := by
      have h2 : (2 : ℕ) ≤ m := by omega
      have h4 : 4 ≤ m * m := by
        calc
          4 = 2 * 2 := by decide
          _ ≤ m * m := Nat.mul_le_mul h2 h2
      have h16 : 16 ≤ m ^ 4 := by
        calc
          16 = 4 * 4 := by decide
          _ ≤ (m * m) * (m * m) := Nat.mul_le_mul h4 h4
          _ = m ^ 4 := by ring
      omega
    exact not_dvd_pow (a := 2) (n := m) (M := m ^ 4 - 1) (by decide) (by omega) hM hmod4 hboth.2
