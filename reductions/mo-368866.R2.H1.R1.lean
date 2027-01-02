import OMAReductions.R_mo_368866_R2

/-!
For z >= 22, 72 | z! forces x = +-1 (mod 9) and splits mod 8 into (Odd x, y = 7 mod 8) vs (4 | x, 2 | y).
-/

namespace OMA.R_mo_368866_R2_H1_R1

private lemma mod_nine_x {x y : ℕ} (hy : y % 3 = 2) (h9 : 9 ∣ x ^ 2 + y ^ 3) :
    x % 9 = 1 ∨ x % 9 = 8 := by
  have hmod : (x ^ 2 + y ^ 3) % 9 = 0 := Nat.mod_eq_zero_of_dvd h9
  have h1 : (x ^ 2 + y ^ 3) % 9 = ((x % 9) ^ 2 + (y % 9) ^ 3) % 9 := by
    simp [Nat.add_mod, Nat.pow_mod]
  rw [h1] at hmod
  have hx9 : x % 9 < 9 := Nat.mod_lt _ (by omega)
  have hy9 : y % 9 < 9 := Nat.mod_lt _ (by omega)
  have hy3 : (y % 9) % 3 = 2 := by omega
  interval_cases hxa : x % 9 <;> interval_cases hya : y % 9 <;> omega

private lemma mod_eight_xy {x y : ℕ} (h8 : 8 ∣ x ^ 2 + y ^ 3) :
    (Odd x ∧ y % 8 = 7) ∨ (4 ∣ x ∧ 2 ∣ y) := by
  have hmod : (x ^ 2 + y ^ 3) % 8 = 0 := Nat.mod_eq_zero_of_dvd h8
  have h1 : (x ^ 2 + y ^ 3) % 8 = ((x % 8) ^ 2 + (y % 8) ^ 3) % 8 := by
    simp [Nat.add_mod, Nat.pow_mod]
  rw [h1] at hmod
  have hx8 : x % 8 < 8 := Nat.mod_lt _ (by omega)
  have hy8 : y % 8 < 8 := Nat.mod_lt _ (by omega)
  interval_cases hxa : x % 8 <;> interval_cases hya : y % 8 <;>
    first
    | (left; exact ⟨by rw [Nat.odd_iff]; omega, by omega⟩)
    | (right; exact ⟨Nat.dvd_of_mod_eq_zero (by omega), Nat.dvd_of_mod_eq_zero (by omega)⟩)
    | omega

/-- Odd case for z >= 22: x = +-1 (mod 9), Odd x, y = 7 (mod 8) and y = 2 (mod 3). -/
def H1 : Prop :=
  ∀ x y z : ℕ, 22 ≤ z → Odd x → (x % 9 = 1 ∨ x % 9 = 8) → y % 3 = 2 → y % 8 = 7 →
    x ^ 2 + y ^ 3 = z.factorial → False

/-- Even case for z >= 22: 4 | x, 2 | y, x = +-1 (mod 9), y = 2 (mod 3). -/
def H2 : Prop :=
  ∀ x y z : ℕ, 22 ≤ z → 4 ∣ x → 2 ∣ y → (x % 9 = 1 ∨ x % 9 = 8) → y % 3 = 2 →
    x ^ 2 + y ^ 3 = z.factorial → False

theorem main : H1 → H2 → OMA.R_mo_368866_R2.H1 := by
  intro h1 h2 x y z _ hy heq
  by_contra hz
  have hz22 : 22 ≤ z := by omega
  have hfac : (6 : ℕ).factorial ∣ z.factorial := Nat.factorial_dvd_factorial (by omega)
  have h72 : 72 ∣ z.factorial := dvd_trans (by decide : 72 ∣ (6 : ℕ).factorial) hfac
  have h9 : 9 ∣ x ^ 2 + y ^ 3 := heq ▸ dvd_trans (by decide : 9 ∣ 72) h72
  have h8 : 8 ∣ x ^ 2 + y ^ 3 := heq ▸ dvd_trans (by decide : 8 ∣ 72) h72
  have hx9 := mod_nine_x hy h9
  rcases mod_eight_xy h8 with ⟨hodd, hy8⟩ | ⟨hx4, hy2⟩
  · exact h1 x y z hz22 hodd hx9 hy hy8 heq
  · exact h2 x y z hz22 hx4 hy2 hx9 hy heq

end OMA.R_mo_368866_R2_H1_R1
