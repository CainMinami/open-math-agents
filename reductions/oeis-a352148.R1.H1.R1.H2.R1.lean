import OMAReductions.R_oeis_a352148_R1_H1_R1
import Mathlib

/-!
# Recovering the quotient in shifted even triangular numbers

Source: https://oeis.org/A352148
We use the two decimal blocks of @MBimrose and adapt the leading
square root argument of A352148.leading_mask in oeis-a352148.R1.H2.R1.

Write Q = 10^k and u = a + Q*b with a < Q. The upper block is
Y = b + 2*u^2. Its leading part c = Y / Q^2 determines b exactly,
as b = sqrt (c/2). If a and Y use only zero and the units digit d of u,
at least one of the last four digits of b lies outside that pair.
Three places alone do not suffice for this local test. For instance
u = 8 and b = 880 give b + 2*u^2 = 1008.

Thus the remaining search takes two decimal masks a and c as inputs.
We only have to test the middle block of Y against the allowed digits.
-/

namespace OMA.R_oeis_a352148_R1_H1_R1_H2_R1

/-- The leading block recovers the quotient, whose suffix cannot be a mask. -/
def H1 : Prop :=
  ∀ u k : ℕ, 1 ≤ k → (2 * u) % 10 ≠ 0 →
    let b := u / 10 ^ k
    let y := b + 2 * u ^ 2
    (∀ z ∈ Nat.digits 10 (u % 10 ^ k), z = 0 ∨ z = u % 10) →
    (∀ z ∈ Nat.digits 10 y, z = 0 ∨ z = u % 10) →
    b = Nat.sqrt (y / 10 ^ (k * 2) / 2) ∧
    ¬ (∀ z ∈ Nat.digits 10 (b % 10000), z = 0 ∨ z = u % 10)

/-- Test the middle block for the remaining pairs of masks. -/
def H2 : Prop :=
  ∀ k d a c : ℕ, 1 ≤ k → 0 < d → d < 10 → d ≠ 5 →
    a < 10 ^ k → a % 10 = d →
    (∀ z ∈ Nat.digits 10 a, z = 0 ∨ z = d) →
    (∀ z ∈ Nat.digits 10 c, z = 0 ∨ z = d) →
    let b := Nat.sqrt (c / 2)
    let u := a + 10 ^ k * b
    1095 < 2 * u * 10 ^ k →
    (¬ ∀ z ∈ Nat.digits 10 (b % 10000), z = 0 ∨ z = d) →
    (b + 2 * u ^ 2) / 10 ^ (k * 2) = c →
    ¬ ∀ z ∈ Nat.digits 10 ((b + 2 * u ^ 2) % 10 ^ (k * 2)), z = 0 ∨ z = d

theorem main : H1 → H2 → OMA.R_oeis_a352148_R1_H1_R1.H2 := by
  rintro recover test u k hk _ large hunit ⟨ha,hy⟩
  have hrem : u % 10 ^ k % 10 = u % 10 := Nat.mod_mod_of_dvd u (dvd_pow_self 10 (by omega))
  let y := u / 10 ^ k + 2 * u ^ 2
  have split : (∀ z ∈ Nat.digits 10 (y % 10 ^ (k * 2)), z = 0 ∨ z = u % 10) ∧
      (∀ z ∈ Nat.digits 10 (y / 10 ^ (k * 2)), z = 0 ∨ z = u % 10) := by
    apply (A352148.allowed_blocks (k * 2) (Nat.mod_lt _ (by positivity))).mp
    rw [Nat.mod_add_div]
    exact hy
  obtain ⟨hb,hbad⟩ := recover u k hk hunit ha hy
  have t := test k (u % 10) (u % 10 ^ k) (y / 10 ^ (k * 2)) hk
    (by omega) (by omega) (by omega) (Nat.mod_lt _ (by positivity)) hrem ha split.2
  dsimp only at t
  change u / 10 ^ k = Nat.sqrt (y / 10 ^ (k * 2) / 2) at hb
  rw [← hb, Nat.mod_add_div] at t
  exact t large hbad rfl split.1

end OMA.R_oeis_a352148_R1_H1_R1_H2_R1
