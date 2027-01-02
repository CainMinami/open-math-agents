import OMAStatements.S_oeis_a351579

-- Credit: @thatoneguy006
-- Source: https://oeis.org/A351579, the five forms in the comments.
-- See also @Antamansid's desk notes 1814713 and 1814728.
-- With y = 2s+1 the two linear forms combine into 9y²-4.
-- A single sieve up to 2y suffices for all five factors.

namespace OMA.R_oeis_a351579_R1

open OMA.S_oeis_a351579

/-- Extract primality of a medium-sized divisor from a sieve on a product. -/
def H1 : Prop :=
  ∀ B D : ℕ, (∀ q : ℕ, q.Prime → q ≤ B → ¬ q ∣ D) →
    ∀ m : ℕ, B < m → m < (B + 1)^2 → m ∣ D → m.Prime

/-- Two short prime gaps forced by parity and the residue modulo three. -/
def H2 : Prop :=
  ∀ p d : ℕ, 3 < p → p.Prime → (p+d).Prime →
    (d = 2 ∨ (d = 4 ∧ p % 3 = 1)) → IsNextPrime p (p+d)

/-- At any fixed sieve cutoff there are arbitrarily large surviving inputs. -/
def H3 : Prop :=
  ∀ B N : ℕ, ∃ y : ℕ, N < y ∧ Odd y ∧
    ∀ q : ℕ, q.Prime → q ≤ B →
      ¬ q ∣ (3*y^2-4)*(3*y^2-2)*(3*y^2+2)*(9*y^2-4)

/-- The open sieve question is to let the cutoff grow with the input. -/
def H4 : Prop :=
  (∀ B N : ℕ, ∃ y : ℕ, N < y ∧ Odd y ∧
    ∀ q : ℕ, q.Prime → q ≤ B →
      ¬ q ∣ (3*y^2-4)*(3*y^2-2)*(3*y^2+2)*(9*y^2-4)) →
  ∀ N : ℕ, ∃ y : ℕ, N < y ∧ Odd y ∧
    ∀ q : ℕ, q.Prime → q ≤ 2*y →
      ¬ q ∣ (3*y^2-4)*(3*y^2-2)*(3*y^2+2)*(9*y^2-4)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a351579.main := by
  intro extract gap fixed grow
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨y, hy, _, sieve⟩ := grow fixed (N + 3)
  have hsq : 3 * y ≤ y ^ 2 := by nlinarith
  have top : (2*y+1)^2 = 4*y^2+4*y+1 := by ring
  let p := 3*y^2-4
  let u := 3*y-2
  have prod : u*(u+4) = 9*y^2-4 := by
    have hu : u+4 = 3*y+2 := by omega
    rw [hu]
    unfold u
    have h : 2 ≤ 3*y := by omega
    have h' : 4 ≤ 9*y^2 := by omega
    zify [h, h']
    ring
  let D := p*(p+2)*(p+6)*(u*(u+4))
  have test : ∀ q : ℕ, q.Prime → q ≤ 2*y → ¬ q ∣ D := by
    unfold D
    rw [prod, show p+2 = 3*y^2-2 by omega, show p+6 = 3*y^2+2 by omega]
    exact sieve
  have left : p*(p+2)*(p+6) ∣ D := Nat.dvd_mul_right _ _
  have right : u*(u+4) ∣ D := Nat.dvd_mul_left _ _
  have pair : p*(p+2) ∣ D := Nat.dvd_trans (Nat.dvd_mul_right _ _) left
  have prime := extract (2*y) D test
  have hp := prime p (by omega) (by omega) (Nat.dvd_trans (Nat.dvd_mul_right _ _) pair)
  have hq := prime (p+2) (by omega) (by omega) (Nat.dvd_trans (Nat.dvd_mul_left _ _) pair)
  have hr := prime (p+6) (by omega) (by omega) (Nat.dvd_trans (Nat.dvd_mul_left _ _) left)
  have hu := prime u (by omega) (by omega) (Nat.dvd_trans (Nat.dvd_mul_right _ _) right)
  have hv := prime (u+4) (by omega) (by omega) (Nat.dvd_trans (Nat.dvd_mul_left _ _) right)
  refine ⟨p, ⟨hp, p+2, p+6, ?_, ?_, u, u+4, hu, ?_, ?_⟩, by omega⟩
  · exact gap p 2 (by omega) hp hq (Or.inl rfl)
  · exact gap (p+2) 4 (by omega) hq hr (Or.inr ⟨rfl, by omega⟩)
  · exact gap u 4 (by omega) hu hv (Or.inr ⟨rfl, by omega⟩)
  · rw [prod]
    omega

end OMA.R_oeis_a351579_R1
