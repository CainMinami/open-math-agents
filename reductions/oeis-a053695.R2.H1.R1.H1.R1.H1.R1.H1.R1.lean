import OMAReductions.R_oeis_a053695_R2_H1_R1_H1_R1_H1_R1

/-!
Sample each dyadic band on the grid whose spacing is the proposed
gap bound. A pair of primes bracketing one grid point certifies every
window of that length containing the point. The right endpoint is
checked separately by primality certificates for all 76 bands.
-/

namespace OMA.R_oeis_a053695_R2_H1_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 21 ≤ m → m ≤ 96 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2^(m+4) ∧ 2^(m+4) < q ∧
      q ≤ p + 2*((m^2+2)/3)

def H2 : Prop :=
  ∀ a b w : ℕ, 0 < w →
    (∀ y : ℕ, a < y → y ≤ b → (w ∣ y ∨ y = b) →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ y ∧ y ≤ q ∧ q ≤ p+w) →
    ∀ x : ℕ, a ≤ x → x < b → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x+w

def H3 : Prop :=
  ∀ m : ℕ, 21 ≤ m → m ≤ 96 →
    let w := 2*((m^2+2)/3)
    ∀ k : ℕ, 2^(m+3) < w*k → w*k < 2^(m+4) →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ w*k ∧ w*k ≤ q ∧ q ≤ p+w

theorem main : H1 → H2 → H3 → OMA.R_oeis_a053695_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro ends cover interior m lo hi
  apply cover
  · have : 21^2 ≤ m^2 := Nat.pow_le_pow_left lo _
    omega
  · intro y hy hy' grid
    rcases lt_or_eq_of_le hy' with h|rfl
    · obtain ⟨k,rfl⟩ := grid.resolve_right h.ne
      exact interior m lo hi k hy h
    · obtain ⟨p,q,hp,hq,lp,lq,g⟩ := ends m lo hi
      exact ⟨p,q,hp,hq,lp.le,lq.le,g⟩

end OMA.R_oeis_a053695_R2_H1_R1_H1_R1_H1_R1_H1_R1
