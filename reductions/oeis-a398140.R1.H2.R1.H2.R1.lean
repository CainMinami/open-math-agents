import OMAReductions.R_oeis_a398140_R1_H2_R1

/-!
# A398140. A coprime point among three consecutive odd numbers

If the discriminant is a square z², every prime through p divides
one of x and x+1, where x = (z²-9)/8. Such a prime dividing z can
only be 3. Such a prime dividing either neighbor z-2 or z+2 must be
3 or 5, since their product is 8x+5. Thus when 3 divides z the
two neighbors avoid 3 and at least one avoids 5 as well.

Use this to restrict the remaining search to points coprime to the
whole primorial. The adjacent candidates only need to be tested at
multiples of three.
-/

namespace OMA.R_oeis_a398140_R1_H2_R1_H2_R1

/-- One of the three odd numbers avoids all the primes through p. -/
def H1 : Prop :=
  ∀ p x z : ℕ, primorial p ∣ x*(x+1) → 3 ≤ z → z^2 = 8*x+9 →
    ∃ t : ℕ, t.Coprime (primorial p) ∧
      (z = t ∨ (3 ∣ z ∧ (z = t+2 ∨ t = z+2)))

/-- Exclude the central and adjacent squares at a coprime point. -/
def H2 : Prop :=
  ∀ p a b u w t : ℕ, p.Prime → 101 ≤ p →
    a*b = primorial p → a.Coprime b → u.primeFactors ⊆ a.primeFactors →
    w.primeFactors ⊆ b.primeFactors → a*u+1 = b*w → 15259828451149028592 ≤ a*u →
    11048919747 ≤ t → t.Coprime (primorial p) →
    t^2 ≠ 8*(a*u)+9 ∧
    (3 ∣ t+2 → (t+2)^2 ≠ 8*(a*u)+9) ∧
    (3 ∣ t-2 → (t-2)^2 ≠ 8*(a*u)+9)

theorem main : H1 → H2 → OMA.R_oeis_a398140_R1_H2_R1.H2 := by
  intro near test p a b u w z hp high split cop hu hw adj floor _ disc
  have large : 11048919749 ≤ z := by
    by_contra! small
    have := Nat.pow_le_pow_left (show z ≤ 11048919748 by omega) 2
    omega
  have cover : primorial p ∣ a*u*(a*u+1) := by
    rw [← split, adj]
    exact Nat.mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_right _ _)
  obtain ⟨t, ht, side⟩ := near p (a*u) z cover (by omega) disc
  have h := test p a b u w t hp high split cop hu hw adj floor (by omega) ht
  rcases side with rfl | ⟨three, plus | minus⟩
  · exact h.1 disc
  · rw [plus] at three disc
    exact h.2.1 three disc
  · have e : t-2 = z := by omega
    rw [e] at h
    exact h.2.2 three disc

end OMA.R_oeis_a398140_R1_H2_R1_H2_R1
