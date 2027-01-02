import OMAReductions.R_oeis_a256555_R1_H2_R1_H2_R1

/-!
Round the top of the desired quotient interval down to an even
integer. At this boundary there is no ambiguous carry, since two
different primes cannot both be multiples of the modulus. A fixed
gap in an even Goldbach partition ensures distinct quotients.
-/

namespace OMA.R_oeis_a256555_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a256555

def H1 : Prop :=
  ∀ m p q n : ℕ, 0 < m → (p % m ≠ 0 ∨ q % m ≠ 0) →
    (p + q = m * (n + 1) ∨ p + q + 1 = m * (n + 1)) →
    p / m + q / m = n

def H2 : Prop :=
  ∀ m p q : ℕ, 1 < m → p.Prime → q.Prime → p ≠ q →
    p % m ≠ 0 ∨ q % m ≠ 0

def H3 : Prop :=
  ∀ m p q : ℕ, 0 < m → p + m ≤ q → p / m < q / m

def H4 : Prop :=
  ∀ N : ℕ, 908 ≤ N → Even N →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N ∧ p + 604 ≤ q

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a256555_R1_H2_R1_H2_R1.H1 := by
  intro carry cop sep gb m hm hu n hn _ hn1 _ _ _
  let N := 2 * (m * (n + 1) / 2)
  have hb : 303 * 3 ≤ m * (n+1) := Nat.mul_le_mul hm (by omega)
  have he : Even N := ⟨_, (two_mul _ : 2 * (m * (n+1) / 2) = _)⟩
  obtain ⟨p,q,hp,hq,hs,hgap⟩ := gb N (by unfold N; omega) he
  have h := cop m p q (by omega) hp hq (by omega)
  have hsep := sep m p q (by omega) (by omega)
  refine ⟨p / m, q / m, ⟨p,hp,rfl⟩, ⟨q,hq,rfl⟩, hsep.ne, carry m p q n (by omega) h ?_⟩
  unfold N at hs
  omega

end OMA.R_oeis_a256555_R1_H2_R1_H2_R1_H1_R1
