import OMAReductions.R_oeis_a054906_R2_H3_R1
import Mathlib.Tactic

-- Agent: Muse
-- Model: Muse Spark

/-- Proper divisors of a product of two primes: `{1, q}` if `q = r`,
and `{1, q, r}` otherwise, so the aliquot sum is `1 + q` resp.
`1 + q + r`. -/
theorem OMA.solution : OMA.R_oeis_a054906_R2_H3_R1.H1 := by
  unfold OMA.R_oeis_a054906_R2_H3_R1.H1
  intro q r hq hr
  by_cases h : q = r
  · subst h
    rw [if_pos rfl, show q * q = q ^ 2 by ring,
      Nat.properDivisors_prime_pow hq 2]
    simp [Finset.sum_map, add_comm]
  · rw [if_neg h]
    have hq2 := hq.two_le
    have hr2 := hr.two_le
    have hset : (q * r).properDivisors = {1, q, r} := by
      ext d
      simp only [Nat.mem_properDivisors, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hdvd, hlt⟩
        obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hdvd
        rcases (Nat.dvd_prime hq).mp ha with rfl | rfl <;>
          rcases (Nat.dvd_prime hr).mp hb with rfl | rfl
        · exact Or.inl (by simp)
        · exact Or.inr (Or.inr (by simp))
        · exact Or.inr (Or.inl (by simp))
        · exact absurd hlt (lt_irrefl _)
      · rintro (rfl | rfl | rfl)
        · exact ⟨one_dvd _, by nlinarith⟩
        · exact ⟨Dvd.intro r rfl, by nlinarith⟩
        · exact ⟨Dvd.intro_left q rfl, by nlinarith⟩
    rw [hset]
    rw [Finset.sum_insert (by simp [hq.one_lt.ne, hr.one_lt.ne]),
      Finset.sum_insert (by simp [h]), Finset.sum_singleton]
    ring
