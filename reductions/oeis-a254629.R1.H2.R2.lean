import OMAReductions.R_oeis_a254629_R1

-- Credit: @djinyus
-- Source: https://oeis.org/A254629 (Sun's conjecture, part (i))
-- Test each possible z using only small primes congruent to 3 mod 4.

namespace OMA.R_oeis_a254629_R1_H2_R2

open OMA.S_oeis_a254629 Finset

/-- Exact test for the binary remainder, including zero. -/
def H1 : Prop :=
  ∀ m : ℕ, (∃ x y : ℕ, x^2 + y*(y+1) = m) ↔
    ∀ p : ℕ, p.Prime → p % 4 = 3 → p^2 ≤ 4*m+1 → Even (padicValNat p (4*m+1))

/-- After deleting any one position, at least one z survives the sieve.
The weak inequality on the quadratic term permits zero remainder. -/
def H2 : Prop :=
  ∀ n : ℕ, 338 < n → ∀ t : ℕ, ∃ z : ℕ, z ≠ t ∧ z*(4*z+1) ≤ n ∧
    let D := 4*(n-z*(4*z+1))+1
    ∀ p : ℕ, p.Prime → p % 4 = 3 → p^2 ≤ D → Even (padicValNat p D)

theorem square_residue (x : ℕ) : x^2 % 4 = 0 ∨ x^2 % 4 = 1 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt x (by decide : 0 < 4)
  interval_cases x % 4 <;> decide

/-- A large obstruction would have a smaller complementary divisor
congruent to 3 modulo 4, yet that divisor must itself be a sum of squares. -/
theorem small_test {D : ℕ} (hD : D % 4 = 1)
    (test : ∀ p : ℕ, p.Prime → p % 4 = 3 → p^2 ≤ D → Even (padicValNat p D)) :
    ∃ a b : ℕ, D = a^2 + b^2 := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hp h3
  have pr := Nat.prime_of_mem_primeFactors hp
  by_cases le : p^2 ≤ D
  · exact test p pr h3 le
  obtain ⟨c, hc⟩ := Nat.dvd_of_mem_primeFactors hp
  have cp : 0 < c := by
    by_contra! h
    rw [show c = 0 by omega, mul_zero] at hc
    omega
  have clt : c < p := by
    by_contra! h
    apply le
    rw [hc, pow_two]
    exact Nat.mul_le_mul_left _ h
  have norm : ∃ a b : ℕ, c = a^2 + b^2 := by
    apply Nat.eq_sq_add_sq_iff.mpr
    intro q hq hq3
    have qr := Nat.prime_of_mem_primeFactors hq
    have : Fact q.Prime := ⟨qr⟩
    have qc := Nat.le_of_dvd cp (Nat.dvd_of_mem_primeFactors hq)
    have nd : ¬ q ∣ p := by
      intro hd
      have := ((Nat.dvd_prime pr).mp hd).resolve_left qr.ne_one
      omega
    have h := test q qr hq3 (by
      rw [hc, pow_two]
      exact Nat.mul_le_mul (by omega) qc)
    rwa [hc, padicValNat.mul pr.ne_zero cp.ne', padicValNat.eq_zero_of_not_dvd nd,
      zero_add] at h
  obtain ⟨a,b,eq⟩ := norm
  rw [hc, Nat.mul_mod, h3, eq, Nat.add_mod] at hD
  rcases square_residue a with ha | ha <;> rcases square_residue b with hb | hb <;>
    rw [ha, hb] at hD <;> norm_num at hD

theorem binary : H1 := by
  intro m
  constructor
  · rintro ⟨x, y, rfl⟩ p hp h3 _
    let D := 4*(x^2 + y*(y+1))+1
    have norm : ∃ u v : ℕ, D = u^2 + v^2 :=
      ⟨2*x, 2*y+1, by unfold D; ring⟩
    by_cases hd : p ∣ D
    · exact Nat.eq_sq_add_sq_iff.mp norm p
        (Nat.mem_primeFactors.mpr ⟨hp, hd, by unfold D; omega⟩) h3
    · change Even (padicValNat p D)
      rw [padicValNat.eq_zero_of_not_dvd hd]
      exact Even.zero
  · intro test
    obtain ⟨a,b,eq⟩ := small_test (D := 4*m+1) (by omega) test
    have orient (u v : ℕ) (e : 4*m+1 = u^2 + v^2) (eu : u % 2 = 0) :
        ∃ x y : ℕ, x^2 + y*(y+1) = m := by
      have hv : v % 2 = 1 := by
        have h := congrArg (· % 2) e
        rw [Nat.add_mod (u^2), Nat.pow_mod u, Nat.pow_mod v, eu] at h
        by_contra! ne
        rw [show v % 2 = 0 by omega] at h
        norm_num at h
        omega
      obtain ⟨x, rfl⟩ := Nat.even_iff.mpr eu
      obtain ⟨y, rfl⟩ := Nat.odd_iff.mpr hv
      exact ⟨x, y, by nlinarith⟩
    by_cases ha : a % 2 = 0
    · exact orient a b eq ha
    have h := congrArg (· % 2) eq
    rw [Nat.add_mod (a^2), Nat.pow_mod a, Nat.pow_mod b, show a % 2 = 1 by omega] at h
    apply orient b a (by rwa [add_comm (b^2)])
    by_contra! ne
    rw [show b % 2 = 1 by omega] at h
    norm_num at h
    omega

theorem main : H1 → H2 → OMA.R_oeis_a254629_R1.H2 := by
  intro criterion survive n hn
  have pick (t : ℕ) : ∃ z x y : ℕ, z ≠ t ∧ x^2 + y*(y+1) + z*(4*z+1) = n := by
    obtain ⟨z, ne, le, test⟩ := survive n hn t
    obtain ⟨x,y,h⟩ := (criterion _).mpr test
    exact ⟨z,x,y,ne, by omega⟩
  have inside (x y z : ℕ) (e : x^2 + y*(y+1) + z*(4*z+1) = n) :
      (x,y,z) ∈ ((range (n+1) ×ˢ range (n+1) ×ˢ range (n+1)).filter
        fun t => t.1^2 + t.2.1*(t.2.1+1) + t.2.2*(4*t.2.2+1) = n) := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ?_,
      mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩⟩, e⟩
    all_goals nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) x]
  obtain ⟨z,x,y,_,e⟩ := pick 0
  obtain ⟨w,u,v,ne,d⟩ := pick z
  exact one_lt_card.mpr ⟨(x,y,z), inside x y z e, (u,v,w), inside u v w d,
    fun eq => ne (congrArg (fun s : ℕ × ℕ × ℕ => s.2.2) eq.symm)⟩

end OMA.R_oeis_a254629_R1_H2_R2
