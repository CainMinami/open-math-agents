import OMAReductions.R_mo_432432_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @NotAnonymous33 for the smooth/square/cube reduction.
-- Source: https://mathoverflow.net/questions/432432

/-!
Remove the small primes from z² − z + 1. The remaining part can be a square
at only 1661 and 2273. In both cases z+1 contains exactly one factor of two,
which is incompatible with the other equation, since d is odd.
-/

private def rough (n : ℕ) : ℕ :=
  n / Nat.gcd n (Nat.factorial 42 ^ 2)

-- Removing all factors supported on 42! preserves the power shape of
-- the remaining part, even if the base of the power has small factors.
private theorem rough_power {n s t k : ℕ} (hs : 0 < s) (he : n = s * t ^ k)
    (small : ∀ q : ℕ, q.Prime → q ∣ s → q ≤ 42)
    (hc : Nat.gcd (rough n) (Nat.factorial 42) = 1) :
    ∃ u : ℕ, rough n = u ^ k := by
  let g := Nat.gcd n (Nat.factorial 42 ^ 2)
  have hr : (rough n).Coprime (Nat.factorial 42) := hc
  have hr' : (rough n).Coprime g :=
    Nat.Coprime.of_dvd_right (Nat.gcd_dvd_right _ _) (hr.pow_right 2)
  have cop : s.Coprime (rough n) := by
    apply Nat.coprime_of_dvd
    intro q hq hqs hqr
    have hqf := hq.dvd_factorial.mpr (small q hq hqs)
    exact hq.not_dvd_one (hc ▸ Nat.dvd_gcd hqr hqf)
  have eq : rough n * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have sg : s ∣ g := cop.dvd_mul_left.mp (by rw [eq, he]; exact dvd_mul_right _ _)
  obtain ⟨w, hw⟩ := sg
  have cw : (rough n).Coprime w :=
    Nat.Coprime.of_dvd_right (by rw [hw]; exact dvd_mul_left _ _) hr'
  have pp : rough n * w = t ^ k := by
    apply Nat.eq_of_mul_eq_mul_left hs
    rw [hw] at eq
    exact (show s * (rough n * w) = rough n * (s * w) by ac_rfl).trans (eq.trans he)
  apply exists_eq_pow_of_mul_eq_pow _ pp
  have cg : gcd (rough n) w = 1 := cw
  rw [cg]
  exact isUnit_one

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem screen : ∀ i : Fin 1200,
    let z := i.val + 1201
    let r := rough (z ^ 2 + 1 - z)
    Nat.gcd r (Nat.factorial 42) = 1 ∧
      (Nat.sqrt r ^ 2 ≠ r ∨ z = 1661 ∨ z = 2273) := by
  decide +kernel

private theorem square_case {z s t : ℕ} (lo : 1200 < z) (hi : z ≤ 2400)
    (hs : 0 < s) (he : z ^ 2 + 1 - z = s * t ^ 2)
    (small : ∀ q : ℕ, q.Prime → q ∣ s → q ≤ 42) :
    z = 1661 ∨ z = 2273 := by
  have h := screen ⟨z - 1201, by omega⟩
  dsimp only at h
  rw [Nat.sub_add_cancel (show 1201 ≤ z by omega)] at h
  obtain ⟨u, hu⟩ := rough_power hs he small h.1
  exact h.2.resolve_left (by rw [hu, Nat.sqrt_eq']; simp)

theorem OMA.solution : OMA.R_mo_432432_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z d a b M lo hi _ hd _ _ _ hab he _ s t _ hm _ smooth _
  have upper := Nat.pow_le_pow_left hi 2
  have bd : M ≤ M * d := by rcases hd with h | h <;> rw [h] <;> omega
  have small : ∀ q : ℕ, q.Prime → q ∣ s * d → q ≤ 42 := by
    intro q hq hdiv
    rcases hq.dvd_mul.mp hdiv with hs | h
    · by_contra! large
      have lower := Nat.pow_le_pow_left (show 43 ≤ q by omega) 5
      have := smooth q hq hs
      omega
    · have := Nat.le_of_dvd (by omega : 0 < d) h
      omega
  have hp : 0 < M * d := by nlinarith
  have pos : 0 < s * d := by
    rw [hm] at hp
    by_contra! bad
    have : s = 0 := by rcases hd with h | h <;> rw [h] at bad <;> omega
    rw [this, zero_mul, zero_mul] at hp
    omega
  have eq : z ^ 2 + 1 - z = (s * d) * t ^ 2 := by
    rw [← he, Nat.add_sub_cancel, hm]
    ac_rfl
  have hz := square_case lo hi pos eq small
  have h2 : 2 ∣ a ^ 2 * b ^ 3 := by
    rw [← hab]
    exact dvd_mul_of_dvd_left (by omega) _
  have h4 : 4 ∣ a ^ 2 * b ^ 3 := by
    rcases Nat.prime_two.dvd_mul.mp h2 with ha | hb
    · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (Nat.prime_two.dvd_of_dvd_pow ha) 2) _
    · exact dvd_mul_of_dvd_right
        ((pow_dvd_pow_of_dvd (Nat.prime_two.dvd_of_dvd_pow hb) 2).trans
          (pow_dvd_pow b (by decide : 2 ≤ 3))) _
  rw [← hab] at h4
  rcases hd with rfl | rfl <;> omega
