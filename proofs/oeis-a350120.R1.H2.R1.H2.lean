import OMAReductions.R_oeis_a350120_R1_H2_R1
import Mathlib.Tactic

theorem OMA.solution : OMA.R_oeis_a350120_R1_H2_R1.H2 := by
  intro p e r u hp he hu hHigh hLow
  have hpPrime : p.Prime := by
    rcases hp with rfl | rfl <;> norm_num
  have hNot3 : ¬ p ∣ 3 := by
    rcases hp with rfl | rfl <;> norm_num
  have hPe : p ^ e ∣ 3 * u * (u + 1) + 1 :=
    dvd_trans (pow_dvd_pow p (Nat.le_succ e)) hHigh
  have hMod3 : Nat.Coprime (p ^ e) 3 :=
    (hpPrime.coprime_iff_not_dvd.mpr hNot3).pow_left e
  have hFu : (p ^ e : ℤ) ∣ (3 * (u : ℤ) * ((u : ℤ) + 1) + 1) := by exact_mod_cast hPe
  have hFr : (p ^ e : ℤ) ∣ (3 * (r : ℤ) * ((r : ℤ) + 1) + 1) := by exact_mod_cast hLow
  have hProd : (p ^ e : ℤ) ∣ ((r : ℤ) - u) * ((r : ℤ) + u + 1) := by
    have hdiff :
        (3 * (r : ℤ) * ((r : ℤ) + 1) + 1) - (3 * (u : ℤ) * ((u : ℤ) + 1) + 1) =
          3 * (((r : ℤ) - u) * ((r : ℤ) + u + 1)) := by ring
    have hdvd : (p ^ e : ℤ) ∣ 3 * (((r : ℤ) - u) * ((r : ℤ) + u + 1)) := by
      rw [← hdiff]
      exact Int.dvd_sub hFr hFu
    have hcop : IsCoprime (p ^ e : ℤ) (3 : ℤ) :=
      (Int.isCoprime_iff_nat_coprime).2 (by simpa using hMod3)
    exact hcop.dvd_of_dvd_mul_left (by simpa [mul_assoc, mul_left_comm, mul_comm] using hdvd)
  set a : ℤ := (r : ℤ) - u
  set b : ℤ := (r : ℤ) + u + 1
  have hGcd : ((Int.gcd a b : ℕ) : ℤ) ∣ 2 * (u : ℤ) + 1 := by
    have hsub := Int.dvd_sub (Int.gcd_dvd_right a b) (Int.gcd_dvd_left a b)
    have : b - a = 2 * (u : ℤ) + 1 := by
      simp only [a, b]
      ring
    rwa [this] at hsub
  have hpNot : ¬ p ∣ 2 * u + 1 := by
    intro hdu
    have contra7 : p = 7 → False := by
      intro hp7
      subst hp7
      have h2 : (2 * (u : ZMod 7) + 1) = 0 := by
        have h0 : ((2 * u + 1 : ℕ) : ZMod 7) = 0 := by
          rw [ZMod.natCast_eq_zero_iff]; exact hdu
        simpa using h0
      have hF : (3 * (u : ZMod 7) * ((u : ZMod 7) + 1) + 1) = 0 := by
        have h0 : ((3 * u * (u + 1) + 1 : ℕ) : ZMod 7) = 0 := by
          rw [ZMod.natCast_eq_zero_iff]
          exact dvd_trans (dvd_pow_self 7 (by omega : e + 1 ≠ 0)) hHigh
        simpa using h0
      have : ∀ z : ZMod 7, 2 * z + 1 = 0 → 3 * z * (z + 1) + 1 = 0 → False := by decide
      exact this (u : ZMod 7) h2 hF
    have contra13 : p = 13 → False := by
      intro hp13
      subst hp13
      have h2 : (2 * (u : ZMod 13) + 1) = 0 := by
        have h0 : ((2 * u + 1 : ℕ) : ZMod 13) = 0 := by
          rw [ZMod.natCast_eq_zero_iff]; exact hdu
        simpa using h0
      have hF : (3 * (u : ZMod 13) * ((u : ZMod 13) + 1) + 1) = 0 := by
        have h0 : ((3 * u * (u + 1) + 1 : ℕ) : ZMod 13) = 0 := by
          rw [ZMod.natCast_eq_zero_iff]
          exact dvd_trans (dvd_pow_self 13 (by omega : e + 1 ≠ 0)) hHigh
        simpa using h0
      have : ∀ z : ZMod 13, 2 * z + 1 = 0 → 3 * z * (z + 1) + 1 = 0 → False := by decide
      exact this (u : ZMod 13) h2 hF
    rcases hp with rfl | rfl <;> first | exact contra7 rfl | exact contra13 rfl
  have hNotGcd : ¬ p ∣ Int.gcd a b := by
    intro hdv
    have : (p : ℤ) ∣ 2 * (u : ℤ) + 1 := dvd_trans (by exact_mod_cast hdv) hGcd
    exact hpNot (Int.natCast_dvd.mp this)
  have hOr : (p ^ e : ℤ) ∣ a ∨ (p ^ e : ℤ) ∣ b := by
    by_cases hpa : (p : ℤ) ∣ a
    · left
      have hpb : ¬ (p : ℤ) ∣ b := by
        intro hpb
        exact hNotGcd (Nat.dvd_gcd (Int.natCast_dvd.mp hpa) (Int.natCast_dvd.mp hpb))
      have hgcd1 : Int.gcd (p ^ e : ℤ) b = 1 :=
        (hpPrime.coprime_iff_not_dvd.mpr (fun hdv => hpb (Int.natCast_dvd.mpr hdv))).pow_left e
      exact Int.dvd_of_dvd_mul_right_of_gcd_one (by simpa [mul_comm] using hProd) hgcd1
    · right
      have hgcd1 : Int.gcd (p ^ e : ℤ) a = 1 :=
        (hpPrime.coprime_iff_not_dvd.mpr (fun hdv => hpa (Int.natCast_dvd.mpr hdv))).pow_left e
      exact Int.dvd_of_dvd_mul_left_of_gcd_one (by simpa [mul_comm] using hProd) hgcd1
  rcases hOr with hA | hB
  · left
    rw [← ZMod.natCast_eq_natCast_iff]
    have hneg : (p ^ e : ℤ) ∣ (u : ℤ) - r := by
      simpa [a] using Int.dvd_neg.mpr hA
    simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub (r : ℤ) (u : ℤ) (p ^ e)).2 hneg
  · right
    have hM : (p ^ e : ℤ) ∣ (p ^ (e + 1) : ℤ) := by exact_mod_cast pow_dvd_pow p (Nat.le_succ e)
    have hsub1 : ((p ^ (e + 1) - 1 : ℕ) : ℤ) = (p ^ (e + 1) : ℤ) - 1 :=
      Nat.cast_sub (by omega)
    have hsub2 : ((p ^ (e + 1) - 1 - u : ℕ) : ℤ) = ((p ^ (e + 1) - 1 : ℕ) : ℤ) - u :=
      Nat.cast_sub (by omega)
    rw [← ZMod.natCast_eq_natCast_iff]
    have hdvd : (p ^ e : ℤ) ∣ (r : ℤ) - ((p ^ (e + 1) - 1 - u : ℕ) : ℤ) := by
      rw [hsub2, hsub1]
      have : (r : ℤ) - ((p ^ (e + 1) : ℤ) - 1 - u) = b - (p ^ (e + 1) : ℤ) := by
        simp only [b]
        ring
      rw [this]
      exact Int.dvd_sub hB hM
    simpa using
      ((ZMod.intCast_eq_intCast_iff_dvd_sub ((p ^ (e + 1) - 1 - u : ℕ) : ℤ) (r : ℤ) (p ^ e)).2 hdvd).symm
