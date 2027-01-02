import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R3

-- Reduction Goormaghtigh.goormaghtigh_conjecture.R1.H3.R3.H2.R2 of step Goormaghtigh.goormaghtigh_conjecture.R1.H3.R3.H2
-- Credit: @TheBeems

namespace OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R3_H2_R2

open Goormaghtigh
open scoped BigOperators

private lemma repunit_cons (x m : ℕ) : repunit x (m + 1) = 1 + x * repunit x m := by
  unfold repunit
  rw [Finset.sum_range_succ']
  simp only [pow_succ', pow_zero, ← Finset.mul_sum] <;> omega

private lemma repunit_snoc (x m : ℕ) : repunit x (m + 1) = repunit x m + x ^ m := by
  unfold repunit
  rw [Finset.sum_range_succ]

private lemma repunit_geom (x m : ℕ) : x * repunit x m + 1 = repunit x m + x ^ m := by
  induction m with
  | zero => simp [repunit]
  | succ m ih =>
    simp only [repunit_snoc, pow_succ']
    calc
      _ = (x * repunit x m + 1) + x * x ^ m := by ring
      _ = _ := by rw [ih]

private lemma pow_dvd_of_base_dvd {g y : ℕ} (h : g ∣ y) (m : ℕ) : g ^ m ∣ y ^ m := by
  obtain ⟨v, hv⟩ := h
  exact ⟨v ^ m, by rw [hv, mul_pow]⟩

/-- The common repunit is coprime to the gcd of the bases. The difference
of the highest powers is divisible by the full mth power of the gcd. -/
private lemma gap_dvd {x y m n : ℕ} (hyx : y ≤ x) (hn : 0 < n) (hmn : m ≤ n)
    (heq : repunit x m = repunit y n) : (Nat.gcd x y) ^ m ∣ x - y := by
  let g := Nat.gcd x y
  let R := repunit y n
  have hgx : g ∣ x := Nat.gcd_dvd_left x y
  have hgy : g ∣ y := Nat.gcd_dvd_right x y
  have hx : x * R + 1 = R + x ^ m := by simpa only [heq] using repunit_geom x m
  have hy : y * R + 1 = R + y ^ n := repunit_geom y n
  have hxmul : x * R = y * R + (x - y) * R := by
    calc
      _ = (y + (x - y)) * R := congrArg (· * R) (by omega)
      _ = _ := by ring
  rw [hxmul] at hx
  have hdiff : x ^ m - y ^ n = (x - y) * R := by omega
  have hpx : g ^ m ∣ x ^ m := pow_dvd_of_base_dvd hgx m
  have hpy : g ^ m ∣ y ^ n := by
    have h := dvd_mul_of_dvd_left (pow_dvd_of_base_dvd hgy m) (y ^ (n - m))
    rwa [← pow_add, show m + (n - m) = n by omega] at h
  have hd : g ^ m ∣ (x - y) * R := by
    rw [← hdiff]
    exact Nat.dvd_sub hpx hpy
  obtain ⟨v, hv⟩ := hgy
  have hR : R = 1 + g * (v * repunit y (n - 1)) := by
    calc
      R = repunit y ((n - 1) + 1) := congrArg (repunit y) (by omega)
      _ = 1 + y * repunit y (n - 1) := repunit_cons _ _
      _ = _ := by rw [← mul_assoc, ← hv]
  have hcop : Nat.Coprime g R := by
    rw [hR]
    change Nat.gcd g (1 + g * (v * repunit y (n - 1))) = 1
    apply Nat.dvd_one.mp
    have hleft := Nat.gcd_dvd_left g (1 + g * (v * repunit y (n - 1)))
    have hright := Nat.gcd_dvd_right g (1 + g * (v * repunit y (n - 1)))
    have hmul := dvd_mul_of_dvd_left hleft (v * repunit y (n - 1))
    simpa using Nat.dvd_sub hright hmul
  first
  | exact (hcop.pow_left m).dvd_of_dvd_mul_left hd
  | exact (hcop.pow_left m).dvd_of_dvd_mul_right hd

/-- The branch with coprime bases. -/
def H1 : Prop :=
  ∀ x y m n : ℕ, 2 ≤ y → y < x → 4 ≤ m → m < n → (Even m ∨ Even n) →
    ¬ (y = 2 ∧ n = 5) → ¬ (y = 2 ∧ n = 13) → Nat.Coprime x y →
    repunit x m = repunit y n → repunit x m = 31 ∨ repunit x m = 8191

/-- With a common divisor greater than one, the larger base lies beyond
the smaller by a positive multiple of the full mth power of the gcd.

An additional informal narrowing applies when `y ∣ x`. Writing
`x = y + y^m h`, put `q = y^(m-1)` and `a = 1-y` in the integers. Lifting
the repunit equation modulo `q^3` gives the representative
`a + m*a^2*q + (m^2 + (m.choose 2))*a^3*q^2`. Bounding the first two terms
and checking the last coefficient modulo `q` forces `h > q^2`. Comparing
the repunit with `x^(m-1)` and `y^n` then yields `n-m ≥ 3*(m-1)^2`.
The formal reduction does not use this extra narrowing. -/
def H2 : Prop :=
  ∀ x y m n h : ℕ, 2 ≤ y → y < x → 4 ≤ m → m < n → (Even m ∨ Even n) →
    ¬ (y = 2 ∧ n = 5) → ¬ (y = 2 ∧ n = 13) →
    1 < Nat.gcd x y → 0 < h → x = y + (Nat.gcd x y) ^ m * h →
    repunit x m = repunit y n → repunit x m = 31 ∨ repunit x m = 8191

theorem main : H1 → H2 → OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R3.H2 := by
  intro h₁ h₂ x y m n hy hyx hm hmn hpar h25 h213 heq
  by_cases hcop : Nat.Coprime x y
  · exact h₁ x y m n hy hyx hm hmn hpar h25 h213 hcop heq
  · have hg : 1 < Nat.gcd x y := by
      have hgpos : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_right x (by omega)
      change Nat.gcd x y ≠ 1 at hcop
      omega
    obtain ⟨h, hh⟩ := gap_dvd hyx.le (by omega) hmn.le heq
    have hhpos : 0 < h := by
      by_contra! hz
      have hhzero : h = 0 := by omega
      rw [hhzero, mul_zero] at hh
      omega
    exact h₂ x y m n h hy hyx hm hmn hpar h25 h213 hg hhpos (by omega) heq

end OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R3_H2_R2
