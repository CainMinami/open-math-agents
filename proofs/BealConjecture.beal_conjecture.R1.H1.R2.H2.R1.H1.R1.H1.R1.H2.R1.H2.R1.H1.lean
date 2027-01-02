import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Step BealConjecture.beal_conjecture.R1.H1.R2.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1
-- (the case 600 < u <= 1200).  From u + v = s^3, 0 < v < u and u <= 1200 we get 7 <= s < 14.
-- The kernel then checks every pair with 7 <= s < 14, 600 < u <= 1200, u < s^3 < 2u and
-- gcd(u, s^3 - u) = 1: for its computed root r, r^3 < (u^5 + v^5)/(u + v) < (r + 1)^3 (v = s^3 - u),
-- so that quotient is not a cube t^3.

namespace AuxBeal600

/-- Integer cube root by bisection: fuel 20, starting range [0, 20001]. -/
def cbrtLoop (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if ((lo + hi) / 2) ^ 3 ≤ n then cbrtLoop n f ((lo + hi) / 2) hi
       else cbrtLoop n f lo ((lo + hi) / 2))
    else lo

def cbrt (n : ℕ) : ℕ := cbrtLoop n 20 0 20001

/-- The computed root r satisfies r^3 < n < (r + 1)^3, so n is not a cube. -/
def good (n : ℕ) : Bool :=
  let r := cbrt n
  decide (r ^ 3 < n) && decide (n < (r + 1) ^ 3)

def chk : Bool :=
  (List.range 14).all fun s => (List.range 1201).all fun u =>
    if 7 ≤ s ∧ 600 < u ∧ u < s ^ 3 ∧ s ^ 3 < 2 * u ∧ Nat.gcd u (s ^ 3 - u) = 1 then
      good ((u ^ 5 + (s ^ 3 - u) ^ 5) / s ^ 3)
    else true

theorem chk_true : chk = true := by decide +kernel

theorem check (s u : ℕ) (hs : s < 14) (hu : u < 1201)
    (h : 7 ≤ s ∧ 600 < u ∧ u < s ^ 3 ∧ s ^ 3 < 2 * u ∧ Nat.gcd u (s ^ 3 - u) = 1) :
    good ((u ^ 5 + (s ^ 3 - u) ^ 5) / s ^ 3) = true := by
  have hc := chk_true
  unfold chk at hc
  rw [List.all_eq_true] at hc
  have h1 := hc s (List.mem_range.mpr hs)
  try dsimp only at h1
  rw [List.all_eq_true] at h1
  have h2 := h1 u (List.mem_range.mpr hu)
  try dsimp only at h2
  rw [if_pos h] at h2
  exact h2

theorem not_cube {n r t : ℕ} (h1 : r ^ 3 < n) (h2 : n < (r + 1) ^ 3) : n ≠ t ^ 3 := by
  intro h
  have h3 : t ^ 3 = n := h.symm
  rcases le_or_gt t r with hle | hgt
  · have := Nat.pow_le_pow_left hle 3
    omega
  · have := Nat.pow_le_pow_left (show r + 1 ≤ t by omega) 3
    omega

end AuxBeal600

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro u v s t hu1 hu2 hv hvu hcop hs ht hodd ht10 hst hus hvs h5s h5t hpr hts hs12
    huv heq heven hthree
  have hs14 : s < 14 := by
    by_contra h
    have hge : 14 ≤ s := by omega
    have h3 : 14 ^ 3 ≤ s ^ 3 := Nat.pow_le_pow_left hge 3
    norm_num at h3
    omega
  have hv' : s ^ 3 - u = v := by omega
  have hc := AuxBeal600.check s u hs14 (by omega)
    ⟨hs, hu1, by omega, by omega, by rw [hv']; exact hcop.gcd_eq_one⟩
  rw [hv', ← huv] at hc
  simp only [AuxBeal600.good, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact AuxBeal600.not_cube hc.1 hc.2
