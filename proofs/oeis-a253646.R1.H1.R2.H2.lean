import OMAReductions.R_oeis_a253646_R1_H1_R2
import Mathlib

/-! Keep the constant and linear terms of the binomial expansion. Higher terms vanish after taking the next decimal digit. -/

theorem OMA.solution : OMA.R_oeis_a253646_R1_H1_R2.H2 := by
  intro n d k hd hk
  let m := 10 ^ d
  let r := n % m
  let t := n / m
  have expan : ∀ i : ℕ, ∃ a : ℕ, (r + m * t) ^ (i+1) =
      r ^ (i+1) + m * ((i+1) * r ^ i * t + m * a) := by
    intro i
    induction i with
    | zero => exact ⟨0, by ring⟩
    | succ i ih =>
      obtain ⟨a, ha⟩ := ih
      refine ⟨(i+1) * r ^ i * t ^ 2 + a * (r + m * t), ?_⟩
      rw [pow_succ (r + m * t), ha]
      ring
  obtain ⟨a, ha⟩ := expan (k-1)
  rw [Nat.sub_add_cancel hk, show r + m * t = n from Nat.mod_add_div n m] at ha
  change n ^ k / m % 10 = (r ^ k / m + k * r ^ (k-1) * (t % 10)) % 10
  have hm : 0 < m := pow_pos (by decide) _
  have h10 : m * a ≡ 0 [MOD 10] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_pow_self _ hd.ne') _)
  rw [ha, Nat.add_mul_div_left _ _ hm]
  have ht := (Nat.mod_modEq t 10).symm.mul_left (k * r ^ (k-1))
  have hsum := ht.add h10
  rw [add_zero] at hsum
  exact hsum.add_left (r ^ k / m)
