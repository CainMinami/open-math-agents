import OMAStatements.S_mo_223714_c2
import Mathlib

namespace Y1_223714
open OMA.S_mo_223714_c2

lemma two_le_rad {a b c : ℕ} (h : Triple a b c) : 2 ≤ rad (a * b * c) := by
  obtain ⟨ha, hb, -, rfl⟩ := h
  have hne : a * b * (a + b) ≠ 1 := by
    intro h1
    have := Nat.eq_one_of_mul_eq_one_left h1
    omega
  have h0 : a * b * (a + b) ≠ 0 := by positivity
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hne
  have : p ∣ rad (a * b * (a + b)) := Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨hp, hd, h0⟩)
  have hpos : 0 < rad (a * b * (a + b)) := Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
  exact hp.two_le.trans (Nat.le_of_dvd hpos this)

lemma cpos {a b c : ℕ} (h : Triple a b c) : (0 : ℝ) < c := by
  obtain ⟨ha, hb, -, rfl⟩ := h
  exact_mod_cast Nat.add_pos_left ha b

lemma explicit {K A : ℝ} (hK : 1 ≤ K) (h : Bound K A) {a b c : ℕ} (t : Triple a b c) :
    quality a b c ≤ A + Real.log K / Real.log 2 := by
  have hr : (2 : ℝ) ≤ rad (a * b * c) := by exact_mod_cast two_le_rad t
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : Real.log 2 ≤ Real.log (rad (a * b * c)) := Real.log_le_log (by norm_num) hr
  have hr0 : (0 : ℝ) < rad (a * b * c) := by linarith
  have h3 := Real.log_le_log (cpos t) (h a b c t)
  rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos hr0 A).ne', Real.log_rpow hr0] at h3
  have h4 : Real.log K ≤ Real.log K / Real.log 2 * Real.log (rad (a * b * c)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h2]
    exact mul_le_mul_of_nonneg_left hl (Real.log_nonneg hK)
  unfold quality
  rw [div_le_iff₀ (h2.trans_le hl)]
  linarith

lemma weaken {K A : ℝ} (h : Bound K A) : Bound (max K 1) A := fun a b c t =>
  (h a b c t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

lemma bdd {K A : ℝ} (h : Bound K A) : ∃ Q : ℝ, ∀ a b c, Triple a b c → quality a b c ≤ Q :=
  ⟨_, fun _ _ _ t => explicit (le_max_right K 1) (weaken h) t⟩

lemma family (n : ℕ) : ∃ a b c, Triple a b c ∧ n < c ∧ 1 < quality a b c := by
  obtain ⟨m, hm⟩ : 8 ∣ 9 ^ (n + 1) - 1 := by simpa using Nat.sub_dvd_pow_sub_pow 9 1 (n + 1)
  have h9 : 9 ≤ 9 ^ (n + 1) := by
    rw [pow_succ]; nlinarith [Nat.one_le_pow n 9 (by norm_num)]
  have t : Triple 1 (9 ^ (n + 1) - 1) (9 ^ (n + 1)) :=
    ⟨one_pos, by omega, Nat.coprime_one_left _, by omega⟩
  have hlt : n + 1 < 9 ^ (n + 1) := Nat.lt_pow_self (by norm_num)
  refine ⟨_, _, _, t, by omega, ?_⟩
  have h2 := two_le_rad t
  have hm0 : 6 * m ≠ 0 := by omega
  have hsub : (1 * (9 ^ (n + 1) - 1) * 9 ^ (n + 1)).primeFactors ⊆ (6 * m).primeFactors := by
    intro p hp
    obtain ⟨pp, hd, -⟩ := Nat.mem_primeFactors.1 hp
    refine Nat.mem_primeFactors.2 ⟨pp, ?_, hm0⟩
    rw [hm, one_mul] at hd
    rcases (Nat.Prime.dvd_mul pp).1 hd with h | h
    · rcases (Nat.Prime.dvd_mul pp).1 h with h | h
      · have : p ∣ 2 := pp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 by simpa using h)
        exact (this.trans (by norm_num : 2 ∣ 6)).trans (Dvd.intro _ rfl)
      · exact h.trans (Dvd.intro_left _ rfl)
    · have : p ∣ 3 := pp.dvd_of_dvd_pow (show p ∣ 3 ^ 2 by simpa using pp.dvd_of_dvd_pow h)
      exact (this.trans (by norm_num : 3 ∣ 6)).trans (Dvd.intro _ rfl)
  have hle : rad (1 * (9 ^ (n + 1) - 1) * 9 ^ (n + 1)) ≤ 6 * m := by
    have h1 : rad (1 * (9 ^ (n + 1) - 1) * 9 ^ (n + 1)) ∣ ∏ p ∈ (6 * m).primeFactors, p :=
      Finset.prod_dvd_prod_of_subset _ _ _ hsub
    exact Nat.le_of_dvd (by omega) (h1.trans (Nat.prod_primeFactors_dvd _))
  have hlt' : rad (1 * (9 ^ (n + 1) - 1) * 9 ^ (n + 1)) < 9 ^ (n + 1) := by omega
  have hr : (2 : ℝ) ≤ rad (1 * (9 ^ (n + 1) - 1) * 9 ^ (n + 1)) := by exact_mod_cast h2
  unfold quality
  rw [lt_div_iff₀ (Real.log_pos (by linarith)), one_mul]
  exact Real.log_lt_log (by linarith) (by exact_mod_cast hlt')

end Y1_223714

open OMA.S_mo_223714_c2 Y1_223714 in
theorem OMA.solution : type_of% @OMA.S_mo_223714_c2.main := by
  refine ⟨fun K A hK h a b c t => explicit hK h t, ?_, ⟨?_, ?_⟩, family⟩
  · intro h
    obtain ⟨K, hK⟩ := h 1 one_pos
    exact bdd hK
  · rintro ⟨Q, hQ⟩
    refine ⟨1, Q, fun a b c t => ?_⟩
    have hr : (2 : ℝ) ≤ rad (a * b * c) := by exact_mod_cast two_le_rad t
    have hl : 0 < Real.log (rad (a * b * c)) := Real.log_pos (by linarith)
    have h := hQ a b c t
    unfold quality at h
    rw [div_le_iff₀ hl] at h
    rw [one_mul, ← Real.log_le_log_iff (cpos t) (Real.rpow_pos_of_pos (by linarith) _),
      Real.log_rpow (by linarith)]
    exact h
  · rintro ⟨K, A, h⟩
    exact bdd h
