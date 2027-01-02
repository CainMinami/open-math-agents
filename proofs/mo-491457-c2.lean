import OMAStatements.S_mo_491457_c2
import Mathlib

namespace MO491457C2
open OMA.S_mo_491457_c2

theorem dvd_iff (z : GaussianInt) :
    (2 * (1 + Zsqrtd.sqrtd) : GaussianInt) ∣ z - 1 ↔
      (4 : ℤ) ∣ z.re - 1 + z.im ∧ (4 : ℤ) ∣ z.im - z.re + 1 := by
  have h2 : (2 * (1 + Zsqrtd.sqrtd) : GaussianInt) = ⟨2, 2⟩ := by ext <;> simp
  rw [h2]
  constructor
  · rintro ⟨⟨x, y⟩, hw⟩
    have hr := congrArg Zsqrtd.re hw
    have hi := congrArg Zsqrtd.im hw
    simp at hr hi
    exact ⟨⟨x, by linarith⟩, ⟨y, by linarith⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    refine ⟨⟨x, y⟩, ?_⟩
    ext <;> simp <;> linarith

theorem norm_eq (z : GaussianInt) : z.norm = z.re ^ 2 + z.im ^ 2 := by
  rw [Zsqrtd.norm_def]; ring

theorem sq_le_one {k : ℤ} (h : k ^ 2 ≤ 1) : k = 0 ∨ k = 1 ∨ k = -1 := by
  have h1 : -1 ≤ k := by nlinarith
  have h2 : k ≤ 1 := by nlinarith
  omega

/-- Uniqueness of the representation of a prime as a sum of two squares, up to signs and order. -/
theorem rep (p a b c d : ℤ) (hp : Prime p) (h1 : a ^ 2 + b ^ 2 = p) (h2 : c ^ 2 + d ^ 2 = p) :
    (c = a ∧ d = b) ∨ (c = -a ∧ d = -b) ∨ (c = -b ∧ d = a) ∨ (c = b ∧ d = -a) ∨
    (c = a ∧ d = -b) ∨ (c = -a ∧ d = b) ∨ (c = b ∧ d = a) ∨ (c = -b ∧ d = -a) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hdiv : p ∣ (a * d - b * c) * (a * d + b * c) :=
    ⟨d ^ 2 - b ^ 2, by linear_combination d ^ 2 * h1 - b ^ 2 * h2⟩
  rcases hp.dvd_or_dvd hdiv with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hid : (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2 = p ^ 2 := by
      linear_combination (c ^ 2 + d ^ 2) * h1 + p * h2
    have hk2 : k ^ 2 ≤ 1 := by
      have h0 : (p * k) ^ 2 ≤ p ^ 2 := by rw [← hk]; nlinarith [sq_nonneg (a * c + b * d)]
      have : p ^ 2 * k ^ 2 ≤ p ^ 2 * 1 := by nlinarith
      exact le_of_mul_le_mul_left this (by positivity)
    rcases sq_le_one hk2 with rfl | rfl | rfl
    · have hs : (a * c + b * d) ^ 2 = p ^ 2 := by rw [mul_zero] at hk; nlinarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hs | hs
      · have hc : c * p = a * p := by linear_combination a * hs - b * hk - c * h1
        have hd : d * p = b * p := by linear_combination b * hs + a * hk - d * h1
        left; exact ⟨mul_right_cancel₀ hp0 hc, mul_right_cancel₀ hp0 hd⟩
      · have hc : c * p = -a * p := by linear_combination a * hs - b * hk - c * h1
        have hd : d * p = -b * p := by linear_combination b * hs + a * hk - d * h1
        right; left; exact ⟨mul_right_cancel₀ hp0 hc, mul_right_cancel₀ hp0 hd⟩
    · have hs : a * c + b * d = 0 := by
        have : (a * c + b * d) ^ 2 = 0 := by rw [mul_one] at hk; nlinarith
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      have hd : d * p = a * p := by linear_combination b * hs + a * hk - d * h1
      have hc : c * p = -b * p := by linear_combination a * hs - b * hk - c * h1
      right; right; left; exact ⟨mul_right_cancel₀ hp0 hc, mul_right_cancel₀ hp0 hd⟩
    · have hs : a * c + b * d = 0 := by
        have : (a * c + b * d) ^ 2 = 0 := by nlinarith
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      have hd : d * p = -a * p := by linear_combination b * hs + a * hk - d * h1
      have hc : c * p = b * p := by linear_combination a * hs - b * hk - c * h1
      right; right; right; left; exact ⟨mul_right_cancel₀ hp0 hc, mul_right_cancel₀ hp0 hd⟩
  · have hid : (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 = p ^ 2 := by
      linear_combination (c ^ 2 + d ^ 2) * h1 + p * h2
    have hk2 : k ^ 2 ≤ 1 := by
      have h0 : (p * k) ^ 2 ≤ p ^ 2 := by rw [← hk]; nlinarith [sq_nonneg (a * c - b * d)]
      have : p ^ 2 * k ^ 2 ≤ p ^ 2 * 1 := by nlinarith
      exact le_of_mul_le_mul_left this (by positivity)
    rcases sq_le_one hk2 with rfl | rfl | rfl
    · have hs : (a * c - b * d) ^ 2 = p ^ 2 := by rw [mul_zero] at hk; nlinarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hs | hs
      · have hc : c * p = a * p := by linear_combination a * hs + b * hk - c * h1
        have hd : d * p = -b * p := by linear_combination a * hk - b * hs - d * h1
        right; right; right; right; left
        exact ⟨mul_right_cancel₀ hp0 hc, mul_right_cancel₀ hp0 hd⟩
      · have hc : c * p = -a * p := by linear_combination a * hs + b * hk - c * h1
        have hd : d * p = b * p := by linear_combination a * hk - b * hs - d * h1
        right; right; right; right; right; left
        exact ⟨mul_right_cancel₀ hp0 hc, mul_right_cancel₀ hp0 hd⟩
    · have hs : a * c - b * d = 0 := by
        have : (a * c - b * d) ^ 2 = 0 := by rw [mul_one] at hk; nlinarith
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      have hd : d * p = a * p := by linear_combination a * hk - b * hs - d * h1
      have hc : c * p = b * p := by linear_combination a * hs + b * hk - c * h1
      right; right; right; right; right; right; left
      exact ⟨mul_right_cancel₀ hp0 hc, mul_right_cancel₀ hp0 hd⟩
    · have hs : a * c - b * d = 0 := by
        have : (a * c - b * d) ^ 2 = 0 := by nlinarith
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      have hd : d * p = -a * p := by linear_combination a * hk - b * hs - d * h1
      have hc : c * p = -b * p := by linear_combination a * hs + b * hk - c * h1
      right; right; right; right; right; right; right
      exact ⟨mul_right_cancel₀ hp0 hc, mul_right_cancel₀ hp0 hd⟩

end MO491457C2

theorem OMA.solution : type_of% @OMA.S_mo_491457_c2.main := by
  intro p hp hp4
  have hf : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have habZ : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = p := by exact_mod_cast hab
  -- an odd c and an even d with c² + d² = p and 4 ∣ c - 1 + d
  obtain ⟨c, d, hcd, hc, hd, h4⟩ : ∃ c d : ℤ, c ^ 2 + d ^ 2 = p ∧ c % 2 = 1 ∧ d % 2 = 0 ∧
      4 ∣ c - 1 + d := by
    have key : ∀ x y : ℤ, x ^ 2 + y ^ 2 = p → x % 2 = 1 → y % 2 = 0 →
        ∃ c d : ℤ, c ^ 2 + d ^ 2 = p ∧ c % 2 = 1 ∧ d % 2 = 0 ∧ 4 ∣ c - 1 + d := by
      intro x y hxy hx hy
      by_cases h : (4 : ℤ) ∣ x - 1 + y
      · exact ⟨x, y, hxy, hx, hy, h⟩
      · refine ⟨-x, y, by rw [neg_sq]; exact hxy, by omega, hy, by omega⟩
    have hpar : ((a : ℤ) % 2 = 1 ∧ (b : ℤ) % 2 = 0) ∨ ((b : ℤ) % 2 = 1 ∧ (a : ℤ) % 2 = 0) := by
      have hp' : (p : ℤ) % 4 = 1 := by exact_mod_cast hp4
      rcases Int.emod_two_eq_zero_or_one (a : ℤ) with ha | ha <;>
        rcases Int.emod_two_eq_zero_or_one (b : ℤ) with hb | hb
      · exfalso
        obtain ⟨u, hu⟩ : (2 : ℤ) ∣ a := Int.dvd_of_emod_eq_zero ha
        obtain ⟨v, hv⟩ : (2 : ℤ) ∣ b := Int.dvd_of_emod_eq_zero hb
        have hw : (p : ℤ) = 4 * (u ^ 2 + v ^ 2) := by rw [← habZ, hu, hv]; ring
        generalize u ^ 2 + v ^ 2 = w at hw
        omega
      · right; exact ⟨hb, ha⟩
      · left; exact ⟨ha, hb⟩
      · exfalso
        have hu : (a : ℤ) = 2 * ((a : ℤ) / 2) + 1 := by omega
        have hv : (b : ℤ) = 2 * ((b : ℤ) / 2) + 1 := by omega
        rw [hu, hv] at habZ
        ring_nf at habZ
        omega
    rcases hpar with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact key a b habZ ha hb
    · exact key b a (by linarith) hb ha
  have hd0 : d ≠ 0 := by
    rintro rfl
    have h1 : c.natAbs * c.natAbs = p := by
      have : ((c.natAbs : ℤ)) ^ 2 = p := by rw [Int.natAbs_sq]; linarith
      have : ((c.natAbs * c.natAbs : ℕ) : ℤ) = p := by
        push_cast; rw [abs_mul_abs_self]; nlinarith
      exact_mod_cast this
    have hp2 := hp
    rw [← h1] at hp2
    rcases Nat.prime_mul_iff.mp hp2 with ⟨_, h⟩ | ⟨_, h⟩ <;>
      · rw [h] at h1; rw [← h1] at hp; exact Nat.not_prime_one hp
  refine ⟨⟨c, d⟩, ?_, ?_, ?_⟩
  · intro h
    have := congrArg Zsqrtd.im h
    simp at this
    omega
  · ext z
    simp only [OMA.S_mo_491457_c2.selected, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      MO491457C2.dvd_iff, MO491457C2.norm_eq]
    constructor
    · rintro ⟨hn, h1, h2⟩
      rcases MO491457C2.rep p c d z.re z.im hpZ hcd hn with
        ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
      · left; ext <;> simp [e1, e2]
      · exfalso; rw [e1, e2] at h1 h2; omega
      · exfalso; rw [e1, e2] at h1 h2; omega
      · exfalso; rw [e1, e2] at h1 h2; omega
      · right; ext <;> simp [e1, e2]
      · exfalso; rw [e1, e2] at h1 h2; omega
      · exfalso; rw [e1, e2] at h1 h2; omega
      · exfalso; rw [e1, e2] at h1 h2; omega
    · rintro (rfl | rfl)
      · simp only
        refine ⟨hcd, h4, by omega⟩
      · simp only [Zsqrtd.re_star, Zsqrtd.im_star]
        refine ⟨by rw [neg_sq]; exact hcd, by omega, by omega⟩
  · rw [← Zsqrtd.norm_conj (⟨c, d⟩ - 1 : GaussianInt), star_sub, star_one]
