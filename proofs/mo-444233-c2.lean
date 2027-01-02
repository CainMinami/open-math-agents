import OMAStatements.S_mo_444233_c2
import Mathlib

namespace W4cMo444233

/-- Centered Bezout coefficients when `a ≥ 3`, `q ≠ 2`. -/
theorem strict_exists (a q : ℕ) (ha : 3 ≤ a) (hq : 0 < q) (hq2 : q ≠ 2)
    (hc : Nat.Coprime a q) :
    ∃ u v : ℤ,
      (-(q : ℤ) < 2*u ∧ 2*u < (q : ℤ)) ∧
      (-(a : ℤ) < 2*v ∧ 2*v < (a : ℤ)) ∧
      (a : ℤ)*u + (q : ℤ)*v = 1 := by
  have hcop : IsCoprime (a : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
  obtain ⟨x, y, hxy⟩ := hcop
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  set r := x % (q : ℤ) with hr
  have hr0 : 0 ≤ r := Int.emod_nonneg x hq'.ne'
  have hrq : r < q := Int.emod_lt_of_pos x hq'
  have hdiv : x = (q : ℤ) * (x / q) + r := (Int.mul_ediv_add_emod x q).symm
  -- a * r ≡ 1 mod q
  have key : (a : ℤ) * r + (q : ℤ) * (y + a * (x / q)) = 1 := by
    linear_combination hxy - (a : ℤ) * hdiv
  -- the centered representative u, with a Bezout partner w
  obtain ⟨u, w, hu1, hu2, huw⟩ : ∃ u w : ℤ, -(q : ℤ) ≤ 2*u ∧ 2*u < q ∧
      (a : ℤ)*u + (q : ℤ)*w = 1 := by
    by_cases h : 2 * r < q
    · exact ⟨r, y + a * (x / q), by omega, h, key⟩
    · refine ⟨r - q, y + a * (x / q) + a, by omega, by omega, ?_⟩
      linear_combination key
  -- strictness on the left: 2u = -q forces q = 2
  have hu1' : -(q : ℤ) < 2*u := by
    rcases hu1.lt_or_eq with h | h
    · exact h
    · exfalso
      -- q = -2u, so a*u - 2u*w = 1, so u ∣ 1
      have : u * ((a : ℤ) - 2 * w) = 1 := by linear_combination huw + w * h
      have hu : u = 1 ∨ u = -1 := Int.eq_one_or_neg_one_of_mul_eq_one this
      rcases hu with hu | hu <;> subst hu <;> omega
  refine ⟨u, w, ⟨hu1', hu2⟩, ⟨?_, ?_⟩, huw⟩
  · -- -a < 2w : multiply by q
    by_contra hcon
    push Not at hcon
    have h1 : (q : ℤ) * (2 * w) ≤ (q : ℤ) * (-(a : ℤ)) := mul_le_mul_of_nonneg_left hcon hq'.le
    have h2 : 2 * u ≤ (q : ℤ) - 1 := by omega
    have ha' : (3 : ℤ) ≤ a := by exact_mod_cast ha
    nlinarith
  · by_contra hcon
    push Not at hcon
    have h1 : (q : ℤ) * (a : ℤ) ≤ (q : ℤ) * (2 * w) := mul_le_mul_of_nonneg_left hcon hq'.le
    have h2 : -(q : ℤ) + 1 ≤ 2 * u := by omega
    have ha' : (3 : ℤ) ≤ a := by exact_mod_cast ha
    nlinarith

end W4cMo444233

open W4cMo444233 in
theorem OMA.solution : type_of% @OMA.S_mo_444233_c2.main := by
  intro a q ha hq hc
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨u, v, ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      have : v = 0 := by push_cast at h3 h4; omega
      subst this; push_cast at h5; omega
    · rintro rfl
      have : u = 0 := by push_cast at h1 h2; omega
      subst this; push_cast at h5; omega
    · rintro ⟨rfl, rfl⟩
      push_cast at *; omega
  · rintro ⟨h2a, h2q, h11⟩
    by_cases ha1 : a = 1
    · subst ha1
      have hq3 : 3 ≤ q := by omega
      refine ⟨1, 0, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> push_cast <;> omega
    · by_cases hq1 : q = 1
      · subst hq1
        have ha3 : 3 ≤ a := by omega
        refine ⟨0, 1, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> push_cast <;> omega
      · exact strict_exists a q (by omega) hq h2q hc
  · have ht : 0 < Nat.totient q := Nat.totient_pos.mpr hq
    have : a * a ^ (Nat.totient q - 1) = a ^ Nat.totient q := by
      rw [← pow_succ']; congr 1; omega
    rw [this]
    exact Nat.ModEq.pow_totient hc
