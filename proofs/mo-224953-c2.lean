import OMAStatements.S_mo_224953_c2
import Mathlib

namespace OMA_H_mo224953
open OMA.S_mo_224953_c2

theorem mlt {x y A B : ℕ} (h1 : x ≤ A) (h2 : y < B) (hA : 0 < A) : x * y < A * B := by
  nlinarith [Nat.mul_le_mul_right y h1]

/-- The pair (2, 3) is good: no products of two integers greater than 1 lie below (2 - 1)(3 - 1) = 2. -/
theorem good23 : Good 2 3 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro r s u v hr hs hu hv h1
  exfalso
  have h2 : 2 * 2 ≤ r * s := Nat.mul_le_mul hr hs
  norm_num at h1
  linarith

theorem rep_symm {a b n : ℕ} (h : Rep a b n) : Rep b a n := by
  obtain ⟨x, y, hx, hy, e⟩ := h
  exact ⟨y, x, hy, hx, by rw [← e]; ring⟩

theorem good_symm {a b : ℕ} (h : Good a b) : Good b a := by
  obtain ⟨ha, hb, hg, h⟩ := h
  refine ⟨hb, ha, by rwa [Nat.gcd_comm], ?_⟩
  intro r s u v hr hs hu hv h1 h2 h3 h4 h5 h6
  rw [mul_comm (b - 1) (a - 1)] at h1 h2 h3 h4 h5 h6
  have key := h r s u v hr hs hu hv h1 h2 h3 h4 h5 h6
  intro S hS T hT
  exact key ⟨hS.1, fun n hn => rep_symm (hS.2 n hn)⟩ ⟨hT.1, fun n hn => rep_symm (hT.2 n hn)⟩

/-- Two different sets among the three consist of representable numbers: the pair is not good.
Here (r, s, u, v) of the post is (R, S, T, U). -/
theorem bad_of (A B R S T U : ℕ) (hR : 1 < R) (hS : 1 < S) (hT : 1 < T) (hU : 1 < U)
    (h1 : R * S < A * B) (h2 : T * U < A * B) (h3 : R * T < A * B) (h4 : S * U < A * B)
    (h5 : R * U < A * B) (h6 : S * T < A * B)
    (r1 : Rep (A + 1) (B + 1) (R * S)) (r2 : Rep (A + 1) (B + 1) (T * U))
    (r3 : Rep (A + 1) (B + 1) (R * T)) (r4 : Rep (A + 1) (B + 1) (S * U))
    (hST : S ≠ T) (hRU : R ≠ U) : ¬ Good (A + 1) (B + 1) := by
  rintro ⟨_, _, _, h⟩
  have hs := h R S T U hR hS hT hU (by simpa using h1) (by simpa using h2) (by simpa using h3)
    (by simpa using h4) (by simpa using h5) (by simpa using h6)
  have e : ({R * S, T * U} : Set ℕ) = {R * T, S * U} := by
    refine hs ⟨by simp, ?_⟩ ⟨by simp, ?_⟩
    · intro n hn
      rcases hn with rfl | rfl
      · exact r1
      · exact r2
    · intro n hn
      rcases hn with rfl | rfl
      · exact r3
      · exact r4
  have hmem : R * S ∈ ({R * T, S * U} : Set ℕ) := by
    rw [← e]; simp
  rcases hmem with h | h
  · exact hST (Nat.eq_of_mul_eq_mul_left (by omega) h)
  · rw [mul_comm S U] at h
    exact hRU (Nat.eq_of_mul_eq_mul_right (by omega) h)

/-- First family: b = a + d with 2 d + 7 <= a; (r, s, u, v) = (a - d, a - 1, a - 2, a - 2 d). -/
theorem famB (d e a b : ℕ) (hd : 1 ≤ d) (ha : a = 2 * d + 6 + e + 1) (hb : b = 3 * d + 6 + e + 1) :
    ¬ Good a b := by
  subst ha hb
  refine bad_of (2 * d + 6 + e) (3 * d + 6 + e) (d + 7 + e) (2 * d + 6 + e) (2 * d + 5 + e) (7 + e)
    (by omega) (by omega) (by omega) (by omega)
    (mlt (by omega) (by omega) (by omega)) (mlt (by omega) (by omega) (by omega))
    (mlt (by omega) (by omega) (by omega)) (mlt (by omega) (by omega) (by omega))
    (mlt (by omega) (by omega) (by omega)) (mlt (by omega) (by omega) (by omega))
    ⟨d + 5 + e, 1, by omega, by omega, by ring⟩ ⟨1 + e, 4, by omega, by omega, by ring⟩
    ⟨d + 3 + e, 2, by omega, by omega, by ring⟩ ⟨4 + e, 2, by omega, by omega, by ring⟩
    (by omega) (by omega)

/-- Second family: b = a + d with 6 <= d <= a - 7; (r, s, u, v) = (d, a + 1, a + 2, 2 d). -/
theorem famA (k e a b : ℕ) (ha : a = 12 + k + e + 1) (hb : b = 18 + 2 * k + e + 1) :
    ¬ Good a b := by
  subst ha hb
  refine bad_of (12 + k + e) (18 + 2 * k + e) (6 + k) (14 + k + e) (15 + k + e) (12 + 2 * k)
    (by omega) (by omega) (by omega) (by omega)
    (mlt (by omega) (by omega) (by omega)) ?_
    (mlt (by omega) (by omega) (by omega)) ?_
    (mlt (by omega) (by omega) (by omega)) ?_
    ⟨5 + k, 1, by omega, by omega, by ring⟩ ⟨8 + 2 * k, 4, by omega, by omega, by ring⟩
    ⟨4 + k, 2, by omega, by omega, by ring⟩ ⟨10 + 2 * k, 2, by omega, by omega, by ring⟩
    (by omega) (by omega)
  · nlinarith [Nat.zero_le (k * e), Nat.zero_le (e * e), Nat.zero_le (k * k)]
  · nlinarith [Nat.zero_le (k * e), Nat.zero_le (e * e), Nat.zero_le (k * k)]
  · nlinarith [Nat.zero_le (k * e), Nat.zero_le (e * e), Nat.zero_le (k * k)]

/-- Third family: b = 2 a - c with 1 <= c <= 6; (r, s, u, v) = (a - 1, a + c, a + 2 c, a - 2). -/
theorem famC (m c a b : ℕ) (hc1 : 1 ≤ c) (hc : c ≤ 6) (ha : a = 23 + m + c + 1)
    (hb : b = 47 + 2 * m + c + 1) : ¬ Good a b := by
  subst ha hb
  refine bad_of (23 + m + c) (47 + 2 * m + c) (23 + m + c) (24 + m + 2 * c) (24 + m + 3 * c)
    (22 + m + c)
    (by omega) (by omega) (by omega) (by omega)
    (mlt (by omega) (by omega) (by omega)) ?_
    (mlt (by omega) (by omega) (by omega)) ?_
    (mlt (by omega) (by omega) (by omega)) ?_
    ⟨21 + m + 2 * c, 1, by omega, by omega, by ring⟩ ⟨14 + m + 3 * c, 4, by omega, by omega, by ring⟩
    ⟨19 + m + 3 * c, 2, by omega, by omega, by ring⟩ ⟨18 + m + 2 * c, 2, by omega, by omega, by ring⟩
    (by omega) (by omega)
  · rw [mul_comm]; exact mlt (by omega) (by omega) (by omega)
  · rw [mul_comm]; exact mlt (by omega) (by omega) (by omega)
  · nlinarith [Nat.mul_le_mul hc hc, Nat.mul_le_mul_left m hc, Nat.zero_le (m * m)]

/-- No pair with 30 <= a < b < 2 a is good. -/
theorem no_good (a b : ℕ) (ha : 30 ≤ a) (hab : a < b) (hb : b < 2 * a) : ¬ Good a b := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  by_cases h1 : 2 * d + 7 ≤ a
  · exact famB d (a - (2 * d + 7)) a (a + d) (by omega) (by omega) (by omega)
  · by_cases h2 : d + 7 ≤ a
    · exact famA (d - 6) (a - (d + 7)) a (a + d) (by omega) (by omega)
    · exact famC (d - 24) (a - d) a (a + d) (by omega) (by omega) (by omega) (by omega)

end OMA_H_mo224953

theorem OMA.solution : type_of% @OMA.S_mo_224953_c2.main := by
  refine ⟨⟨2, 3, OMA_H_mo224953.good23⟩, ?_⟩
  rintro ⟨L, hL⟩
  obtain ⟨a, b, ha1, ha2, hb1, hb2, hg⟩ := hL (max L 30) (le_max_left _ _)
  have h30 : 30 ≤ max L 30 := le_max_right _ _
  have hgcd : Nat.gcd a b = 1 := hg.2.2.1
  rcases lt_trichotomy a b with h | h | h
  · refine OMA_H_mo224953.no_good a b (by omega) h ?_ hg
    by_contra hcon
    have h2 : b = 2 * a := by omega
    rw [h2] at hgcd
    simp at hgcd
    omega
  · rw [h, Nat.gcd_self] at hgcd
    omega
  · refine OMA_H_mo224953.no_good b a (by omega) h ?_ (OMA_H_mo224953.good_symm hg)
    by_contra hcon
    have h2 : a = 2 * b := by omega
    rw [h2] at hgcd
    simp at hgcd
    omega
