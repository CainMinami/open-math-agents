import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
Idea: suppose `A^4 + B^p = C^p` with `p ≥ 3` prime in the given ranges.  Then `C > B`; with
`d = C - B ≥ 1` the identity `C^p - B^p = (C - B) * ∑ i < p, B^i * C^(p-1-i)` gives
`d ∣ A^4` and `d^p ≤ A^4` (the sum is at least `C^(p-1)`), while `2^(p-1) ≤ A^4 ≤ 450^4` gives
`p ≤ 36`, so `p ∈ {3, 5, 7, 11, 13, 17, 19, 23, 29, 31}`.
For fixed `A, p, d` the function `b ↦ (b + d)^p - b^p` is strictly increasing, so there is at
most one root `B`; a bit search for the largest `b < 2^20` with `(b + d)^p - b^p ≤ A^4` finds it
(any root obeys `3 * B^2 ≤ (B + d)^p - B^p = A^4`).  The three parity cases give either `A` odd
(then `A^4` is odd, so `d` is odd) or `A` even and `B ≡ C (mod 16)` (so `16 ∣ d`).
The kernel sweeps over those `d` for each `A` in (300, 450] and each of the ten primes: for every
such `(A, p, d)` with `d ∣ A^4`, either there is no root `B`, or the unique root has
`Nat.gcd A B > 1`.  Both contradict `Nat.gcd A B = 1`.  So no `(A, B, C, p)` meets all the
hypotheses and `A^4 + B^p ≠ C^p` holds vacuously; the ranges are really met (hundreds of
candidate `(A, p, d)` triples with `d ∣ A^4` are examined), so this is a finite computation.
-/

open Finset

namespace Aux

/-- `C^p - B^p = (C - B) * ∑ i < p, B^i C^(p-1-i)` for `B ≤ C` -/
lemma geom_id (B C p : ℕ) (hBC : B ≤ C) :
    C ^ p - B ^ p = (C - B) * ∑ i ∈ Finset.range p, B ^ i * C ^ (p - 1 - i) := by
  have h := geom_sum₂_mul_of_le (x := B) (y := C) hBC p
  rw [← h, mul_comm]

/-- the same with `C = B + d` -/
lemma g_eq (B d p : ℕ) (hd : 1 ≤ d) :
    (B + d) ^ p - B ^ p = d * ∑ i ∈ Finset.range p, B ^ i * (B + d) ^ (p - 1 - i) := by
  have h := geom_sum₂_mul_of_le (x := B) (y := B + d) (by omega) p
  rw [Nat.add_sub_cancel_left] at h
  rw [← h, mul_comm]

/-- `b ↦ (b + d)^p - b^p` is strictly increasing for `p ≥ 3`, `d ≥ 1` -/
lemma g_strict (p d : ℕ) (hp : 3 ≤ p) (hd : 1 ≤ d) {x y : ℕ} (hxy : x < y) :
    (x + d) ^ p - x ^ p < (y + d) ^ p - y ^ p := by
  rw [g_eq x d p hd, g_eq y d p hd]
  apply Nat.mul_lt_mul_of_pos_left _ hd
  apply Finset.sum_lt_sum
  · intro i _
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) i)
      (Nat.pow_le_pow_left (by omega) (p - 1 - i))
  · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [pow_zero, one_mul]
    exact Nat.pow_lt_pow_left (by omega : x + d < y + d) (by omega : p - 1 ≠ 0)

/-- `3 * b^2 ≤ (b + d)^p - b^p` for `p ≥ 3`, `d ≥ 1` -/
lemma g_ge (p d b : ℕ) (hp : 3 ≤ p) (hd : 1 ≤ d) :
    3 * b ^ 2 ≤ (b + d) ^ p - b ^ p := by
  rw [g_eq b d p hd]
  have hterm : ∀ i ∈ Finset.range p,
      b ^ (p - 1) ≤ b ^ i * (b + d) ^ (p - 1 - i) := by
    intro i hi
    have hi' : i < p := Finset.mem_range.mp hi
    have h1 : b ^ i * b ^ (p - 1 - i) = b ^ (p - 1) := by
      rw [← pow_add]
      congr 1
      omega
    calc b ^ (p - 1) = b ^ i * b ^ (p - 1 - i) := h1.symm
      _ ≤ b ^ i * (b + d) ^ (p - 1 - i) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) (p - 1 - i))
  have hsum : p * b ^ (p - 1) ≤ ∑ i ∈ Finset.range p, b ^ i * (b + d) ^ (p - 1 - i) := by
    have := Finset.sum_le_sum hterm
    simpa [Finset.sum_const, Finset.card_range, smul_eq_mul] using this
  have h2 : b ^ 2 ≤ b ^ (p - 1) := by
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      simp
    · exact Nat.pow_le_pow_right hb (by omega)
  have h3 : 3 * b ^ 2 ≤ p * b ^ (p - 1) :=
    le_trans (Nat.mul_le_mul_left 3 h2) (Nat.mul_le_mul_right _ (by omega))
  calc 3 * b ^ 2 = 1 * (3 * b ^ 2) := by rw [one_mul]
    _ ≤ 1 * (p * b ^ (p - 1)) := Nat.mul_le_mul_left 1 h3
    _ ≤ d * (p * b ^ (p - 1)) := Nat.mul_le_mul_right _ hd
    _ ≤ d * ∑ i ∈ Finset.range p, b ^ i * (b + d) ^ (p - 1 - i) :=
      Nat.mul_le_mul_left _ hsum

/-- bit search: starting at `b`, add `2^k` step by step while `f` stays at most `N` -/
def bitsearch (f : ℕ → ℕ) (N : ℕ) : ℕ → ℕ → ℕ
  | 0, b => b
  | k + 1, b => if f (b + 2 ^ k) ≤ N then bitsearch f N k (b + 2 ^ k) else bitsearch f N k b

/-- if `f` is strictly increasing and `f x = N`, the bit search from `0` finds `x` -/
lemma bitsearch_spec {f : ℕ → ℕ} (hf : ∀ x y, x < y → f x < f y) {N : ℕ} :
    ∀ (K b x : ℕ), b ≤ x → x < b + 2 ^ K → f b ≤ N → f x = N → bitsearch f N K b = x := by
  intro K
  induction K with
  | zero =>
    intro b x hbx hx _ _
    have : x = b := by
      have h1 : x < b + 1 := hx
      omega
    subst this
    rfl
  | succ k ih =>
    intro b x hbx hx hb hxN
    show (if f (b + 2 ^ k) ≤ N then bitsearch f N k (b + 2 ^ k) else bitsearch f N k b) = x
    by_cases hc : f (b + 2 ^ k) ≤ N
    · rw [if_pos hc]
      have hxge : b + 2 ^ k ≤ x := by
        by_contra hcon
        have hlt : x < b + 2 ^ k := by omega
        have h := hf x (b + 2 ^ k) hlt
        omega
      exact ih (b + 2 ^ k) x hxge (by omega) hc hxN
    · rw [if_neg hc]
      have hxlt : x < b + 2 ^ k := by
        by_contra hcon
        have hle : b + 2 ^ k ≤ x := by omega
        rcases Nat.lt_or_eq_of_le hle with hlt | heq
        · have h := hf (b + 2 ^ k) x hlt
          rw [hxN] at h
          exact hc (le_of_lt h)
        · rw [← heq] at hxN
          exact hc (le_of_eq hxN)
      exact ih b x hbx hxlt hb hxN

/-- one candidate: either no root `b < 2^20` of `(b + d)^p - b^p = A^4`, or the unique root
shares a factor with `A` -/
def rootOK (A p d : ℕ) : Bool :=
  let A4 := A ^ 4
  let b := bitsearch (fun x => (x + d) ^ p - x ^ p) A4 20 0
  (!(Nat.beq ((b + d) ^ p - b ^ p) A4)) || Nat.ble 2 (Nat.gcd A b)

/-- check `d, d + m, ..., d + m * (k-1)` for `A ^ 4` -/
def dloop (A A4 p m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, d => (!(Nat.beq (A4 % d) 0) || rootOK A p d) && dloop A A4 p m k (d + m)

/-- check `A, A + 2, ..., A + 2 * (n-1)` -/
def aloop (p m d0 kd : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, A => dloop A (A ^ 4) p m kd d0 && aloop p m d0 kd n (A + 2)

theorem chk3odd : aloop 3 2 1 1724 75 301 = true := by decide +kernel
theorem chk3even : aloop 3 16 16 215 75 302 = true := by decide +kernel
theorem chk5odd : aloop 5 2 1 66 75 301 = true := by decide +kernel
theorem chk5even : aloop 5 16 16 8 75 302 = true := by decide +kernel
theorem chk7odd : aloop 7 2 1 16 75 301 = true := by decide +kernel
theorem chk7even : aloop 7 16 16 2 75 302 = true := by decide +kernel
theorem chk11odd : aloop 11 2 1 5 75 301 = true := by decide +kernel
theorem chk13odd : aloop 13 2 1 3 75 301 = true := by decide +kernel
theorem chk17odd : aloop 17 2 1 2 75 301 = true := by decide +kernel
theorem chk19odd : aloop 19 2 1 2 75 301 = true := by decide +kernel
theorem chk23odd : aloop 23 2 1 1 75 301 = true := by decide +kernel
theorem chk29odd : aloop 29 2 1 1 75 301 = true := by decide +kernel
theorem chk31odd : aloop 31 2 1 1 75 301 = true := by decide +kernel

lemma dloop_spec (A A4 p m : ℕ) :
    ∀ (k d : ℕ), dloop A A4 p m k d = true →
      ∀ i < k, A4 % (d + m * i) = 0 → rootOK A p (d + m * i) = true := by
  intro k
  induction k with
  | zero =>
    intro d _ i hi
    omega
  | succ k ih =>
    intro d h i hi hdiv
    have hsplit : dloop A A4 p m (k + 1) d =
        ((!(Nat.beq (A4 % d) 0) || rootOK A p d) && dloop A A4 p m k (d + m)) := rfl
    rw [hsplit] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases Nat.eq_zero_or_pos i with hi0 | hipos
    · subst hi0
      simp only [zero_add, mul_zero, add_zero] at hdiv ⊢
      have hbeq : Nat.beq (A4 % d) 0 = true := by
        rw [Nat.beq_eq]
        exact hdiv
      simp only [hbeq, Bool.not_true, Bool.false_or] at h1
      exact h1
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hj : j < k := by omega
      have hdiv' : A4 % ((d + m) + m * j) = 0 := by
        rw [show (d + m) + m * j = d + m * (j + 1) by ring]
        exact hdiv
      have hres := ih (d + m) h2 j hj hdiv'
      rw [show d + m * (j + 1) = (d + m) + m * j by ring]
      exact hres

lemma aloop_spec (p m d0 kd : ℕ) :
    ∀ (n A : ℕ), aloop p m d0 kd n A = true →
      ∀ j < n, dloop (A + 2 * j) ((A + 2 * j) ^ 4) p m kd d0 = true := by
  intro n
  induction n with
  | zero =>
    intro A _ j hj
    omega
  | succ n ih =>
    intro A h j hj
    have hsplit : aloop p m d0 kd (n + 1) A =
        (dloop A (A ^ 4) p m kd d0 && aloop p m d0 kd n (A + 2)) := rfl
    rw [hsplit] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · subst hj0
      simpa using h1
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hi : i < n := by omega
      have hres := ih (A + 2) h2 i hi
      rw [show A + 2 * (i + 1) = A + 2 + 2 * i by ring]
      exact hres

/-- no `B ≥ 1` with `(B + d)^p - B^p = A^4` and `Nat.gcd A B = 1` can pass `rootOK` -/
lemma rootOK_false {A B p d : ℕ} (hd : 1 ≤ d) (hp : 3 ≤ p) (hB : 1 ≤ B)
    (hB20 : B < 2 ^ 20) (hdp : d ^ p ≤ A ^ 4)
    (hroot : (B + d) ^ p - B ^ p = A ^ 4) (hcop : Nat.gcd A B = 1) :
    rootOK A p d = false := by
  have hf : ∀ x y : ℕ, x < y → (fun x => (x + d) ^ p - x ^ p) x <
      (fun x => (x + d) ^ p - x ^ p) y := fun x y h => g_strict p d hp hd h
  have hb : bitsearch (fun x => (x + d) ^ p - x ^ p) (A ^ 4) 20 0 = B :=
    bitsearch_spec hf 20 0 B (by omega) (by omega)
      (by rw [zero_add, zero_pow (by omega : p ≠ 0), Nat.sub_zero]; exact hdp) hroot
  have h1 : (!(Nat.beq ((B + d) ^ p - B ^ p) (A ^ 4))) = false := by
    have hbeq : Nat.beq ((B + d) ^ p - B ^ p) (A ^ 4) = true := by
      rw [Nat.beq_eq]
      exact hroot
    rw [hbeq]
    rfl
  have h2 : Nat.ble 2 (Nat.gcd A B) = false := by
    cases h : Nat.ble 2 (Nat.gcd A B) with
    | false => rfl
    | true =>
      rw [Nat.ble_eq] at h
      omega
  unfold rootOK
  dsimp only
  rw [hb, h1, h2]
  rfl

/-- the even class: `A = 302 + 2j`, `16 ∣ d` -/
lemma kill_even (p kd A B d : ℕ) (hA1 : 302 ≤ A) (hA2 : A ≤ 450) (hAp : A % 2 = 0)
    (hchk : aloop p 16 16 kd 75 302 = true) (hB1 : 1 ≤ B) (hd1 : 1 ≤ d) (hp3 : 3 ≤ p)
    (hB20 : B < 2 ^ 20) (hdvd : d ∣ A ^ 4) (hdp : d ^ p ≤ A ^ 4) (h16 : 16 ∣ d)
    (hdle : d ≤ 16 * kd) (hroot : (B + d) ^ p - B ^ p = A ^ 4) (hcop : Nat.gcd A B = 1) :
    False := by
  have hj : (A - 302) / 2 < 75 := by omega
  have hAeq : A = 302 + 2 * ((A - 302) / 2) := by omega
  have hdl := aloop_spec p 16 16 kd 75 302 hchk ((A - 302) / 2) hj
  rw [← hAeq] at hdl
  obtain ⟨i, hdi⟩ : ∃ i, d = 16 + 16 * i := by
    obtain ⟨k, hk⟩ := h16
    exact ⟨k - 1, by omega⟩
  have hi : i < kd := by omega
  have hro := dloop_spec A (A ^ 4) p 16 kd 16 hdl i hi (by
    rw [← hdi]
    exact Nat.mod_eq_zero_of_dvd hdvd)
  rw [← hdi] at hro
  have hf := rootOK_false hd1 hp3 hB1 hB20 hdp hroot hcop
  rw [hf] at hro
  exact absurd hro (by decide)

/-- the odd classes: `A = 301 + 2j`, `d` odd -/
lemma kill_odd (p kd A B d : ℕ) (hA1 : 301 ≤ A) (hA2 : A ≤ 450) (hAp : A % 2 = 1)
    (hchk : aloop p 2 1 kd 75 301 = true) (hB1 : 1 ≤ B) (hd1 : 1 ≤ d) (hp3 : 3 ≤ p)
    (hB20 : B < 2 ^ 20) (hdvd : d ∣ A ^ 4) (hdp : d ^ p ≤ A ^ 4) (hdodd : d % 2 = 1)
    (hdlt : d < 2 * kd) (hroot : (B + d) ^ p - B ^ p = A ^ 4) (hcop : Nat.gcd A B = 1) :
    False := by
  have hj : (A - 301) / 2 < 75 := by omega
  have hAeq : A = 301 + 2 * ((A - 301) / 2) := by omega
  have hdl := aloop_spec p 2 1 kd 75 301 hchk ((A - 301) / 2) hj
  rw [← hAeq] at hdl
  obtain ⟨i, hdi⟩ : ∃ i, d = 1 + 2 * i := ⟨d / 2, by omega⟩
  have hi : i < kd := by omega
  have hro := dloop_spec A (A ^ 4) p 2 kd 1 hdl i hi (by
    rw [← hdi]
    exact Nat.mod_eq_zero_of_dvd hdvd)
  rw [← hdi] at hro
  have hf := rootOK_false hd1 hp3 hB1 hB20 hdp hroot hcop
  rw [hf] at hro
  exact absurd hro (by decide)

/-- the two odd parity classes: `A` odd, `d` odd -/
lemma odd_case (A B d p : ℕ) (hA1 : 301 ≤ A) (hA2 : A ≤ 450) (hB0 : 1 ≤ B) (hd0 : 1 ≤ d)
    (hp2 : 2 < p) (hB20 : B < 2 ^ 20) (hdvd : d ∣ A ^ 4) (hdp : d ^ p ≤ A ^ 4)
    (hroot : (B + d) ^ p - B ^ p = A ^ 4) (hcop : Nat.gcd A B = 1)
    (hp_cases : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨
      p = 29 ∨ p = 31) (hAo : Odd A) : False := by
  have hA4le : A ^ 4 ≤ 450 ^ 4 := Nat.pow_le_pow_left hA2 4
  obtain ⟨ka, hka⟩ := hAo
  have hAp : A % 2 = 1 := by omega
  have hdodd : d % 2 = 1 := by
    have hA4 : A ^ 4 % 2 = 1 := by
      have h := Nat.pow_mod A 4 2
      rw [hAp] at h
      rw [h]
    rcases (by omega : d % 2 = 0 ∨ d % 2 = 1) with h0 | h1
    · exfalso
      have hd2 : 2 ∣ d := Nat.dvd_of_mod_eq_zero h0
      have h2 : 2 ∣ A ^ 4 := dvd_trans hd2 hdvd
      have h3 := Nat.mod_eq_zero_of_dvd h2
      omega
    · exact h1
  rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hb : d ≤ 3448 := by
      by_contra hcon
      have h1 : 3449 ≤ d := by omega
      have h2 : 3449 ^ 3 ≤ d ^ 3 := Nat.pow_le_pow_left h1 3
      have h3 : 3449 ^ 3 ≤ A ^ 4 := le_trans h2 hdp
      have h4 : 3449 ^ 3 ≤ 450 ^ 4 := le_trans h3 hA4le
      norm_num at h4
    exact kill_odd 3 1724 A B d hA1 hA2 hAp chk3odd hB0 hd0 (by omega) hB20 hdvd hdp hdodd
      (by omega) hroot hcop
  · have hb : d ≤ 132 := by
      by_contra hcon
      have h1 : 133 ≤ d := by omega
      have h2 : 133 ^ 5 ≤ d ^ 5 := Nat.pow_le_pow_left h1 5
      have h3 : 133 ^ 5 ≤ A ^ 4 := le_trans h2 hdp
      have h4 : 133 ^ 5 ≤ 450 ^ 4 := le_trans h3 hA4le
      norm_num at h4
    exact kill_odd 5 66 A B d hA1 hA2 hAp chk5odd hB0 hd0 (by omega) hB20 hdvd hdp hdodd
      (by omega) hroot hcop
  · have hb : d ≤ 32 := by
      by_contra hcon
      have h1 : 33 ≤ d := by omega
      have h2 : 33 ^ 7 ≤ d ^ 7 := Nat.pow_le_pow_left h1 7
      have h3 : 33 ^ 7 ≤ A ^ 4 := le_trans h2 hdp
      have h4 : 33 ^ 7 ≤ 450 ^ 4 := le_trans h3 hA4le
      norm_num at h4
    exact kill_odd 7 16 A B d hA1 hA2 hAp chk7odd hB0 hd0 (by omega) hB20 hdvd hdp hdodd
      (by omega) hroot hcop
  · have hb : d ≤ 9 := by
      by_contra hcon
      have h1 : 10 ≤ d := by omega
      have h2 : 10 ^ 11 ≤ d ^ 11 := Nat.pow_le_pow_left h1 11
      have h3 : 10 ^ 11 ≤ A ^ 4 := le_trans h2 hdp
      have h4 : 10 ^ 11 ≤ 450 ^ 4 := le_trans h3 hA4le
      norm_num at h4
    exact kill_odd 11 5 A B d hA1 hA2 hAp chk11odd hB0 hd0 (by omega) hB20 hdvd hdp hdodd
      (by omega) hroot hcop
  · have hb : d ≤ 5 := by
      by_contra hcon
      have h1 : 7 ≤ d := by omega
      have h2 : 7 ^ 13 ≤ d ^ 13 := Nat.pow_le_pow_left h1 13
      have h3 : 7 ^ 13 ≤ A ^ 4 := le_trans h2 hdp
      have h4 : 7 ^ 13 ≤ 450 ^ 4 := le_trans h3 hA4le
      norm_num at h4
    exact kill_odd 13 3 A B d hA1 hA2 hAp chk13odd hB0 hd0 (by omega) hB20 hdvd hdp hdodd
      (by omega) hroot hcop
  · have hb : d ≤ 3 := by
      by_contra hcon
      have h1 : 5 ≤ d := by omega
      have h2 : 5 ^ 17 ≤ d ^ 17 := Nat.pow_le_pow_left h1 17
      have h3 : 5 ^ 17 ≤ A ^ 4 := le_trans h2 hdp
      have h4 : 5 ^ 17 ≤ 450 ^ 4 := le_trans h3 hA4le
      norm_num at h4
    exact kill_odd 17 2 A B d hA1 hA2 hAp chk17odd hB0 hd0 (by omega) hB20 hdvd hdp hdodd
      (by omega) hroot hcop
  · have hb : d ≤ 3 := by
      by_contra hcon
      have h1 : 5 ≤ d := by omega
      have h2 : 5 ^ 19 ≤ d ^ 19 := Nat.pow_le_pow_left h1 19
      have h3 : 5 ^ 19 ≤ A ^ 4 := le_trans h2 hdp
      have h4 : 5 ^ 19 ≤ 450 ^ 4 := le_trans h3 hA4le
      norm_num at h4
    exact kill_odd 19 2 A B d hA1 hA2 hAp chk19odd hB0 hd0 (by omega) hB20 hdvd hdp hdodd
      (by omega) hroot hcop
  · have hb : d ≤ 1 := by
      by_contra hcon
      have h1 : 3 ≤ d := by omega
      have h2 : 3 ^ 23 ≤ d ^ 23 := Nat.pow_le_pow_left h1 23
      have h3 : 3 ^ 23 ≤ A ^ 4 := le_trans h2 hdp
      have h4 : 3 ^ 23 ≤ 450 ^ 4 := le_trans h3 hA4le
      norm_num at h4
    exact kill_odd 23 1 A B d hA1 hA2 hAp chk23odd hB0 hd0 (by omega) hB20 hdvd hdp hdodd
      (by omega) hroot hcop
  · have hb : d ≤ 1 := by
      by_contra hcon
      have h1 : 3 ≤ d := by omega
      have h2 : 3 ^ 29 ≤ d ^ 29 := Nat.pow_le_pow_left h1 29
      have h3 : 3 ^ 29 ≤ A ^ 4 := le_trans h2 hdp
      have h4 : 3 ^ 29 ≤ 450 ^ 4 := le_trans h3 hA4le
      norm_num at h4
    exact kill_odd 29 1 A B d hA1 hA2 hAp chk29odd hB0 hd0 (by omega) hB20 hdvd hdp hdodd
      (by omega) hroot hcop
  · have hb : d ≤ 1 := by
      by_contra hcon
      have h1 : 3 ≤ d := by omega
      have h2 : 3 ^ 31 ≤ d ^ 31 := Nat.pow_le_pow_left h1 31
      have h3 : 3 ^ 31 ≤ A ^ 4 := le_trans h2 hdp
      have h4 : 3 ^ 31 ≤ 450 ^ 4 := le_trans h3 hA4le
      norm_num at h4
    exact kill_odd 31 1 A B d hA1 hA2 hAp chk31odd hB0 hd0 (by omega) hB20 hdvd hdp hdodd
      (by omega) hroot hcop

/-- primes `p` with `2 < p ≤ 36` -/
lemma prime_le_36 (p : ℕ) (hp : p.Prime) (h2 : 2 < p) (h36 : p ≤ 36) :
    p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨
      p = 31 := by
  have hp' := hp
  have h3 : 3 ≤ p := by omega
  interval_cases p
  · exact Or.inl rfl
  · exact absurd hp' (by norm_num)
  · exact Or.inr (Or.inl rfl)
  · exact absurd hp' (by norm_num)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact absurd hp' (by norm_num)
  · exact absurd hp' (by norm_num)
  · exact absurd hp' (by norm_num)
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact absurd hp' (by norm_num)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact absurd hp' (by norm_num)
  · exact absurd hp' (by norm_num)
  · exact absurd hp' (by norm_num)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact absurd hp' (by norm_num)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact absurd hp' (by norm_num)
  · exact absurd hp' (by norm_num)
  · exact absurd hp' (by norm_num)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  · exact absurd hp' (by norm_num)
  · exact absurd hp' (by norm_num)
  · exact absurd hp' (by norm_num)
  · exact absurd hp' (by norm_num)
  · exact absurd hp' (by norm_num)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  · exact absurd hp' (by norm_num)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
  · exact absurd hp' (by norm_num)
  · exact absurd hp' (by norm_num)
  · exact absurd hp' (by norm_num)
  · exact absurd hp' (by norm_num)
  · exact absurd hp' (by norm_num)

end Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro A B C p hA1 hA2 hA0 hB0 hC0 hp2 hp hcop hcopC hC2 hpar hAeven hBeven hCeven hEq
  have hA4le : A ^ 4 ≤ 450 ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have hCgtB : B < C := by
    by_contra hcon
    have hle : C ≤ B := by omega
    have h1 : C ^ p ≤ B ^ p := Nat.pow_le_pow_left hle p
    have hpos : 0 < A ^ 4 := by
      rw [Nat.pow_pos_iff]
      omega
    omega
  have hBpow : B ^ p ≤ C ^ p := Nat.pow_le_pow_left (by omega) p
  have hdiff : C ^ p - B ^ p = A ^ 4 := by omega
  have hd0 : 1 ≤ C - B := by omega
  set d := C - B with hd
  have hroot : (B + d) ^ p - B ^ p = A ^ 4 := by
    rw [hd]
    have h : B + (C - B) = C := by omega
    rw [h]
    exact hdiff
  have hdvd : d ∣ A ^ 4 := by
    refine ⟨∑ i ∈ Finset.range p, B ^ i * C ^ (p - 1 - i), ?_⟩
    rw [hd, ← Aux.geom_id B C p (by omega)]
    exact hdiff.symm
  have hdhalf : d ≤ C := by omega
  have hSge : C ^ (p - 1) ≤ ∑ i ∈ Finset.range p, B ^ i * C ^ (p - 1 - i) := by
    have hmem : 0 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
    have h := Finset.single_le_sum (f := fun i => B ^ i * C ^ (p - 1 - i))
      (fun i _ => Nat.zero_le _) hmem
    simpa using h
  have hdp : d ^ p ≤ A ^ 4 := by
    have hle : d ≤ C := hdhalf
    have h1 : d ^ (p - 1) ≤ C ^ (p - 1) := Nat.pow_le_pow_left hle _
    have h2 : d ^ p = d * d ^ (p - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have hbc : B ≤ C := by omega
    have h3 : d * C ^ (p - 1) ≤ A ^ 4 := by
      have hg := Aux.geom_id B C p hbc
      rw [hdiff] at hg
      rw [hg, ← hd]
      exact Nat.mul_le_mul_left d hSge
    calc d ^ p = d * d ^ (p - 1) := h2
      _ ≤ d * C ^ (p - 1) := Nat.mul_le_mul_left d h1
      _ ≤ A ^ 4 := h3
  have h2p : 2 ^ (p - 1) ≤ A ^ 4 := by
    have h2C : 2 ≤ C := by omega
    have h1 : 2 ^ (p - 1) ≤ C ^ (p - 1) := Nat.pow_le_pow_left h2C _
    have hbc : B ≤ C := by omega
    have h2 : C ^ (p - 1) ≤ A ^ 4 := by
      have hg := Aux.geom_id B C p hbc
      rw [hdiff] at hg
      have h3 : 1 * C ^ (p - 1) ≤ d * C ^ (p - 1) := Nat.mul_le_mul_right _ hd0
      rw [one_mul] at h3
      have h4 : d * C ^ (p - 1) ≤ d * ∑ i ∈ Finset.range p, B ^ i * C ^ (p - 1 - i) :=
        Nat.mul_le_mul_left d hSge
      have h5 : d * ∑ i ∈ Finset.range p, B ^ i * C ^ (p - 1 - i) = A ^ 4 := by
        rw [hg, ← hd]
      rw [h5] at h4
      exact le_trans h3 h4
    exact le_trans h1 h2
  have hp36 : p ≤ 36 := by
    by_contra hcon
    have h36 : 2 ^ 36 ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hbig : 2 ^ 36 ≤ 450 ^ 4 := le_trans h36 (le_trans h2p hA4le)
    norm_num at hbig
  have hA4num : A ^ 4 ≤ 41006250000 := by
    have := Nat.pow_le_pow_left (by omega : A ≤ 450) 4
    norm_num at this ⊢
    exact this
  have hB20 : B < 2 ^ 20 := by
    have h3 := Aux.g_ge p d B (by omega) hd0
    rw [hroot] at h3
    by_contra hcon
    have hge : 2 ^ 20 ≤ B := by omega
    have hsq : (2 ^ 20) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hge 2
    norm_num at hsq
    omega
  have hp_cases : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨
      p = 29 ∨ p = 31 := Aux.prime_le_36 p hp hp2 hp36
  -- the parity cases
  rcases hpar with hpar1 | hpar2 | hpar3
  · -- A even
    obtain ⟨hAe, hBo, hCo⟩ := hpar1
    have hEvenA : Even A := hAe
    obtain ⟨ka, hka⟩ := hEvenA
    have hAp : A % 2 = 0 := by omega
    have hB0' : 1 ≤ B := by omega
    have h16 : 16 ∣ d := by
      have hBeq : B % 16 = C % 16 := hAeven hAe
      rw [hd]
      have h1 : C = C / 16 * 16 + C % 16 := by omega
      have h2 : B = B / 16 * 16 + B % 16 := by omega
      exact ⟨C / 16 - B / 16, by omega⟩
    have hd16 : 16 ≤ d := Nat.le_of_dvd (by omega) h16
    rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hD : d ≤ 3448 := by
        by_contra hcon
        have h1 : 3449 ≤ d := by omega
        have h2 : 3449 ^ 3 ≤ d ^ 3 := Nat.pow_le_pow_left h1 3
        have h3 : 3449 ^ 3 ≤ A ^ 4 := le_trans h2 hdp
        have h4 : 3449 ^ 3 ≤ 450 ^ 4 := le_trans h3 hA4le
        norm_num at h4
      have h16' := h16
      obtain ⟨kk, hkk⟩ := h16'
      exact Aux.kill_even 3 215 A B d (by omega) (by omega) hAp Aux.chk3even hB0' hd0
        (by omega) hB20 hdvd hdp h16 (by omega) hroot hcop
    · have hD : d ≤ 132 := by
        by_contra hcon
        have h1 : 133 ≤ d := by omega
        have h2 : 133 ^ 5 ≤ d ^ 5 := Nat.pow_le_pow_left h1 5
        have h3 : 133 ^ 5 ≤ A ^ 4 := le_trans h2 hdp
        have h4 : 133 ^ 5 ≤ 450 ^ 4 := le_trans h3 hA4le
        norm_num at h4
      have h16' := h16
      obtain ⟨kk, hkk⟩ := h16'
      exact Aux.kill_even 5 8 A B d (by omega) (by omega) hAp Aux.chk5even hB0' hd0
        (by omega) hB20 hdvd hdp h16 (by omega) hroot hcop
    · have hD : d ≤ 32 := by
        by_contra hcon
        have h1 : 33 ≤ d := by omega
        have h2 : 33 ^ 7 ≤ d ^ 7 := Nat.pow_le_pow_left h1 7
        have h3 : 33 ^ 7 ≤ A ^ 4 := le_trans h2 hdp
        have h4 : 33 ^ 7 ≤ 450 ^ 4 := le_trans h3 hA4le
        norm_num at h4
      have h16' := h16
      obtain ⟨kk, hkk⟩ := h16'
      exact Aux.kill_even 7 2 A B d (by omega) (by omega) hAp Aux.chk7even hB0' hd0
        (by omega) hB20 hdvd hdp h16 (by omega) hroot hcop
    · exfalso
      have h1 : 16 ^ 11 ≤ d ^ 11 := Nat.pow_le_pow_left hd16 11
      have h4 : 16 ^ 11 ≤ 450 ^ 4 := le_trans (le_trans h1 hdp) hA4le
      norm_num at h4
    · exfalso
      have h1 : 16 ^ 13 ≤ d ^ 13 := Nat.pow_le_pow_left hd16 13
      have h4 : 16 ^ 13 ≤ 450 ^ 4 := le_trans (le_trans h1 hdp) hA4le
      norm_num at h4
    · exfalso
      have h1 : 16 ^ 17 ≤ d ^ 17 := Nat.pow_le_pow_left hd16 17
      have h4 : 16 ^ 17 ≤ 450 ^ 4 := le_trans (le_trans h1 hdp) hA4le
      norm_num at h4
    · exfalso
      have h1 : 16 ^ 19 ≤ d ^ 19 := Nat.pow_le_pow_left hd16 19
      have h4 : 16 ^ 19 ≤ 450 ^ 4 := le_trans (le_trans h1 hdp) hA4le
      norm_num at h4
    · exfalso
      have h1 : 16 ^ 23 ≤ d ^ 23 := Nat.pow_le_pow_left hd16 23
      have h4 : 16 ^ 23 ≤ 450 ^ 4 := le_trans (le_trans h1 hdp) hA4le
      norm_num at h4
    · exfalso
      have h1 : 16 ^ 29 ≤ d ^ 29 := Nat.pow_le_pow_left hd16 29
      have h4 : 16 ^ 29 ≤ 450 ^ 4 := le_trans (le_trans h1 hdp) hA4le
      norm_num at h4
    · exfalso
      have h1 : 16 ^ 31 ≤ d ^ 31 := Nat.pow_le_pow_left hd16 31
      have h4 : 16 ^ 31 ≤ 450 ^ 4 := le_trans (le_trans h1 hdp) hA4le
      norm_num at h4
  · exact Aux.odd_case A B d p (by omega) hA2 (by omega) hd0 hp2 hB20 hdvd hdp hroot hcop
      hp_cases hpar2.1
  · exact Aux.odd_case A B d p (by omega) hA2 (by omega) hd0 hp2 hB20 hdvd hdp hroot hcop
      hp_cases hpar3.1
