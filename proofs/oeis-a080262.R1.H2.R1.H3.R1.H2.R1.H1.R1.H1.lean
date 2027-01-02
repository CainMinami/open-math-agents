import OMAReductions.R_oeis_a080262_R1_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib

/-!
Idea: a^p + 2 = b^2 with p an odd prime and a odd must fail for a ≤ 150.

* For 13 of the 18 odd `a ≡ 7 (mod 8)`, a single modulus M and an even period `ord`
  with `a^ord = 1 mod M` kills all odd exponents at once (finite kernel checks).
* The 5 survivors are exactly a = k^2 - 2 with k = 3,5,7,9,11.  Then b^2 = a^(2m+1) + 2
  reads b^2 = a*y^2 + 2 with y = a^m.  Every positive solution of X^2 = a Y^2 + 2 is
  ⟨2^t X, 2^t Y⟩ for z^(2t+1), z = ⟨k,1⟩ in ℤ[√a], by an explicit descent.  For a prime
  ℓ | a, the ℓ-adic expansion of (⟨k,1⟩^n).im forces ℓ^k | n whenever ℓ^k divides that
  imaginary part; applied to n = 2t+1 with ℓ^m | y it gives ℓ^m ≤ 2t+1 ≤ 2m+1, while
  a^t ≤ y = a^m gives t ≤ m.  Since ℓ ≥ 5 and m ≥ 1 this is impossible.
-/

namespace Ltsq64

lemma lt_of_sq_lt_sq' {A B : ℤ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h : B ^ 2 < A ^ 2) : B < A := by
  have h1 := abs_lt_of_sq_lt_sq h hA
  rwa [abs_of_nonneg hB] at h1

/-! ### Modular sieve -/

lemma kill_odd {a M ord p b : ℕ} (hM : 3 ≤ M) (hord : 0 < ord) (heven : ord % 2 = 0)
    (h1 : a ^ ord % M = 1 % M)
    (hcert : ∀ r ∈ Finset.range ord, r % 2 = 1 → ∀ x ∈ Finset.range M,
      x ^ 2 % M ≠ (a ^ r + 2) % M)
    (hp : p % 2 = 1) : a ^ p + 2 ≠ b ^ 2 := by
  intro he
  set r := p % ord with hr
  set q := p / ord with hq
  have hpq : ord * q + r = p := Nat.div_add_mod p ord
  have hrlt : r < ord := Nat.mod_lt p hord
  have hrodd : r % 2 = 1 := by
    have h2 : (ord * q + r) % 2 = p % 2 := by rw [hpq]
    simp only [Nat.add_mod, Nat.mul_mod, heven, hp, Nat.zero_mul, Nat.zero_mod,
      Nat.zero_add] at h2
    omega
  have hM1 : 1 % M = 1 := Nat.mod_eq_of_lt (by omega)
  have hmod : a ^ p % M = a ^ r % M := by
    have hsplit : a ^ p = (a ^ ord) ^ q * a ^ r := by
      rw [← pow_mul, ← pow_add, hpq]
    have h2 : (a ^ ord) ^ q % M = 1 % M := by
      have h3 : (a ^ ord) ^ q ≡ 1 ^ q [MOD M] :=
        (show a ^ ord ≡ 1 [MOD M] from h1).pow q
      simpa [Nat.ModEq] using h3
    rw [hsplit, Nat.mul_mod, h2, hM1, Nat.one_mul, Nat.mod_mod]
  have hbe : b ^ 2 % M = (a ^ r + 2) % M := by
    have h4 : a ^ p + 2 ≡ a ^ r + 2 [MOD M] :=
      (show a ^ p ≡ a ^ r [MOD M] from hmod).add_right 2
    rw [he.symm]
    exact h4
  have h5 : b ≡ b % M [MOD M] := by
    show b % M = (b % M) % M
    rw [Nat.mod_mod]
  have hxb : (b % M) ^ 2 % M = b ^ 2 % M := (h5.pow 2).symm
  exact hcert r (Finset.mem_range.mpr hrlt) hrodd (b % M)
    (Finset.mem_range.mpr (Nat.mod_lt b (by omega))) (by rw [hxb, hbe])

/-! ### Pell descent in `ℤ[√a]`, `a = k^2 - 2` -/

lemma no_sq_pred (k z : ℤ) (hk : 3 ≤ k) : z ^ 2 ≠ k ^ 2 - 1 := by
  intro h
  have h2 : z ^ 2 < k ^ 2 := by nlinarith
  have h4 : |z| < k := abs_lt_of_sq_lt_sq h2 (by omega)
  have h5 : |z| ≤ k - 1 := by omega
  have h6 : z ^ 2 = |z| ^ 2 := (sq_abs z).symm
  have h7 : |z| ^ 2 ≤ (k - 1) ^ 2 := by nlinarith [h5, abs_nonneg z, hk]
  nlinarith

/-- No solution of `X^2 = (k^2-2) Y^2 + 2` has `2 ≤ Y` and `Y^2 ≤ 2 k^2`. -/
lemma sq_small_case (k : ℤ) (hk : 3 ≤ k) (X Y : ℤ) (hX : 0 < X) (hY : 2 ≤ Y)
    (he : X ^ 2 = (k ^ 2 - 2) * Y ^ 2 + 2) : 2 * k ^ 2 < Y ^ 2 := by
  by_contra hle
  push_neg at hle
  have hY0 : 0 < Y := by omega
  have hlt1 : X < k * Y := by
    by_contra h
    push_neg at h
    have hkY : 0 < k * Y := by nlinarith
    have h1 : (k * Y) ^ 2 ≤ X ^ 2 := by
      have h2 := mul_le_mul h h (le_of_lt hkY) (le_of_lt hX)
      nlinarith
    nlinarith
  have hgt1 : (k - 1) * Y < X := by
    by_contra h
    push_neg at h
    have hk1Y : 0 < (k - 1) * Y := by nlinarith
    have h1 : X ^ 2 ≤ ((k - 1) * Y) ^ 2 := by
      have h2 := mul_le_mul h h (le_of_lt hX) (le_of_lt hk1Y)
      nlinarith
    nlinarith
  set t := k * Y - X with ht
  have hsplit : k * Y = (k - 1) * Y + Y := by ring
  have htpos : 0 < t := by omega
  have htlt : t < Y := by omega
  have heq : t * (k * Y + X) = 2 * Y ^ 2 - 2 := by
    have h1 : (k * Y - X) * (k * Y + X) = (k * Y) ^ 2 - X ^ 2 := by ring
    have h2 : (k * Y) ^ 2 - X ^ 2 = 2 * Y ^ 2 - 2 := by nlinarith
    rw [ht, h1, h2]
  have hsum : (2 * k - 1) * Y < k * Y + X := by nlinarith
  have hYle : Y ≤ 2 * k := by
    by_contra hg
    push_neg at hg
    nlinarith
  have hstep : t * (2 * k - 1) < 2 * Y := by
    have hmul : t * (2 * k - 1) * Y < 2 * Y * Y := by nlinarith
    by_contra h
    push_neg at h
    nlinarith
  have ht3 : t < 3 := by
    by_contra h
    push_neg at h
    have h3 : 2 * Y ≤ 4 * k := by omega
    have h4 : 4 * k < 3 * (2 * k - 1) := by omega
    have h6 : 0 < 2 * k - 1 := by omega
    nlinarith
  have ht12 : t = 1 ∨ t = 2 := by omega
  rcases ht12 with h | h
  · have hX1 : X = k * Y - 1 := by linarith [ht, h]
    rw [h, hX1] at heq
    omega
  · have hX2 : X = k * Y - 2 := by linarith [ht, h]
    rw [h, hX2] at heq
    have hY2 : Y ^ 2 - 2 * k * Y + 1 = 0 := by nlinarith [heq]
    have hsq : (Y - k) ^ 2 = k ^ 2 - 1 := by nlinarith [hY2]
    exact no_sq_pred k (Y - k) hk hsq

/-- Every positive solution of `X^2 = (k^2-2) Y^2 + 2` is `⟨2^t X, 2^t Y⟩` for `z^(2t+1)`,
`z = ⟨k,1⟩`, with `a^t ≤ Y`. -/
lemma descent_aux (k : ℤ) (hk : 3 ≤ k) :
    ∀ Y : ℕ, ∀ X : ℤ, 0 < X → 0 < (Y : ℤ) →
      X ^ 2 = (k ^ 2 - 2) * ((Y : ℤ)) ^ 2 + 2 →
      ∃ t : ℕ, ((k ^ 2 - 2) ^ t) ≤ (Y : ℤ) ∧
        (⟨k, 1⟩ : ℤ√(k ^ 2 - 2)) ^ (2 * t + 1) =
          ⟨((2 : ℤ) ^ t) * X, ((2 : ℤ) ^ t) * (Y : ℤ)⟩ := by
  intro Y
  induction Y using Nat.strong_induction_on with
  | _ Y ih =>
    intro X hX hY he
    rcases Nat.lt_or_ge Y 2 with hY1 | hY2
    · have hYeq : Y = 1 := by omega
      have hXk : X = k := by
        rw [hYeq] at he
        norm_num at he
        nlinarith [sq_nonneg (X - k), sq_nonneg (X + k)]
      refine ⟨0, ?_, ?_⟩
      · simp [hYeq]
      · rw [hXk]; simp [hYeq]
    · set a : ℤ := k ^ 2 - 2 with ha
      have hk2 : (9 : ℤ) ≤ k ^ 2 := by nlinarith
      have ha7 : 7 ≤ a := by omega
      have hek : X ^ 2 = (k ^ 2 - 2) * (Y : ℤ) ^ 2 + 2 := by rw [← ha]; exact he
      have hbig := sq_small_case k hk X (Y : ℤ) hX (by omega) he
      have hkey : (k ^ 2 - 1) ^ 2 - a * k ^ 2 = 1 := by rw [ha]; ring
      set x' : ℤ := (k ^ 2 - 1) * X - k * a * (Y : ℤ) with hx'
      set y' : ℤ := (k ^ 2 - 1) * (Y : ℤ) - k * X with hy'
      have hsq1 : ((k ^ 2 - 1) * (Y : ℤ)) ^ 2 - (k * X) ^ 2 = (Y : ℤ) ^ 2 - 2 * k ^ 2 := by
        linear_combination (-(k ^ 2 : ℤ)) * hek
      have hY0 : 0 < (Y : ℤ) := hY
      have hy'pos : 0 < y' := by
        have h1 : (k * X) ^ 2 < ((k ^ 2 - 1) * (Y : ℤ)) ^ 2 := by linarith [hsq1, hbig]
        have hkx : 0 < k * X := mul_pos (by linarith) hX
        have hA0 : 0 ≤ (k ^ 2 - 1) * (Y : ℤ) :=
          mul_nonneg (by nlinarith) (le_of_lt hY0)
        have hlt := lt_of_sq_lt_sq' hA0 (le_of_lt hkx) h1
        rw [hy']; linarith
      have hsq2 : (k * X) ^ 2 - (a * (Y : ℤ)) ^ 2 = 2 * a * (Y : ℤ) ^ 2 + 2 * k ^ 2 := by
        rw [ha]; linear_combination (k ^ 2 : ℤ) * hek
      have hy'lt : y' < (Y : ℤ) := by
        have hYsq : 0 < (Y : ℤ) ^ 2 := by have := mul_pos hY0 hY0; nlinarith
        have hpos : 0 < 2 * a * (Y : ℤ) ^ 2 + 2 * k ^ 2 := by nlinarith [ha7, hYsq, hk]
        have h1 : (a * (Y : ℤ)) ^ 2 < (k * X) ^ 2 := by linarith [hsq2]
        have hkx : 0 < k * X := mul_pos (by linarith) hX
        have hA0 : 0 ≤ a * (Y : ℤ) := mul_nonneg (by linarith) (le_of_lt hY0)
        have hlt := lt_of_sq_lt_sq' (A := k * X) (B := a * (Y : ℤ)) (le_of_lt hkx) hA0 h1
        rw [hy']
        have h4 : (k ^ 2 - 1) = a + 1 := by rw [ha]; ring
        have h5 : (k ^ 2 - 1) * (Y : ℤ) - k * X = a * (Y : ℤ) - k * X + (Y : ℤ) := by
          rw [h4]; ring
        rw [h5]; linarith
      have hsq3 : ((k ^ 2 - 1) * X) ^ 2 - (k * a * (Y : ℤ)) ^ 2 =
          a * (Y : ℤ) ^ 2 + 2 * (k ^ 2 - 1) ^ 2 := by
        rw [ha]; linear_combination ((k ^ 2 - 1) ^ 2) * hek
      have hx'pos : 0 < x' := by
        have hYsq : 0 < (Y : ℤ) ^ 2 := by have := mul_pos hY0 hY0; nlinarith
        have hpos : 0 < a * (Y : ℤ) ^ 2 + 2 * (k ^ 2 - 1) ^ 2 := by nlinarith [ha7, hYsq, hk]
        have h1 : (k * a * (Y : ℤ)) ^ 2 < ((k ^ 2 - 1) * X) ^ 2 := by linarith [hsq3]
        have hka : 0 ≤ k * a * (Y : ℤ) :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt hY0)
        have hA0 : 0 ≤ (k ^ 2 - 1) * X := mul_nonneg (by nlinarith) (le_of_lt hX)
        have hlt := lt_of_sq_lt_sq' (A := (k ^ 2 - 1) * X) (B := k * a * (Y : ℤ)) hA0 hka h1
        rw [hx']; linarith
      have hA : x' ^ 2 = a * y' ^ 2 + 2 := by
        have hh : x' ^ 2 - a * y' ^ 2 =
            (X ^ 2 - a * (Y : ℤ) ^ 2) * ((k ^ 2 - 1) ^ 2 - a * k ^ 2) := by
          rw [hx', hy']; ring
        rw [hkey, mul_one] at hh
        have h2 : X ^ 2 - a * (Y : ℤ) ^ 2 = 2 := by rw [ha]; linarith [hek]
        rw [h2] at hh
        linarith
      have hy'nat : (y'.toNat : ℤ) = y' := Int.toNat_of_nonneg (le_of_lt hy'pos)
      have hlt : y'.toNat < Y := by
        have h1 : (y'.toNat : ℤ) < (Y : ℤ) := by rw [hy'nat]; exact hy'lt
        exact_mod_cast h1
      obtain ⟨t, ht, ht'⟩ :=
        ih y'.toNat hlt x' hx'pos (by rw [hy'nat]; exact hy'pos)
          (by rw [hy'nat]; exact hA)
      refine ⟨t + 1, ?_, ?_⟩
      · have hcast : a ^ (t + 1) = a ^ t * a := by rw [pow_succ]
        rw [hcast, ha]
        have ht2 : a ^ t ≤ y' := by rw [← hy'nat]; exact ht
        have hapos : (0 : ℤ) ≤ a := by linarith
        have h1 : a ^ t * a ≤ y' * a := mul_le_mul_of_nonneg_right ht2 hapos
        have hrel : (k ^ 2 - 1) * y' + k * x' = (Y : ℤ) := by
          rw [hy', hx']; linear_combination (Y : ℤ) * hkey
        have h3 : a ≤ k ^ 2 - 1 := by rw [ha]; omega
        have h4 : a * y' ≤ (k ^ 2 - 1) * y' := mul_le_mul_of_nonneg_right h3 (le_of_lt hy'pos)
        have h5 : 0 < k * x' := mul_pos (by linarith) hx'pos
        have h2 : a * y' ≤ (Y : ℤ) := by linarith
        linarith
      · have hsq : (⟨k, 1⟩ : ℤ√a) ^ 2 = (2 : ℤ√a) * ⟨k ^ 2 - 1, k⟩ := by
          rw [sq]
          ext <;> simp [ha] <;> ring
        have hmul : (⟨x', y'⟩ : ℤ√a) * ⟨k ^ 2 - 1, k⟩ = ⟨X, (Y : ℤ)⟩ := by
          ext <;> simp [hx', hy', ha] <;> ring
        have hmul1 : x' * (k ^ 2 - 1) + a * y' * k = X := by
          have h := congrArg Zsqrtd.re hmul
          simpa [Zsqrtd.re_mul] using h
        have hmul2 : x' * k + y' * (k ^ 2 - 1) = (Y : ℤ) := by
          have h := congrArg Zsqrtd.im hmul
          simpa [Zsqrtd.im_mul] using h
        have hB : (2 : ℤ√a) * ⟨k ^ 2 - 1, k⟩ = ⟨2 * (k ^ 2 - 1), 2 * k⟩ := by
          ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul, ha] <;> ring
        have hidx : 2 * (t + 1) + 1 = (2 * t + 1) + 2 := by omega
        have h2 : ((2 : ℤ) ^ (t + 1)) = ((2 : ℤ) ^ t) * 2 := by rw [pow_succ]
        rw [hidx, pow_add, ht', hy'nat, hsq, hB, h2]
        ext
        · simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
          linear_combination (((2 : ℤ) ^ t) * 2) * hmul1
        · simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
          linear_combination (((2 : ℤ) ^ t) * 2) * hmul2

/-! ### Expansions of `(⟨u,1⟩^n)` modulo `D` and `D^2` -/

lemma expansion (d a : ℤ) (n : ℕ) :
    let z : ℤ√d := ⟨a,1⟩
    let m : ℤ := n
    d ∣ (z^n).re-a^n ∧
    d ∣ a*(z^n).im-m*a^n ∧
    d^2 ∣ 2*a^2*(z^n).re-(2*a^2+m*(m-1)*d)*a^n ∧
    d^2 ∣ 6*a^3*(z^n).im-m*(6*a^2+(m-1)*(m-2)*d)*a^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩,⟨r,hr⟩,s,hs⟩ := ih
    simp only [pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul,Nat.cast_succ]
    refine ⟨⟨a*u+((⟨a,1⟩ : ℤ√d)^n).im,?_⟩,⟨a*v+a*u,?_⟩,
      ⟨a*r+2*a*v,?_⟩,⟨a*s+3*a*r,?_⟩⟩
    · linear_combination a*hu
    · linear_combination a*hv+a*hu
    · linear_combination a*hr+2*a*d*hv
    · linear_combination a*hs+3*a*hr

lemma im_dvd {D : ℤ} (z : ℤ√D) (n : ℕ) : z.im ∣ (z^n).im := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Zsqrtd.im_mul]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)

lemma factor_im (D a b : ℤ) (n : ℕ) :
    ((⟨a,b⟩ : ℤ√D)^n).re=((⟨a,1⟩ : ℤ√(D*b^2))^n).re ∧
    ((⟨a,b⟩ : ℤ√D)^n).im=b*((⟨a,1⟩ : ℤ√(D*b^2))^n).im := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul,ih.1,ih.2]
    constructor <;> ring

lemma peel {p b c : ℤ} (hp : Prime p) {k : ℕ} (h : p^(k+1) ∣ b*c)
    (hc : ¬ p^2 ∣ c) : p^k ∣ b := by
  by_cases hh : p ∣ c
  · obtain ⟨z,rfl⟩ := hh
    have hz : ¬ p ∣ z := fun ht => hc (by rw [sq];exact mul_dvd_mul_left p ht)
    rw [pow_succ',mul_left_comm] at h
    exact hp.pow_dvd_of_dvd_mul_right k hz (Int.dvd_of_mul_dvd_mul_left hp.ne_zero h)
  · exact hp.pow_dvd_of_dvd_mul_right k hh (dvd_trans (pow_dvd_pow _ (Nat.le_succ k)) h)

/-- A prime `p ≥ 5` dividing `D` cannot square-divide the imaginary part of the `p`-th
power of `⟨u,1⟩` in `ℤ[√(D b^2)]`. -/
lemma one_factor {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {D u b : ℤ}
    (hd : (p:ℤ) ∣ D) (hu : ¬ (p:ℤ) ∣ u) :
    ¬ (p:ℤ)^2 ∣ ((⟨u,1⟩ : ℤ√(D*b^2))^p).im := by
  intro h
  have H : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have h6 : ¬ (p:ℤ) ∣ 6 := by
    intro hk
    have kk : (p:ℤ) ∣ 2*3 := by exact_mod_cast hk
    rcases H.dvd_or_dvd kk with h2 | h3'
    · have := Int.le_of_dvd (by decide : (0:ℤ) < 2) h2; omega
    · have := Int.le_of_dvd (by decide : (0:ℤ) < 3) h3'; omega
  let d := D*b^2
  have hd' : (p:ℤ) ∣ d := dvd_mul_of_dvd_left hd _
  have hl := (expansion d u p).2.2.2
  have hs := dvd_trans (pow_dvd_pow_of_dvd hd' 2) hl
  have hb := dvd_sub (dvd_mul_of_dvd_right h (6*u^3)) hs
  have hz : (p:ℤ) ∣ (6*u^2+((p:ℤ)-1)*((p:ℤ)-2)*d)*u^p := by
    apply Int.dvd_of_mul_dvd_mul_left H.ne_zero
    rw [← sq]
    convert hb using 1 <;> first | rfl | ring
  rcases H.dvd_or_dvd hz with hm | hu'
  · have hd2 : (p:ℤ) ∣ ((p:ℤ)-1)*((p:ℤ)-2)*d :=
      dvd_mul_of_dvd_right hd' _
    have h6a : (p:ℤ) ∣ 6*u^2 := by
      have h5' := dvd_sub hm hd2
      simpa using h5'
    rcases H.dvd_or_dvd h6a with h6' | hu2
    · exact h6 h6'
    · exact hu (H.dvd_of_dvd_pow hu2)
  · exact hu (H.dvd_of_dvd_pow hu')

/-- `p^k ∣ (⟨u,1⟩^n).im` forces `p^k ∣ n`. -/
lemma exponent {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {D u : ℤ}
    (hd : (p:ℤ) ∣ D) (hu : ¬ (p:ℤ) ∣ u) :
    ∀ k n : ℕ, (p:ℤ)^k ∣ ((⟨u,1⟩ : ℤ√D)^n).im → (p:ℤ)^k ∣ (n:ℤ) := by
  intro k
  induction k with
  | zero => intro n _; simp
  | succ k ih =>
    intro n h
    have H := Nat.prime_iff_prime_int.mp hp
    have h1 : (p:ℤ) ∣ ((⟨u,1⟩ : ℤ√D)^n).im :=
      dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero k)) h
    have h2 : (p:ℤ) ∣ u * ((⟨u,1⟩ : ℤ√D)^n).im - (n:ℤ) * u^n :=
      dvd_trans hd (expansion D u n).2.1
    have h3 : (p:ℤ) ∣ (n:ℤ) * u^n := by
      have h4 := dvd_sub (dvd_mul_of_dvd_right h1 u) h2
      simpa using h4
    have hpn : (p:ℤ) ∣ (n:ℤ) := by
      rcases H.dvd_or_dvd h3 with h' | h'
      · exact h'
      · exact absurd (H.dvd_of_dvd_pow h') hu
    obtain ⟨m, rfl⟩ := Int.natCast_dvd_natCast.mp hpn
    have hm : ¬ (p:ℤ) ∣ ((⟨u,1⟩ : ℤ√D)^m).re := by
      intro hx
      have hw := dvd_sub hx (dvd_trans hd (expansion D u m).1)
      rw [sub_sub_cancel] at hw
      exact hu (H.dvd_of_dvd_pow hw)
    change (p:ℤ)^(k+1) ∣ ((⟨u,1⟩ : ℤ√D)^(p*m)).im at h
    rw [Nat.mul_comm p m, pow_mul] at h
    obtain ⟨x,y,hxy⟩ : ∃ x y : ℤ, (⟨u,1⟩ : ℤ√D)^m = ⟨x,y⟩ := ⟨_,_,rfl⟩
    rw [hxy, (factor_im D x y p).2] at h
    rw [hxy] at hm
    have hy := peel H h (one_factor hp hp5 hd hm)
    have hpow : (p:ℤ)^k ∣ (m:ℤ) := by
      have := ih m (by rw [hxy]; exact hy)
      exact this
    push_cast
    rw [pow_succ']
    exact mul_dvd_mul_left (p:ℤ) hpow

lemma five_pow (m : ℕ) (hm : 1 ≤ m) : 2*m+1 < 5^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m _ ih => rw [pow_succ]; omega

lemma odd_sq_mod8 (n : ℕ) (hn : n % 2 = 1) : n ^ 2 % 8 = 1 := by
  obtain ⟨s, hs⟩ : ∃ s, n = 2 * s + 1 := ⟨n / 2, by omega⟩
  have h : n ^ 2 = 4 * (s * (s + 1)) + 1 := by rw [hs]; ring
  have h2 : s * (s + 1) % 2 = 0 := by
    have h3 : s % 2 = 0 ∨ s % 2 = 1 := by omega
    rcases h3 with h3 | h3
    · simp [Nat.mul_mod, h3]
    · have h4 : (s + 1) % 2 = 0 := by omega
      simp [Nat.mul_mod, h3, h4]
  obtain ⟨w, hw⟩ := Nat.dvd_of_mod_eq_zero h2
  rw [h, hw]
  omega

lemma zmod3_sq : ∀ x : ZMod 3, x ^ 2 ≠ 2 := by decide

/-- The five surviving values `a = k^2 - 2` with `k ∈ {3,5,7,9,11}` need no modulus. -/
lemma five (k : ℕ) (hk : 3 ≤ k) (hkodd : k % 2 = 1) (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p)
    (b : ℕ) (he : (k ^ 2 - 2) ^ p + 2 = b ^ 2) : False := by
  have hpodd : p % 2 = 1 := by
    have h2 : p ≠ 2 := by omega
    exact Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  set m := (p - 1) / 2 with hmdef
  have hp2m : p = 2*m + 1 := by omega
  have hm1 : 1 ≤ m := by omega
  set A : ℕ := k ^ 2 - 2 with hA
  have hk9 : 9 ≤ k ^ 2 := by
    have := Nat.mul_le_mul hk hk
    simpa [sq] using this
  have hA7 : 7 ≤ A := by
    have h1 := Nat.sub_le_sub_right hk9 2
    rw [hA]
    norm_num at h1
    exact h1
  have heA : A ^ p + 2 = b ^ 2 := by rw [hA]; exact he
  have hAodd : A % 2 = 1 := by
    have h1 := odd_sq_mod8 k hkodd
    rw [hA]
    omega
  have hA3 : ¬ 3 ∣ A := by
    intro hd
    obtain ⟨w, hw⟩ := hd
    have hkA : k ^ 2 = A + 2 := by
      rw [hA]; have := hk9; omega
    have h2 : ((k : ZMod 3)) ^ 2 = 2 := by
      have h3 : ((k : ZMod 3)) ^ 2 = ((k ^ 2 : ℕ) : ZMod 3) := by push_cast; try ring
      rw [h3, hkA, hw]
      push_cast
      have h0 : ((3 : ZMod 3)) = 0 := by decide
      rw [h0]; ring
    exact zmod3_sq (k : ZMod 3) h2
  set Y : ℕ := A ^ m with hYdef
  have hYpos : 0 < Y := by positivity
  have hb2 : 9 ≤ b ^ 2 := by
    have h1 : 7 ≤ A ^ p := le_trans hA7 (Nat.le_self_pow (by omega : p ≠ 0) A)
    omega
  have hb3 : 3 ≤ b := by
    by_contra! h
    have h1 : b ≤ 2 := by omega
    interval_cases b <;> norm_num at hb2
  have he' : b ^ 2 = A * Y ^ 2 + 2 := by
    have key : A ^ p = A * (A ^ m) ^ 2 := by
      have h1 : A ^ p = A ^ (2 * m + 1) := by rw [hp2m]
      have h2 : A ^ (2 * m + 1) = A ^ (m * 2) * A := by rw [mul_comm 2 m, pow_succ]
      have h3 : A ^ (m * 2) = (A ^ m) ^ 2 := by rw [pow_mul, sq]
      rw [h1, h2, h3, mul_comm]
    rw [← heA, key, hYdef]
  have heZ : ((b : ℤ)) ^ 2 = ((k : ℤ) ^ 2 - 2) * ((Y : ℕ) : ℤ) ^ 2 + 2 := by
    have hcast : ((k : ℤ) ^ 2 - 2) = (A : ℤ) := by
      rw [hA, Nat.cast_sub (show 2 ≤ k ^ 2 by omega)]
      push_cast
      ring
    rw [hcast]
    exact_mod_cast he'
  obtain ⟨t, htle, ht'⟩ :=
    descent_aux (k : ℤ) (by exact_mod_cast hk) Y (b : ℤ) (by omega) (by positivity) heZ
  obtain ⟨l, hl, hld⟩ := Nat.exists_prime_and_dvd (show A ≠ 1 by omega)
  have hl2 : l ≠ 2 := by
    intro h; subst h
    have := Nat.dvd_iff_mod_eq_zero.mp hld
    omega
  have hl3 : l ≠ 3 := by
    intro h; subst h; exact hA3 hld
  have hl5 : 5 ≤ l := by
    have h1 : 2 ≤ l := hl.two_le
    have hlt : l < 5 ∨ 5 ≤ l := Nat.lt_or_ge l 5
    rcases hlt with h | h
    · have h6 : l = 2 ∨ l = 3 ∨ l = 4 := by omega
      rcases h6 with h7 | h7 | h7
      · exact absurd h7 hl2
      · exact absurd h7 hl3
      · rw [h7] at hl; exact absurd hl (by decide)
    · exact h
  have hldvd : l ^ m ∣ Y := by
    have := pow_dvd_pow_of_dvd hld m
    rwa [hYdef]
  have him : ((⟨k, 1⟩ : ℤ√((k : ℤ) ^ 2 - 2)) ^ (2 * t + 1)).im = (2 : ℤ) ^ t * (Y : ℤ) := by
    rw [ht']
  have hldvdZ : ((l : ℤ)) ^ m ∣ ((⟨k, 1⟩ : ℤ√((k : ℤ) ^ 2 - 2)) ^ (2 * t + 1)).im := by
    rw [him]
    have h1 : ((l : ℤ)) ^ m ∣ (Y : ℤ) := by exact_mod_cast hldvd
    exact dvd_mul_of_dvd_right h1 _
  have hll : ((l : ℤ)) ∣ ((k : ℤ) ^ 2 - 2) := by
    have h1 : ((l : ℤ)) ∣ (A : ℤ) := by exact_mod_cast hld
    have h2 : (A : ℤ) = ((k : ℤ) ^ 2 - 2) := by
      rw [hA, Nat.cast_sub (show 2 ≤ k ^ 2 by omega)]
      push_cast
      ring
    rwa [h2] at h1
  have hlk : ¬ ((l : ℤ)) ∣ (k : ℤ) := by
    intro hkl
    have hk2 : ((l : ℤ)) ∣ ((k : ℤ)) ^ 2 := by
      have := dvd_pow hkl (by decide : 2 ≠ 0)
      simpa using this
    have h2 : ((l : ℤ)) ∣ 2 := by
      have h3 := dvd_sub hk2 hll
      simpa using h3
    have h4 := Int.le_of_dvd (by decide : (0:ℤ) < 2) h2
    have h5 : (2 : ℤ) < l := by omega
    omega
  have hexp := exponent hl hl5 hll hlk m (2 * t + 1) hldvdZ
  rw [← Nat.cast_pow] at hexp
  have hnat : l ^ m ∣ 2 * t + 1 := Int.natCast_dvd_natCast.mp hexp
  have hle1 : l ^ m ≤ 2 * t + 1 := Nat.le_of_dvd (by omega) hnat
  have htY : (A : ℤ) ^ t ≤ (A : ℤ) ^ m := by
    have h1 : ((k : ℤ) ^ 2 - 2) ^ t ≤ (Y : ℤ) := htle
    have h2 : ((k : ℤ) ^ 2 - 2) = (A : ℤ) := by
      have hkA : k ^ 2 = A + 2 := by rw [hA]; have := hk9; omega
      have h3 : ((k : ℤ)) ^ 2 = (A : ℤ) + 2 := by exact_mod_cast hkA
      rw [h3]; ring
    rw [h2, hYdef] at h1
    push_cast at h1
    exact h1
  have htm : t ≤ m := by
    have hA2 : (1 : ℤ) < (A : ℤ) := by omega
    exact (pow_le_pow_iff_right₀ hA2).mp htY
  have hle2 : 2 * t + 1 ≤ 2 * m + 1 := by omega
  have h5 : 5 ^ m ≤ l ^ m := Nat.pow_le_pow_left hl5 m
  have h6 := five_pow m hm1
  omega

end Ltsq64

open Ltsq64

theorem OMA.solution : OMA.R_oeis_a080262_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro a b p ha150 haodd hbodd hcop hp hp3 h27 he
  have hpodd : p % 2 = 1 := by
    have h2 : p ≠ 2 := by omega
    exact Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  have haodd' : a % 2 = 1 := Nat.odd_iff.mp haodd
  have hbodd' : b % 2 = 1 := Nat.odd_iff.mp hbodd
  have ha3 : 3 ≤ a := by
    by_contra h
    push_neg at h
    have h1 : a ≤ 2 := by omega
    interval_cases a
    · norm_num at haodd'
    · simp at h27
    · norm_num at haodd'
  have ha8 : a % 8 = 7 := by
    have hb2 := odd_sq_mod8 b hbodd'
    have ha2 := odd_sq_mod8 a haodd'
    obtain ⟨s, hs⟩ : ∃ s, p = 2*s+1 := ⟨p/2, by omega⟩
    have h1 : (a^2)^s % 8 = 1 := by
      have h3 : (a^2)^s ≡ 1^s [MOD 8] := (show a^2 ≡ 1 [MOD 8] from ha2).pow s
      simpa [Nat.ModEq] using h3
    have hpow8 : a^p % 8 = a % 8 := by
      rw [hs, pow_succ, pow_mul, Nat.mul_mod, h1]
      simp
    have h' : b^2 % 8 = (a^p + 2) % 8 := by rw [he]
    rw [hb2, Nat.add_mod, hpow8] at h'
    omega
  obtain ⟨q, hq⟩ : ∃ q, a = 8*q + 7 := ⟨a/8, by omega⟩
  have hq18 : q ≤ 18 := by omega
  interval_cases q
  · exact five 3 (by norm_num) (by norm_num) p hp hp3 b (by rw [show a = 7 by omega] at he; exact he)
  · exact kill_odd (a := 15) (M := 28) (ord := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) hpodd (by rw [show a = 15 by omega] at he; exact he)
  · exact five 5 (by norm_num) (by norm_num) p hp hp3 b (by rw [show a = 23 by omega] at he; exact he)
  · exact kill_odd (a := 31) (M := 20) (ord := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) hpodd (by rw [show a = 31 by omega] at he; exact he)
  · exact kill_odd (a := 39) (M := 76) (ord := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) hpodd (by rw [show a = 39 by omega] at he; exact he)
  · exact five 7 (by norm_num) (by norm_num) p hp hp3 b (by rw [show a = 47 by omega] at he; exact he)
  · exact kill_odd (a := 55) (M := 36) (ord := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) hpodd (by rw [show a = 55 by omega] at he; exact he)
  · exact kill_odd (a := 63) (M := 124) (ord := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) hpodd (by rw [show a = 63 by omega] at he; exact he)
  · exact kill_odd (a := 71) (M := 15) (ord := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) hpodd (by rw [show a = 71 by omega] at he; exact he)
  · exact five 9 (by norm_num) (by norm_num) p hp hp3 b (by rw [show a = 79 by omega] at he; exact he)
  · exact kill_odd (a := 87) (M := 172) (ord := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) hpodd (by rw [show a = 87 by omega] at he; exact he)
  · exact kill_odd (a := 95) (M := 259) (ord := 18) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) hpodd (by rw [show a = 95 by omega] at he; exact he)
  · exact kill_odd (a := 103) (M := 63) (ord := 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) hpodd (by rw [show a = 103 by omega] at he; exact he)
  · exact kill_odd (a := 111) (M := 20) (ord := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) hpodd (by rw [show a = 111 by omega] at he; exact he)
  · exact five 11 (by norm_num) (by norm_num) p hp hp3 b (by rw [show a = 119 by omega] at he; exact he)
  · exact kill_odd (a := 127) (M := 28) (ord := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) hpodd (by rw [show a = 127 by omega] at he; exact he)
  · exact kill_odd (a := 135) (M := 268) (ord := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) hpodd (by rw [show a = 135 by omega] at he; exact he)
  · exact kill_odd (a := 143) (M := 409) (ord := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) hpodd (by rw [show a = 143 by omega] at he; exact he)
  · omega

