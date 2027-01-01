import OMAReductions.R_wp_agrawal_s_conjecture_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
# Agrawal's conjecture for p = 7 and 1236 < n ≤ 2472

A bounded arithmetic check leaves 1825. Cubing the polynomial congruence
then allows two Frobenius powers in characteristic 73 to reduce it to
a nonzero polynomial of degree at most five at the universal seventh root.
-/

-- Credit: @Qwert-ly

open Polynomial

namespace AgrawalSeven2472

-- One recursive call per bit. The kernel can square a numeral directly.
private def power (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, e => ((power m k (e / 2)) ^ 2 * 7 ^ (e % 2)) % m

private lemma power_correct (m k e : ℕ) (he : e < 2 ^ k) :
    power m k e ≡ 7 ^ e [MOD m] := by
  induction k generalizing e with
  | zero =>
    have h : e = 0 := by simpa using he
    subst e
    rw [Nat.ModEq, power, pow_zero]
  | succ k ih =>
    rw [pow_succ] at he
    have h := ih (e / 2) (by omega)
    rw [power]
    refine (Nat.mod_modEq _ m).trans ?_
    refine ((h.pow 2).mul_right (7 ^ (e % 2))).trans ?_
    rw [Nat.ModEq, ← pow_mul, ← pow_add, show e / 2 * 2 + e % 2 = e by omega]

-- A composite here shares a prime factor with 49 factorial.
private def check (n : ℕ) : Bool :=
  decide (n % 2 = 0 ∨ n % 7 = 0 ∨ n * n % 7 = 1 ∨
    n.gcd (Nat.factorial 49) = 1 ∨ power n 12 (n - 1) % n ≠ 1 ∨ n = 1825)

private def block (a : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => check (a + k) && block a k

private def Checked (a b : ℕ) : Prop :=
  ∀ n : ℕ, a ≤ n → n < b → check n = true

private lemma ofBlock (a k : ℕ) (h : block a k = true) : Checked a (a + k) := by
  induction k with
  | zero =>
    intro n ha hb
    omega
  | succ k ih =>
    rw [block, Bool.and_eq_true_eq_eq_true_and_eq_true] at h
    intro n ha hb
    by_cases hn : n = a + k
    · rw [hn]
      exact h.1
    · exact ih h.2 n ha (by omega)

private lemma combine {a b c : ℕ} (l : Checked a b) (r : Checked b c) : Checked a c := by
  intro n ha hc
  rcases lt_or_ge n b with h | h
  · exact l n ha h
  · exact r n h hc

private theorem b1237 : Checked 1237 1269 := ofBlock 1237 32 (by decide +kernel)
private theorem b1269 : Checked 1269 1301 := ofBlock 1269 32 (by decide +kernel)
private theorem b1301 : Checked 1301 1333 := ofBlock 1301 32 (by decide +kernel)
private theorem b1333 : Checked 1333 1365 := ofBlock 1333 32 (by decide +kernel)
private theorem b1365 : Checked 1365 1397 := ofBlock 1365 32 (by decide +kernel)
private theorem b1397 : Checked 1397 1429 := ofBlock 1397 32 (by decide +kernel)
private theorem b1429 : Checked 1429 1461 := ofBlock 1429 32 (by decide +kernel)
private theorem b1461 : Checked 1461 1493 := ofBlock 1461 32 (by decide +kernel)
private theorem b1493 : Checked 1493 1525 := ofBlock 1493 32 (by decide +kernel)
private theorem b1525 : Checked 1525 1557 := ofBlock 1525 32 (by decide +kernel)
private theorem b1557 : Checked 1557 1589 := ofBlock 1557 32 (by decide +kernel)
private theorem b1589 : Checked 1589 1621 := ofBlock 1589 32 (by decide +kernel)
private theorem b1621 : Checked 1621 1653 := ofBlock 1621 32 (by decide +kernel)
private theorem b1653 : Checked 1653 1685 := ofBlock 1653 32 (by decide +kernel)
private theorem b1685 : Checked 1685 1717 := ofBlock 1685 32 (by decide +kernel)
private theorem b1717 : Checked 1717 1749 := ofBlock 1717 32 (by decide +kernel)
private theorem b1749 : Checked 1749 1781 := ofBlock 1749 32 (by decide +kernel)
private theorem b1781 : Checked 1781 1813 := ofBlock 1781 32 (by decide +kernel)
private theorem b1813 : Checked 1813 1845 := ofBlock 1813 32 (by decide +kernel)
private theorem b1845 : Checked 1845 1877 := ofBlock 1845 32 (by decide +kernel)
private theorem b1877 : Checked 1877 1909 := ofBlock 1877 32 (by decide +kernel)
private theorem b1909 : Checked 1909 1941 := ofBlock 1909 32 (by decide +kernel)
private theorem b1941 : Checked 1941 1973 := ofBlock 1941 32 (by decide +kernel)
private theorem b1973 : Checked 1973 2005 := ofBlock 1973 32 (by decide +kernel)
private theorem b2005 : Checked 2005 2037 := ofBlock 2005 32 (by decide +kernel)
private theorem b2037 : Checked 2037 2069 := ofBlock 2037 32 (by decide +kernel)
private theorem b2069 : Checked 2069 2101 := ofBlock 2069 32 (by decide +kernel)
private theorem b2101 : Checked 2101 2133 := ofBlock 2101 32 (by decide +kernel)
private theorem b2133 : Checked 2133 2165 := ofBlock 2133 32 (by decide +kernel)
private theorem b2165 : Checked 2165 2197 := ofBlock 2165 32 (by decide +kernel)
private theorem b2197 : Checked 2197 2229 := ofBlock 2197 32 (by decide +kernel)
private theorem b2229 : Checked 2229 2261 := ofBlock 2229 32 (by decide +kernel)
private theorem b2261 : Checked 2261 2293 := ofBlock 2261 32 (by decide +kernel)
private theorem b2293 : Checked 2293 2325 := ofBlock 2293 32 (by decide +kernel)
private theorem b2325 : Checked 2325 2357 := ofBlock 2325 32 (by decide +kernel)
private theorem b2357 : Checked 2357 2389 := ofBlock 2357 32 (by decide +kernel)
private theorem b2389 : Checked 2389 2421 := ofBlock 2389 32 (by decide +kernel)
private theorem b2421 : Checked 2421 2453 := ofBlock 2421 32 (by decide +kernel)
private theorem b2453 : Checked 2453 2473 := ofBlock 2453 20 (by decide +kernel)

private theorem interval : Checked 1237 2473 :=
  combine
    (combine
      (combine
        (combine
          (combine (combine b1237 b1269) b1301)
          (combine b1333 b1365))
        (combine
          (combine (combine b1397 b1429) b1461)
          (combine b1493 b1525)))
      (combine
        (combine
          (combine (combine b1557 b1589) b1621)
          (combine b1653 b1685))
        (combine
          (combine (combine b1717 b1749) b1781)
          (combine b1813 b1845))))
    (combine
      (combine
        (combine
          (combine (combine b1877 b1909) b1941)
          (combine b1973 b2005))
        (combine
          (combine (combine b2037 b2069) b2101)
          (combine b2133 b2165)))
      (combine
        (combine
          (combine (combine b2197 b2229) b2261)
          (combine b2293 b2325))
        (combine (combine b2357 b2389) (combine b2421 b2453))))

private lemma arithmetic {n : ℕ} (lo : 1236 < n) (hi : n ≤ 2472)
    (hc : ¬ n.Prime) (ho : Odd n) (cop : Nat.Coprime n 7)
    (hf : 7 ^ (n - 1) ≡ 1 [MOD n]) : 7 ∣ n ^ 2 - 1 ∨ n = 1825 := by
  have ht := interval n lo (Nat.lt_succ_of_le hi)
  unfold check at ht
  rcases of_decide_eq_true ht with h | h | h | h | h | h
  · exact False.elim (one_ne_zero ((Nat.odd_iff.mp ho).symm.trans h))
  · exact False.elim ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mp
      cop.symm (Nat.dvd_of_mod_eq_zero h))
  · left
    have hs : n ^ 2 ≡ 1 [MOD 7] := by
      rw [pow_two]
      exact h
    exact hs.symm.dvd'
  · have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hb : n.minFac ≤ 49 := by
      by_contra! hlarge
      have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hc
      have hm : 50 ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hlarge 2
      exact (by decide : ¬ (50 : ℕ) ^ 2 ≤ 2472) (hm.trans (hs.trans hi))
    have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial hp.pos hb)
    rw [h] at hd
    exact False.elim (hp.not_dvd_one hd)
  · have he : n - 1 < 2 ^ 12 := lt_of_le_of_lt ((Nat.sub_le n 1).trans hi) (by decide)
    have hm : power n 12 (n - 1) % n = 1 % n := (power_correct n 12 (n - 1) he).trans hf
    rw [Nat.mod_eq_of_lt (by omega : 1 < n)] at hm
    exact False.elim (h hm)
  · exact Or.inr h

-- The cube of the assumed identity has exponent 73² + 2 · 73.
private lemma cubed (n e2 : ℕ) (hn : n = 73 * 25) (he2 : e2 = 73 * 73)
    (h : (X ^ 7 - 1 : (ZMod 73)[X]) ∣ (X - 1) ^ n - (X ^ n - 1)) :
    (X ^ 7 - 1 : (ZMod 73)[X]) ∣
      (X ^ e2 - 1) * (X ^ 73 - 1) ^ 2 - (X ^ n - 1) ^ 3 := by
  let _ : Fact (Nat.Prime 73) := ⟨by decide⟩
  have hc : (X ^ 7 - 1 : (ZMod 73)[X]) ∣
      ((X - 1 : (ZMod 73)[X]) ^ n) ^ 3 - (X ^ n - 1) ^ 3 := by
    rcases h with ⟨q, hq⟩
    refine ⟨q * (((X - 1 : (ZMod 73)[X]) ^ n) ^ 2 +
      ((X - 1 : (ZMod 73)[X]) ^ n) * (X ^ n - 1) + (X ^ n - 1) ^ 2), ?_⟩
    rw [show ((X - 1 : (ZMod 73)[X]) ^ n) ^ 3 - (X ^ n - 1) ^ 3 =
      (((X - 1 : (ZMod 73)[X]) ^ n) - (X ^ n - 1)) *
      (((X - 1 : (ZMod 73)[X]) ^ n) ^ 2 +
        ((X - 1 : (ZMod 73)[X]) ^ n) * (X ^ n - 1) +
        (X ^ n - 1) ^ 2) by ring, hq]
    ring
  have he : ((X - 1 : (ZMod 73)[X]) ^ n) ^ 3 =
      (X ^ e2 - 1) * (X ^ 73 - 1) ^ 2 := by
    have hn3 : n * 3 = 73 * 75 := by omega
    rw [← pow_mul, hn3, pow_mul (X - 1 : (ZMod 73)[X]) 73 75,
      sub_pow_char (p := 73) (X : (ZMod 73)[X]) 1, one_pow,
      show (75 : ℕ) = 73 + 2 by decide, pow_add,
      sub_pow_char (p := 73) (X ^ 73 : (ZMod 73)[X]) 1, one_pow,
      ← pow_mul, ← he2]
  simpa only [he] using hc

-- Evaluate at z³. The exponents 73², 73 and n become 6, 2 and 1.
private lemma atSeventhRoot {R : Type*} [CommRing R] (f : ZMod 73 →+* R)
    (z : R) (hz : z ^ 7 = 1) (n e2 : ℕ) (hn : n = 73 * 25)
    (he2 : e2 = 73 * 73)
    (h : (X ^ 7 - 1 : (ZMod 73)[X]) ∣ (X - 1) ^ n - (X ^ n - 1)) :
    z * (z - 1) ^ 3 - (1 - z) * (z ^ 2 - 1) ^ 2 = 0 := by
  have hz3 : (z ^ 3) ^ 7 = 1 := by
    rw [← pow_mul, Nat.mul_comm 3 7, pow_mul, hz, one_pow]
  have hv := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero f (z ^ 3) (cubed n e2 hn he2 h)
    (by rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_one, hz3, sub_self])
  have h6 : (z ^ 3) ^ e2 = z ^ 6 := by
    have hmod : 3 * e2 % 7 = 6 := by rw [he2]
    rw [← pow_mul, pow_eq_pow_mod (3 * e2) hz, hmod]
  have h2 : (z ^ 3) ^ 73 = z ^ 2 := by
    rw [← pow_mul, pow_eq_pow_mod (3 * 73) hz]
  have h1 : (z ^ 3) ^ n = z := by
    rw [hn, ← pow_mul, pow_eq_pow_mod (3 * (73 * 25)) hz,
      show 3 * (73 * 25) % 7 = 1 by decide, pow_one]
  simp only [eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_one, h6, h2, h1] at hv
  have hx : z * (z ^ 6 - 1) = 1 - z := by
    rw [mul_sub, ← pow_succ', hz, mul_one]
  rw [← sub_eq_zero.mp hv, ← mul_assoc, hx, sub_self]

private lemma impossible (n e2 : ℕ) (hn : n = 73 * 25) (he2 : e2 = 73 * 73)
    (h : (X ^ 7 - 1 : (ZMod 73)[X]) ∣ (X - 1) ^ n - (X ^ n - 1)) :
    False := by
  let _ : Fact (Nat.Prime 73) := ⟨by decide⟩
  let g : (ZMod 73)[X] := X ^ 7 - 1
  let r : (ZMod 73)[X] := X * (X - 1) ^ 3 - (1 - X) * (X ^ 2 - 1) ^ 2
  have hz : AdjoinRoot.root g ^ 7 = 1 := by
    have hg : AdjoinRoot.mk g (X ^ 7 - 1) = 0 := AdjoinRoot.mk_self
    rwa [map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero] at hg
  have hd : g ∣ r := by
    apply AdjoinRoot.mk_eq_zero.mp
    simp only [r, map_sub, map_mul, map_pow, AdjoinRoot.mk_X, map_one]
    exact atSeventhRoot (AdjoinRoot.of g) (AdjoinRoot.root g) hz n e2 hn he2 h
  have hn : r ≠ 0 := by
    intro hr
    have he := congrArg (Polynomial.eval (0 : ZMod 73)) hr
    simp [r, pow_two] at he
  have hg : g.natDegree = 7 := by
    simpa only [C_1] using (natDegree_X_pow_sub_C (n := 7) (r := (1 : ZMod 73)))
  have hr : r.natDegree ≤ 5 := by
    have hx : (X : (ZMod 73)[X]).natDegree ≤ 1 := natDegree_X.le
    have ho : (1 : (ZMod 73)[X]).natDegree ≤ 0 := natDegree_one.le
    have h2 := natDegree_pow_le_of_le 2 hx
    exact natDegree_sub_le_of_le
      (natDegree_mul_le_of_le hx (natDegree_pow_le_of_le 3 (natDegree_sub_le_of_le hx ho)))
      (natDegree_mul_le_of_le (natDegree_sub_le_of_le ho hx)
        (natDegree_pow_le_of_le 2 (natDegree_sub_le_of_le h2 ho)))
  have hh := natDegree_le_of_dvd hd hn
  rw [hg] at hh
  exact (by decide : ¬ (7 : ℕ) ≤ 5) (hh.trans hr)

private lemma exclude1825 (n : ℕ) (hn : n = 1825)
    (h : (X ^ 7 - 1 : (ZMod n)[X]) ^ Nat.minFac n ∣
      (X - 1) ^ n - (X ^ n - 1)) : False := by
  have hd := (dvd_pow_self (X ^ 7 - 1 : (ZMod n)[X]) (Nat.minFac_pos n).ne').trans h
  have hdiv : 73 ∣ n := by rw [hn]; decide
  let χ : ZMod n →+* ZMod 73 := ZMod.castHom hdiv (ZMod 73)
  have hn' : n = 73 * 25 := by rw [hn]
  have h' : (X ^ 7 - 1 : (ZMod 73)[X]) ∣ (X - 1) ^ n - (X ^ n - 1) := by
    simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one] using Polynomial.map_dvd χ hd
  exact impossible n (73 * 73) hn' rfl h'

end AgrawalSeven2472

theorem OMA.solution : OMA.R_wp_agrawal_s_conjecture_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi hc ho cop _ _ _ hf _ hp
  rcases AgrawalSeven2472.arithmetic lo hi hc ho cop hf with h | hEq
  · exact h
  · exact False.elim (AgrawalSeven2472.exclude1825 n hEq hp)
