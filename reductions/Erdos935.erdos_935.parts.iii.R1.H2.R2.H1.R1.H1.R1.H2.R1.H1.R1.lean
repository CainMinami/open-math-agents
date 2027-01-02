import OMAReductions.R_Erdos935_erdos_935_parts_iii_R1_H2_R2_H1_R1_H1_R1_H2_R1

-- Credit: @Qwert-ly

/-!
# Square coordinates of Pell units

Descend by the least positive unit, then pass to subsequences of its powers.
At multiples of four a second descent, this time in the negative Pell equation
with coefficient two, rules out a square unconditionally. Every other index
above two has an odd prime divisor p. In the corresponding subsequence let
x be the first coordinate at index one. The quotient at p by x is congruent
to ±p modulo x, so a square at p forces x and the quotient to be squares
or both to be p times squares. The two remaining questions involve only
the scalar Chebyshev recurrence.
-/

namespace OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1

open scoped Classical

private def pell (d u v : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n + 1 =>
    let r := pell d u v n
    (u * r.1 + d * v * r.2, v * r.1 + u * r.2)

private def X (d u v n : ℕ) := (pell d u v n).1
private def Y (d u v n : ℕ) := (pell d u v n).2

private lemma stepX (d u v n : ℕ) :
    X d u v (n + 1) = u * X d u v n + d * v * Y d u v n := by
  simp only [X, Y, pell]

private lemma stepY (d u v n : ℕ) :
    Y d u v (n + 1) = v * X d u v n + u * Y d u v n := by
  simp only [X, Y, pell]

private lemma firstPower (d u v : ℕ) : X d u v 1 = u ∧ Y d u v 1 = v := by
  simp [X, Y, pell]

private lemma addPower (d u v m n : ℕ) :
    X d u v (m + n) = X d u v m * X d u v n + d * Y d u v m * Y d u v n ∧
    Y d u v (m + n) = Y d u v m * X d u v n + X d u v m * Y d u v n := by
  induction n with
  | zero => simp [X, Y, pell]
  | succ n ih =>
    rw [← Nat.add_assoc m n 1]
    constructor
    · rw [stepX, ih.1, ih.2, stepX, stepY]
      ring
    · rw [stepY, ih.1, ih.2, stepX, stepY]
      ring

private lemma normPower {d u v : ℕ} (hu : u^2 = 1 + d*v^2) (n : ℕ) :
    X d u v n ^ 2 = 1 + d * Y d u v n ^ 2 := by
  induction n with
  | zero => simp [X, Y, pell]
  | succ n ih =>
    rw [stepX, stepY]
    zify at hu ih ⊢
    linear_combination ((u : ℤ)^2 - (d : ℤ)*(v : ℤ)^2) * ih + hu

private lemma doublePower {d u v : ℕ} (hu : u^2 = 1 + d*v^2) (n : ℕ) :
    X d u v (2*n) + 1 = 2 * X d u v n ^ 2 ∧
    Y d u v (2*n) = 2 * X d u v n * Y d u v n := by
  rw [two_mul n, (addPower d u v n n).1, (addPower d u v n n).2]
  constructor
  · nlinarith only [normPower hu n]
  · ring

private lemma grow {d u v : ℕ} (hu : u^2 = 1 + d*v^2) (hu1 : 1 < u) :
    StrictMono (X d u v) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hp : 0 < X d u v n := by
    by_contra! h
    have he := normPower hu n
    rw [show X d u v n = 0 by omega, zero_pow (by decide : 2 ≠ 0)] at he
    omega
  have h := Nat.mul_lt_mul_of_pos_right hu1 hp
  rw [one_mul] at h
  rw [stepX]
  exact lt_of_lt_of_le h (Nat.le_add_right _ _)

private lemma subsequence {d u v : ℕ} (hu : u^2 = 1 + d*v^2) (m n : ℕ) :
    X d u v (m*(n+2)) + X d u v (m*n) =
      2 * X d u v m * X d u v (m*(n+1)) := by
  rw [show m*(n+2) = m + m*(n+1) by ring, (addPower d u v m (m*(n+1))).1,
    show m*(n+1) = m + m*n by ring, (addPower d u v m (m*n)).1,
    (addPower d u v m (m*n)).2]
  have h := normPower hu m
  zify at h ⊢
  linear_combination - (X d u v (m*n) : ℤ) * h

-- Multiplication by the inverse unit. The comparison of the slopes follows
-- by cross multiplication of the two norm equations.
private lemma inverseStep {d u v t y : ℤ} (hd : 0 < d) (hu : 1 < u) (hv : 0 < v)
    (hy : 0 < y) (e : u^2 = 1 + d*v^2) (f : t^2 = 1 + d*y^2) (hlt : u < t) :
    ∃ a b : ℤ, 0 ≤ a ∧ 0 < b ∧ a < t ∧ a^2 = 1 + d*b^2 ∧
      t = u*a + d*v*b ∧ y = v*a + u*b := by
  let a := t*u - d*y*v
  let b := y*u - t*v
  have hu0 : 0 < u := by omega
  have ht : 0 < t := by omega
  have hsq : u^2 < t^2 := (sq_lt_sq₀ hu0.le ht.le).mpr hlt
  have hvy : v^2 < y^2 := by
    apply (mul_lt_mul_iff_right₀ hd).mp
    linarith only [e, f, hsq]
  have hb : 0 < b := by
    change 0 < y*u - t*v
    apply sub_pos.mpr
    apply (sq_lt_sq₀ (mul_nonneg ht.le hv.le) (mul_nonneg hy.le hu0.le)).mp
    nlinarith only [hvy, congrArg (fun r => r * v^2) f, congrArg (fun r => r * y^2) e]
  have hta : t*a = u + d*y*b := by
    unfold a b
    linear_combination u * f
  have ha : 0 ≤ a := by
    apply (mul_le_mul_iff_right₀ ht).mp
    rw [mul_zero, hta]
    exact add_nonneg hu0.le (mul_nonneg (mul_nonneg hd.le hy.le) hb.le)
  have eqt : t = u*a + d*v*b := by
    unfold a b
    linear_combination -t * e
  refine ⟨a, b, ha, hb, ?_, ?_, eqt, ?_⟩
  · nlinarith only [eqt, mul_le_mul_of_nonneg_right hu.le ha,
      mul_pos (mul_pos hd hv) hb]
  · unfold a b
    linear_combination (u^2 - d*v^2) * f + e
  · unfold a b
    linear_combination -y * e

private lemma allPowers {d u v : ℕ} (hd : 0 < d) (hu : 1 < u) (hv : 0 < v)
    (e : u^2 = 1 + d*v^2)
    (least : ∀ a w : ℕ, 0 < w → a^2 = 1 + d*w^2 → u ≤ a)
    (t y : ℕ) (hy : 0 < y) (f : t^2 = 1 + d*y^2) :
    ∃ k : ℕ, 0 < k ∧ t = X d u v k ∧ y = Y d u v k := by
  induction t using Nat.strong_induction_on generalizing y with
  | h t ih =>
    rcases (least t y hy f).eq_or_lt with he | hlt
    · subst t
      have h : y^2 = v^2 := Nat.mul_left_cancel hd (Nat.add_left_cancel (f.symm.trans e))
      have hyv := (sq_eq_sq₀ (Nat.zero_le y) (Nat.zero_le v)).mp h
      exact ⟨1, by decide, (firstPower d u v).1.symm, hyv.trans (firstPower d u v).2.symm⟩
    obtain ⟨a, b, ha, hb, hat, ea, et, ey⟩ :=
      inverseStep (d := (d : ℤ)) (u := u) (v := v) (t := t) (y := y)
        (by exact_mod_cast hd) (by exact_mod_cast hu) (by exact_mod_cast hv)
        (by exact_mod_cast hy) (by exact_mod_cast e) (by exact_mod_cast f)
        (by exact_mod_cast hlt)
    lift a to ℕ using ha
    have hb0 : 0 ≤ b := hb.le
    lift b to ℕ using hb0
    obtain ⟨k, hk, hkx, hky⟩ := ih a (by exact_mod_cast hat) b
      (by exact_mod_cast hb) (by exact_mod_cast ea)
    refine ⟨k+1, by omega, ?_, ?_⟩
    · rw [stepX, ← hkx, ← hky]
      exact_mod_cast et
    · rw [stepY, ← hkx, ← hky]
      exact_mod_cast ey

private lemma splitSquare {a b z : ℕ} (hc : a.Coprime b) (he : a*b = z^2) :
    ∃ r s : ℕ, a = r^2 ∧ b = s^2 := by
  obtain ⟨r, hr⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.gcd_eq_one) he
  obtain ⟨s, hs⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.symm.gcd_eq_one)
    ((Nat.mul_comm b a).trans he)
  exact ⟨r, s, hr, hs⟩

-- A square first coordinate of norm one for d = 2 is trivial.
private lemma squareNormTwo {r b : ℕ} (e : (r^2)^2 = 1 + 2*b^2) : r^2 = 1 := by
  have hodd : r % 2 = 1 := by
    by_contra h
    obtain ⟨m, hm⟩ : 2 ∣ r := ⟨r/2, by omega⟩
    rw [hm] at e
    ring_nf at e
    omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, r = 2*m+1 := ⟨r/2, by omega⟩
  let k := m^2+m
  have hr : r^2 = 4*k+1 := by rw [hm]; unfold k; ring
  have hc : Nat.Coprime (4*k) (2*k+1) := by
    apply Nat.coprime_of_dvd'
    intro p _ hp hq
    have h : p ∣ 1 + 4*k*(k+1) := by
      rw [show 1 + 4*k*(k+1) = (2*k+1)^2 by ring]
      exact dvd_pow hq (by decide : 2 ≠ 0)
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_left hp (k+1))).mp h
  rw [hr] at e
  have he : 4*k*(2*k+1) = b^2 := by nlinarith only [e]
  obtain ⟨s, _, hs, _⟩ := splitSquare hc he
  have hsr : s < r := (sq_lt_sq₀ (Nat.zero_le s) (Nat.zero_le r)).mp (by omega)
  have hle := (sq_le_sq₀ (Nat.zero_le (s+1)) (Nat.zero_le r)).mpr (by omega)
  have hs0 : s = 0 := by nlinarith only [hle, hs, hr, Nat.zero_le s]
  rw [hs0] at hs
  omega

-- Keep the sign of z in the last relation. Under multiplication by
-- 3 + 2√2 the two branches exchange, by reflecting a or c respectively.
private def Factors (z w : ℕ) : Prop :=
  ∃ a c : ℕ, 4*a*c = 1 + a^2 + 2*c^2 ∧ w+1 = 2*a*c ∧
    (z+1+2*a^2 = 4*a*c ∨ z+4*a*c = 1+2*a^2)

private lemma nextFactors {z w : ℕ} (h : Factors z w) :
    Factors (3*z+4*w) (2*z+3*w) := by
  obtain ⟨a, c, hn, hw, hz | hz⟩ := h
  · have ha : a ≤ 4*c := by
      by_contra! h
      nlinarith [Nat.mul_le_mul_left a h.le]
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le ha
    have hb2 : b^2 + 8*a*c = 16*c^2 + a^2 := by
      nlinarith only [congrArg (fun t => t^2) hb, congrArg (fun t => t*a) hb]
    have hbc : b*c + a*c = 4*c^2 := by nlinarith only [congrArg (fun t => t*c) hb]
    refine ⟨b, c, ?_, ?_, Or.inr ?_⟩ <;> nlinarith only [hn, hw, hz, hb2, hbc]
  · have hc : c ≤ 2*a := by
      by_contra! h
      nlinarith [Nat.mul_le_mul_left c h.le]
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hc
    have hb2 : b^2 + 4*a*c = 4*a^2 + c^2 := by
      nlinarith only [congrArg (fun t => t^2) hb, congrArg (fun t => t*c) hb]
    have hab : a*b + a*c = 2*a^2 := by nlinarith only [congrArg (fun t => t*a) hb]
    refine ⟨a, b, ?_, ?_, Or.inl ?_⟩ <;> nlinarith only [hn, hw, hz, hb2, hab]

private lemma negativePell (z w : ℕ) (e : z^2+1 = 2*w^2) : Factors z w := by
  induction w using Nat.strong_induction_on generalizing z with
  | h w ih =>
    by_cases hw : w ≤ 2
    · have hz : z ≤ 2 := by
        by_contra! h
        have h3 : 3 ≤ z := by omega
        nlinarith only [e, (sq_le_sq₀ (Nat.zero_le w) (Nat.zero_le 2)).mpr hw,
          (sq_le_sq₀ (Nat.zero_le 3) (Nat.zero_le z)).mpr h3]
      have hw1 : w = 1 := by
        by_contra h
        interval_cases w <;> (try exact h rfl) <;> interval_cases z <;> norm_num at e
      have hz1 : z = 1 := (sq_eq_sq₀ (Nat.zero_le z) (Nat.zero_le 1)).mp (by
        rw [hw1] at e
        nlinarith)
      subst z
      subst w
      exact ⟨1, 1, by decide, by decide, Or.inl (by decide)⟩
    have h3 : 3 ≤ w := by omega
    have hw2 : 9 ≤ w^2 := by
      exact (sq_le_sq₀ (Nat.zero_le 3) (Nat.zero_le w)).mpr h3
    have hwz : w < z := (sq_lt_sq₀ (Nat.zero_le w) (Nat.zero_le z)).mp
      (by nlinarith only [hw2, e])
    have ha : 4*w ≤ 3*z :=
      (sq_le_sq₀ (Nat.zero_le (4*w)) (Nat.zero_le (3*z))).mp (by nlinarith only [hw2, e])
    have hb : 2*z ≤ 3*w :=
      (sq_le_sq₀ (Nat.zero_le (2*z)) (Nat.zero_le (3*w))).mp (by nlinarith only [hw2, e])
    obtain ⟨a, ea⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨b, eb⟩ := Nat.exists_eq_add_of_le hb
    have en : a^2+1 = 2*b^2 := by
      zify at ea eb e ⊢
      linear_combination e - ((a : ℤ) + 3*(z : ℤ) - 4*(w : ℤ)) * ea
        + 2 * ((b : ℤ) + 3*(w : ℤ) - 2*(z : ℤ)) * eb
    have h := nextFactors (ih b (by omega) a en)
    rwa [show 3*a+4*b = z by omega, show 2*a+3*b = w by omega] at h

private lemma noFourth {x w z : ℕ} (hx : 1 < x)
    (hw : w+1 = 2*x^2) (hz : z^2+1 = 2*w^2) : False := by
  obtain ⟨a, c, hn, he, _⟩ := negativePell z w hz
  have hc : a.Coprime c := by
    apply Nat.coprime_of_dvd'
    intro p _ ha hp
    have h : p ∣ 1 + (a^2 + 2*c^2) := by
      rw [← Nat.add_assoc, ← hn]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha 4) c
    exact (Nat.dvd_add_left (dvd_add (dvd_pow ha (by decide : 2 ≠ 0))
      (dvd_mul_of_dvd_right (dvd_pow hp (by decide : 2 ≠ 0)) 2))).mp h
  have hac : a*c = x^2 := by nlinarith only [he, hw]
  obtain ⟨r, _, hr, _⟩ := splitSquare hc hac
  obtain ⟨b, hb⟩ : ∃ b : ℕ, a^2 = 1 + 2*b^2 := by
    rcases le_total a c with h | h
    · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
      exact ⟨b, by nlinarith only [hn]⟩
    · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
      exact ⟨b, by nlinarith only [hn]⟩
  rw [hr] at hb
  have ha := hr.trans (squareNormTwo hb)
  rw [ha] at hn hac
  have hc1 : c = 1 := by
    by_contra h
    rcases (show c = 0 ∨ 2 ≤ c by omega) with h0 | h2
    · rw [h0] at hn
      omega
    · nlinarith only [hn, Nat.mul_le_mul_left c h2]
  rw [hc1] at hac
  have hx2 := (sq_lt_sq₀ (Nat.zero_le 1) (Nat.zero_le x)).mpr hx
  nlinarith only [hac, hx2]

-- The signed quotient at an odd index is congruent to the index
-- modulo every divisor of x. Multiplying by the sign avoids division.
private lemma oddTerm {x : ℕ} (hx : 0 < x) (f : ℕ → ℕ) (h0 : f 0 = 1) (h1 : f 1 = x)
    (recF : ∀ i, f (i+2) + f i = 2*x*f (i+1)) (n : ℕ) :
    ∃ q : ℕ, f (2*n+1) = x*q ∧ ∀ g : ℕ, g ∣ x →
      (-1 : ZMod g)^n * (f (2*n) : ZMod g) = 1 ∧
      (-1 : ZMod g)^n * (q : ZMod g) = ((2*n+1 : ℕ) : ZMod g) := by
  induction n with
  | zero => exact ⟨1, by simp [h1], fun g _ => by simp [h0]⟩
  | succ n ih =>
    obtain ⟨q, hq, hmod⟩ := ih
    have he : f (2*(n+1)) + f (2*n) = 2*x*f (2*n+1) := by
      rw [show 2*(n+1) = 2*n+2 by ring]
      exact recF (2*n)
    have ho : f (2*(n+1)+1) + x*q = x*(2*f (2*(n+1))) := by
      rw [← hq, show 2*(n+1)+1 = 2*n+1+2 by ring, recF (2*n+1),
        show 2*n+1+1 = 2*(n+1) by ring]
      ring
    have hdiv : x ∣ f (2*(n+1)+1) :=
      (Nat.dvd_add_left (dvd_mul_right x q)).mp ⟨_, ho⟩
    obtain ⟨r, hr⟩ := hdiv
    rw [hr, ← Nat.left_distrib] at ho
    have hsum := Nat.mul_left_cancel hx ho
    refine ⟨r, hr, ?_⟩
    intro g hg
    obtain ⟨he0, ho0⟩ := hmod g hg
    have he1 := congrArg (fun t : ℕ => (t : ZMod g)) he
    have ho1 := congrArg (fun t : ℕ => (t : ZMod g)) hsum
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at he1 ho1 ho0 ⊢
    rw [(ZMod.natCast_eq_zero_iff x g).mpr hg, mul_zero, zero_mul] at he1
    rw [pow_succ]
    have he2 : (-1 : ZMod g)^n * (-1) * (f (2*(n+1)) : ZMod g) = 1 := by
      linear_combination he0 - (-1 : ZMod g)^n * he1
    refine ⟨he2, ?_⟩
    linear_combination ho0 - (-1 : ZMod g)^n * ho1 + 2 * he2

private lemma primeQuotient {x p : ℕ} (hx : 0 < x) (hp : p.Prime) (hp2 : 2 < p)
    (f : ℕ → ℕ) (h0 : f 0 = 1) (h1 : f 1 = x)
    (recF : ∀ i, f (i+2) + f i = 2*x*f (i+1)) :
    ∃ q : ℕ, f p = x*q ∧ (Nat.gcd x q = 1 ∨ Nat.gcd x q = p) := by
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, p = 2*n+1 := ⟨p/2, by omega⟩
  obtain ⟨q, hq, hmod⟩ := oddTerm hx f h0 h1 recF n
  refine ⟨q, hn.symm ▸ hq, (Nat.dvd_prime hp).mp ?_⟩
  have h := (hmod (Nat.gcd x q) (Nat.gcd_dvd_left x q)).2
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr (Nat.gcd_dvd_right x q), mul_zero, ← hn] at h
  exact (ZMod.natCast_eq_zero_iff _ _).mp h.symm

private lemma primeForms {x q z p : ℕ} (hp : p.Prime)
    (hg : Nat.gcd x q = 1 ∨ Nat.gcd x q = p) (he : x*q = z^2) :
    (∃ a b : ℕ, x = a^2 ∧ q = b^2) ∨
    (∃ a b : ℕ, x = p*a^2 ∧ q = p*b^2) := by
  rcases hg with h | h
  · exact Or.inl (splitSquare h he)
  have hpx : p ∣ x := h ▸ Nat.gcd_dvd_left x q
  have hpq : p ∣ q := h ▸ Nat.gcd_dvd_right x q
  have hpz2 : p ∣ z^2 := by rw [← he]; exact dvd_mul_of_dvd_left hpx q
  have hpz : p ∣ z := hp.dvd_of_dvd_pow hpz2
  obtain ⟨u, rfl⟩ := hpx
  obtain ⟨v, rfl⟩ := hpq
  obtain ⟨w, rfl⟩ := hpz
  rw [Nat.gcd_mul_left] at h
  have hc : u.Coprime v := Nat.mul_left_cancel hp.pos (h.trans (Nat.mul_one p).symm)
  have he' : u*v = w^2 := by
    apply Nat.mul_left_cancel (pow_pos hp.pos 2)
    calc
      p^2*(u*v) = p*u*(p*v) := by ring
      _ = (p*w)^2 := he
      _ = p^2*w^2 := by ring
  obtain ⟨a, b, ha, hb⟩ := splitSquare hc he'
  exact Or.inr ⟨a, b, by rw [ha], by rw [hb]⟩

private lemma thirdTerm {x q : ℕ} (hx : 1 < x) (f : ℕ → ℕ)
    (h0 : f 0 = 1) (h1 : f 1 = x) (recF : ∀ i, f (i+2) + f i = 2*x*f (i+1))
    (hq : f 3 = x*q) : q + 3 = 4*x^2 := by
  have h2 : f 2 + f 0 = 2*x*f 1 := recF 0
  have h3 : f 3 + f 1 = 2*x*f 2 := recF 1
  rw [h0, h1] at h2
  rw [hq, h1] at h3
  have h : q + 1 = 2*f 2 := by
    apply Nat.mul_left_cancel (show 0 < x by omega)
    nlinarith only [h3]
  nlinarith only [h2, h]

private lemma thirdGap {x b : ℕ} (hx : 1 < x) (h : b^2 + 3 = 4*x^2) : False := by
  have hlt : b < 2*x := (sq_lt_sq₀ (Nat.zero_le b) (Nat.zero_le (2*x))).mp (by nlinarith)
  have hle := (sq_le_sq₀ (Nat.zero_le (b+1)) (Nat.zero_le (2*x))).mpr (by omega)
  have hb : b ≤ 1 := by nlinarith only [h, hle]
  have hx2 : 2 ≤ x := by omega
  nlinarith only [h, (sq_le_sq₀ (Nat.zero_le b) (Nat.zero_le 1)).mpr hb,
    (sq_le_sq₀ (Nat.zero_le 2) (Nat.zero_le x)).mpr hx2]

private lemma thirdMod {a b : ℕ} (h : 3*b^2 + 3 = 4*(3*a^2)^2) : False := by
  have he : b^2 + 1 = 12*a^4 := by nlinarith only [h]
  have hm := congrArg (fun t : ℕ => (t : ZMod 3)) he
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, Nat.cast_pow] at hm
  have h3 : (12 : ZMod 3) = 0 := by decide
  rw [h3, zero_mul] at hm
  exact (show ∀ r : ZMod 3, r^2 + 1 ≠ 0 by decide) b hm

private lemma evenSquare {d u v m z : ℕ} (hu : u^2 = 1 + d*v^2) (hu1 : 1 < u)
    (hm : 1 < m) (hsq : X d u v (2*m) = z^2) :
    u < X d u v m ∧ X d u v m ^ 2 = 1 + d * Y d u v m ^ 2 ∧
    z^2 + 1 = 2 * X d u v m ^ 2 ∧ ¬ 2 ∣ m := by
  have h := (doublePower hu m).1
  rw [hsq] at h
  have hlt := grow hu hu1 hm
  rw [(firstPower d u v).1] at hlt
  refine ⟨hlt, normPower hu m, h, ?_⟩
  rintro ⟨j, rfl⟩
  have hj : 0 < j := by omega
  have hx := grow hu hu1 hj
  have h0 : X d u v 0 = 1 := by simp [X, pell]
  rw [h0] at hx
  exact noFourth hx (doublePower hu j).1 h

private lemma oddFactor {d u v k z : ℕ} (hu : u^2 = 1 + d*v^2) (hu1 : 1 < u)
    (hk : 2 < k) (hsq : X d u v k = z^2) :
    ∃ m p : ℕ, 0 < m ∧ p.Prime ∧ 2 < p ∧ k = m*p := by
  obtain ⟨j, hj, hodd, hjk⟩ : ∃ j : ℕ, 1 < j ∧ ¬ 2 ∣ j ∧ j ∣ k := by
    by_cases he : 2 ∣ k
    · obtain ⟨j, rfl⟩ := he
      have hj : 1 < j := by omega
      exact ⟨j, hj, (evenSquare hu hu1 hj hsq).2.2.2, dvd_mul_left j 2⟩
    · exact ⟨k, by omega, he, dvd_refl _⟩
  obtain ⟨p, hp, hpj⟩ := Nat.exists_prime_and_dvd hj.ne'
  have hp2 : 2 < p := hp.two_le.lt_of_ne (by
    intro he
    rw [← he] at hpj
    exact hodd hpj)
  obtain ⟨m, hm⟩ := hpj.trans hjk
  refine ⟨m, p, ?_, hp, hp2, hm.trans (Nat.mul_comm p m)⟩
  by_contra! h
  rw [show m = 0 by omega, mul_zero] at hm
  omega

def H1 : Prop :=
  ∀ p a b : ℕ, p.Prime → 3 < p → 1 < a^2 →
    ∀ f : ℕ → ℕ, f 0 = 1 → f 1 = a^2 →
      (∀ i, f (i+2) + f i = 2*a^2*f (i+1)) → f p ≠ (a*b)^2

def H2 : Prop :=
  ∀ p a b : ℕ, p.Prime → 3 < p → 1 < p*a^2 →
    ∀ f : ℕ → ℕ, f 0 = 1 → f 1 = p*a^2 →
      (∀ i, f (i+2) + f i = 2*(p*a^2)*f (i+1)) → f p ≠ (p*a*b)^2

theorem main : H1 → H2 → OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 d t y _ _ _ hd _ hy ht hs
  have hd0 : 0 < d := by omega
  have sol : ∃ a : ℕ, ∃ w : ℕ, 0 < w ∧ a^2 = 1 + d*w^2 := ⟨t, y, hy, ht⟩
  let u := Nat.find sol
  obtain ⟨v, hv, hu⟩ := Nat.find_spec sol
  change u^2 = 1 + d*v^2 at hu
  have least : ∀ a w : ℕ, 0 < w → a^2 = 1 + d*w^2 → u ≤ a :=
    fun a w hw he => Nat.find_min' sol ⟨w, hw, he⟩
  have hu1 : 1 < u := (sq_lt_sq₀ (Nat.zero_le 1) (Nat.zero_le u)).mp (by
    have h : 0 < d*v^2 := by positivity
    nlinarith only [h, hu])
  refine ⟨u, v, hv, hu, least, ?_⟩
  obtain ⟨k, hk, htx, hyy⟩ := allPowers hd0 hu1 hv hu least t y hy ht
  by_cases hk1 : k = 1
  · subst k
    exact Or.inl ⟨htx.trans (firstPower d u v).1, hyy.trans (firstPower d u v).2⟩
  by_cases hk2 : k = 2
  · subst k
    right
    rw [htx, hyy]
    simpa only [(firstPower d u v).1, (firstPower d u v).2] using doublePower hu 1
  exfalso
  obtain ⟨z, hz⟩ := hs
  have hsq : X d u v k = z^2 := htx.symm.trans (hz.trans (pow_two z).symm)
  obtain ⟨m, p, hm, hp, hp2, rfl⟩ := oddFactor hu hu1 (by omega : 2 < k) hsq
  let f := fun i => X d u v (m*i)
  let x := X d u v m
  have hx : 1 < x := by
    have h := grow hu hu1 hm
    rw [show X d u v 0 = 1 by simp [X, pell]] at h
    exact h
  have h0 : f 0 = 1 := by simp [f, X, pell]
  have hf : f 1 = x := by simp [f, x]
  have recF : ∀ i, f (i+2) + f i = 2*x*f (i+1) := subsequence hu m
  obtain ⟨q, hq, hg⟩ := primeQuotient (by omega : 0 < x) hp hp2 f h0 hf recF
  have he : x*q = z^2 := hq.symm.trans hsq
  rcases primeForms hp hg he with ⟨a, b, ha, hb⟩ | ⟨a, b, ha, hb⟩
  · by_cases hp3 : p = 3
    · subst p
      have h := thirdTerm hx f h0 hf recF hq
      rw [hb] at h
      exact thirdGap hx h
    apply h1 p a b hp (by omega) (ha ▸ hx) f h0 (hf.trans ha) (by rw [← ha]; exact recF)
    rw [hq, ha, hb]
    ring
  · by_cases hp3 : p = 3
    · subst p
      have h := thirdTerm hx f h0 hf recF hq
      rw [ha, hb] at h
      exact thirdMod h
    apply h2 p a b hp (by omega) (ha ▸ hx) f h0 (hf.trans ha) (by rw [← ha]; exact recF)
    rw [hq, ha, hb]
    ring

end OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1
