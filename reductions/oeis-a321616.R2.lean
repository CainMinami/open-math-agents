import OMAStatements.S_oeis_a321616

-- Reduction oeis-a321616.R2 of A321616: Primes p = k^2 + (k-1)^2 such that k^p - (k-1)^p is prime.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a321616_R2

/-
Write d = a-b and n = (a^p-b^p)/d. The geometric sum reduces to
p b^(p-1) modulo d. Since p = a²+b², this is twice the square b^(p+1).
Thus the Jacobi symbol of n modulo d is the symbol of 2 modulo d.
Multiplying d by the reciprocity sign gives D. If n is prime, Euler's
criterion then determines D^(n/2) modulo n from d alone.

The two cases allow further witnesses when this one power test passes.
The bounds on x and y mean that they are at most the ceiling of the
cube root of n. For example, a divisor in that range gives a zero symbol.
For a = 34 and b = 11, the witnesses 1 and 5 have equal symbols, yet
5 has no square root modulo the divisor 22817437. For a = 41 and b = 14,
the signed gap is -27. Both 3 and -81 are nonsquares modulo the divisor
449072251. These examples illustrate the two alternatives.

The lower bound and finite Fermat witness approach build on the
observations of @AllInStride in public note 981894.
-/

/-- Positive gap character. Two small integers of the same character can certify
that their product has no square root. A zero character detects a common divisor. -/
def H1 : Prop :=
  ∀ a b : ℕ, 0 < b → b + 3 ≤ a → ¬ (IsSquare a ∧ IsSquare b) →
  let p := a ^ 2 + b ^ 2
  let d := a - b
  let n := (a ^ p - b ^ p) / d
  let D := (-1 : ZMod n) ^ (d / 2) * d
  p.Prime → 1024 < p → jacobiSym 2 d = 1 →
  (∀ k : ℕ, 1 ≤ k → k ≤ 2*p → (2*k*p+1).Prime →
    a ^ p % (2*k*p+1) ≠ b ^ p % (2*k*p+1)) →
  D ^ (n / 2) ≠ 1 ∨
    ∃ x y : ℕ, 0 < x ∧ (x-1)^3 < n ∧ 0 < y ∧ (y-1)^3 < n ∧
      jacobiSym x n = jacobiSym y n ∧
      (jacobiSym x n = 0 ∨ ¬ IsSquare ((x : ZMod n) * y))

/-- Negative gap character. One small integer can instead be tested alongside
its product with the signed gap. A zero character detects a common divisor. -/
def H2 : Prop :=
  ∀ a b : ℕ, 0 < b → b + 3 ≤ a → ¬ (IsSquare a ∧ IsSquare b) →
  let p := a ^ 2 + b ^ 2
  let d := a - b
  let n := (a ^ p - b ^ p) / d
  let D := (-1 : ZMod n) ^ (d / 2) * d
  p.Prime → 1024 < p → jacobiSym 2 d = -1 →
  (∀ k : ℕ, 1 ≤ k → k ≤ 2*p → (2*k*p+1).Prime →
    a ^ p % (2*k*p+1) ≠ b ^ p % (2*k*p+1)) →
  D ^ (n / 2) ≠ -1 ∨
    ∃ x : ℕ, 0 < x ∧ (x-1)^3 < n ∧
      (jacobiSym x n = 0 ∨ (¬ IsSquare (x : ZMod n) ∧ ¬ IsSquare (D * x)))

lemma lower_bound {p a b : ℕ} (hp : 0 < p) (hb : b < a) :
    a ^ (p - 1) ≤ (a ^ p - b ^ p) / (a - b) := by
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hb)).2
  have hle := Nat.mul_le_mul_right b (Nat.pow_le_pow_left hb.le (p - 1))
  rw [Nat.mul_sub, ← pow_succ, Nat.sub_add_cancel hp]
  exact Nat.sub_le_sub_left (by rwa [← pow_succ, Nat.sub_add_cancel hp] at hle) _

lemma exclude_divisor {p a b r : ℕ} (hp : 0 < p) (hba : b < a)
    (hr : r.Prime) (hr₀ : a - b < r) (hr₁ : r < a ^ (p - 1))
    (h : (a : ZMod r) ^ p = (b : ZMod r) ^ p) :
    ¬ ((a ^ p - b ^ p) / (a - b)).Prime := by
  have hcong : b ^ p ≡ a ^ p [MOD r] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, h]
  have hdiv := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hba.le p)).mp hcong
  have hcop : r.Coprime (a-b) :=
    hr.coprime_iff_not_dvd.mpr (fun h' => hr₀.not_ge (Nat.le_of_dvd (by omega) h'))
  have hrQ : r ∣ (a ^ p - b ^ p) / (a - b) := by
    apply hcop.dvd_of_dvd_mul_right
    rwa [Nat.div_mul_cancel (Nat.sub_dvd_pow_sub_pow _ _ _)]
  intro hQ
  exact (ne_of_lt (hr₁.trans_le (lower_bound hp hba)))
    ((hQ.eq_one_or_self_of_dvd _ hrQ).resolve_left hr.ne_one)

lemma pair_coprime {p a b : ℕ} (hp : p.Prime) (he : p = a ^ 2 + b ^ 2)
    (hb : 0 < b) (hba : b < a) : a.Coprime b := by
  have h : a.gcd b ∣ p := by
    rw [he]
    exact dvd_add (dvd_pow (Nat.gcd_dvd_left _ _) (by decide))
      (dvd_pow (Nat.gcd_dvd_right _ _) (by decide))
  have lt : a.gcd b < p :=
    lt_of_le_of_lt (Nat.le_of_dvd hb (Nat.gcd_dvd_right _ _)) (by nlinarith)
  exact (hp.eq_one_or_self_of_dvd _ h).resolve_right lt.ne

lemma gap_odd {p a b : ℕ} (hp : p.Prime) (he : p = a ^ 2 + b ^ 2)
    (hb : 0 < b) (hba : b < a) : Odd (a-b) := by
  have h : Odd p := hp.odd_of_ne_two (by nlinarith)
  rw [he, Nat.odd_iff, Nat.add_mod, sq, sq, Nat.mul_mod, Nat.mul_mod b] at h
  rw [Nat.odd_iff]
  rcases Nat.mod_two_eq_zero_or_one a with ha|ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with ht|ht <;> rw [ha, ht] at h <;> omega

lemma gap_sum {a b : ℕ} (h : b < a) (n : ℕ) :
    (a ^ (n + 1) - b ^ (n + 1)) / (a-b) ≡ (n+1) * b ^ n [MOD a-b] := by
  have hab : a ≡ b [MOD a-b] :=
    ((Nat.modEq_iff_dvd' h.le).2 (dvd_refl _)).symm
  induction n with
  | zero => simp [Nat.div_self (Nat.sub_pos_of_lt h)]; rfl
  | succ n ih =>
    have hnext : (a ^ (n + 1 + 1) - b ^ (n + 1 + 1)) / (a-b) =
        a ^ (n+1) + b * ((a ^ (n+1) - b ^ (n+1)) / (a-b)) := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt h)
      rw [Nat.div_mul_cancel (Nat.sub_dvd_pow_sub_pow _ _ _), Nat.add_mul,
        Nat.mul_assoc b, Nat.div_mul_cancel (Nat.sub_dvd_pow_sub_pow _ _ _)]
      zify [h.le, Nat.pow_le_pow_left h.le (n+1+1), Nat.pow_le_pow_left h.le (n+1)]
      simp only [pow_succ]
      ring
    rw [hnext]
    calc
      _ ≡ b ^ (n+1) + b * ((n+1) * b ^ n) [MOD a-b] :=
        (hab.pow (n+1)).add (ih.mul_left b)
      _ = _ := by ring

/-- The sum of squares fixes the remainder up to a square factor. -/
lemma gap_remainder {p a b : ℕ} (hp : 0 < p) (he : p = a ^ 2 + b ^ 2) (h : b < a) :
    (a ^ p - b ^ p) / (a-b) ≡ 2 * b ^ (p+1) [MOD a-b] := by
  have hab : a ≡ b [MOD a-b] :=
    ((Nat.modEq_iff_dvd' h.le).2 (dvd_refl _)).symm
  have hpm : p ≡ 2 * b ^ 2 [MOD a-b] := by
    rw [he, two_mul]
    exact (hab.pow 2).add_right _
  have hg := gap_sum h (p - 1)
  rw [Nat.sub_add_cancel hp] at hg
  apply (hg.trans (hpm.mul_right _)).trans
  rw [mul_assoc, ← pow_add, show 2 + (p-1) = p+1 by omega]

lemma jacobi_cong {m x y : ℕ} (h : x ≡ y [MOD m]) :
    jacobiSym x m = jacobiSym y m := by
  rw [jacobiSym.mod_left x m, jacobiSym.mod_left (y : ℤ) m, ← Int.natCast_emod,
    ← Int.natCast_emod, (show x % m = y % m from h)]

lemma gap_character {p a b : ℕ} (hp : p.Prime) (he : p = a ^ 2 + b ^ 2)
    (hb : 0 < b) (h : b < a) :
    jacobiSym (((a ^ p - b ^ p) / (a-b) : ℕ) : ℤ) (a-b) = jacobiSym 2 (a-b) := by
  have hc : b.Coprime (a-b) :=
    (Nat.coprime_sub_self_right h.le).2 (pair_coprime hp he hb h).symm
  have hs : jacobiSym (b : ℤ) (a-b) ^ 2 = 1 := by
    apply jacobiSym.sq_one
    rw [Int.gcd_natCast_natCast]
    exact hc
  have hpo : Odd p := hp.odd_of_ne_two (by nlinarith)
  obtain ⟨m, hm⟩ := hpo.add_one
  rw [jacobi_cong (gap_remainder hp.pos he h), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
    jacobiSym.mul_left, jacobiSym.pow_left, hm, ← two_mul, pow_mul, hs, one_pow, mul_one]

lemma signed_euler {q d : ℕ} (hq : q.Prime) (hqodd : Odd q) (hd : Odd d)
    (hs : jacobiSym (q : ℤ) d = jacobiSym 2 d) :
    ((-1 : ZMod q) ^ (d / 2) * d) ^ (q / 2) = (jacobiSym 2 d : ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  have hc := jacobiSym.quadratic_reciprocity hd hqodd
  rw [hs, ← jacobiSym.legendreSym.to_jacobiSym] at hc
  rw [mul_pow, ← pow_mul, ← Int.cast_natCast, ← legendreSym.eq_pow q (d : ℤ), hc,
    Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, ← mul_assoc, ← sq,
    ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, one_mul]

lemma symbol_sign {d : ℕ} (hd : Odd d) :
    jacobiSym 2 d = 1 ∨ jacobiSym 2 d = -1 := by
  apply sq_eq_one_iff.mp
  apply jacobiSym.sq_one
  have hcop : Nat.Coprime 2 d := Nat.prime_two.coprime_iff_not_dvd.mpr
    (by rw [Nat.odd_iff] at hd; omega)
  change Int.gcd ((2 : ℕ) : ℤ) (d : ℤ) = 1
  exact (Int.gcd_natCast_natCast _ _).trans hcop

lemma gap_test {p a b n : ℕ} (hp : p.Prime) (he : p = a ^ 2 + b ^ 2)
    (hb : 0 < b) (h : b < a) (hn : n = (a ^ p - b ^ p) / (a-b))
    (hq : n.Prime) :
    ((-1 : ZMod n) ^ ((a-b) / 2) * ↑(a-b)) ^ (n / 2) = (jacobiSym 2 (a-b) : ZMod n) := by
  have ha : 2 ≤ a := by omega
  have hp5 : 5 ≤ p := by nlinarith
  have hnlt : 2 < n := by
    rw [hn]
    exact lt_of_lt_of_le (lt_of_lt_of_le (show 2 < a^2 by nlinarith)
      (Nat.pow_le_pow_right (by omega) (by omega))) (lower_bound hp.pos h)
  exact signed_euler hq (hq.odd_of_ne_two hnlt.ne') (gap_odd hp he hb h)
    (by rw [hn]; exact gap_character hp he hb h)

lemma gap_twist {n : ℕ} (hn : n.Prime) (hodd : Odd n)
    (D : ZMod n) (hc : D ^ (n / 2) = -1) (t : ZMod n) :
    IsSquare t ∨ IsSquare (D*t) := by
  have : Fact n.Prime := ⟨hn⟩
  by_cases ht : t = 0
  · exact Or.inl ⟨0, by simp [ht]⟩
  have h : (t ^ (n / 2)) ^ 2 = 1 := by
    rw [← pow_mul, show n / 2 * 2 = n - 1 by rw [Nat.odd_iff] at hodd; omega]
    exact ZMod.pow_card_sub_one_eq_one ht
  rcases sq_eq_one_iff.mp h with hpos|hneg
  · exact Or.inl ((ZMod.euler_criterion n ht).2 hpos)
  · right
    by_cases hzero : D*t = 0
    · exact ⟨0, by simp [hzero]⟩
    rw [ZMod.euler_criterion n hzero, mul_pow, hc, hneg, neg_one_mul, neg_neg]

lemma paired_test {n : ℕ} (hn : n.Prime) (hodd : Odd n) (x y : ℕ)
    (h : jacobiSym x n = jacobiSym y n) : IsSquare ((x : ZMod n)*y) := by
  have : Fact n.Prime := ⟨hn⟩
  have hx : (x : ZMod n) ^ (n/2) = (y : ZMod n) ^ (n/2) := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, ← jacobiSym.legendreSym.to_jacobiSym] at h
    rw [← Int.cast_natCast, ← Int.cast_natCast (R := ZMod n) y, ← legendreSym.eq_pow,
      ← legendreSym.eq_pow, h]
  by_cases hxy : (x : ZMod n)*y = 0
  · exact ⟨0, by simp [hxy]⟩
  rw [ZMod.euler_criterion n hxy, mul_pow, hx, ← sq, ← pow_mul]
  have hy : (y : ZMod n) ≠ 0 := right_ne_zero_of_mul hxy
  rw [show n / 2 * 2 = n-1 by rw [Nat.odd_iff] at hodd; omega]
  exact ZMod.pow_card_sub_one_eq_one hy

/-- Splitting the numerator and denominator at square bases. See the square
case of the first reduction by @AliRezaei-Code. -/
lemma square_pair {p a b : ℕ} (hp : p.Prime) (he : p = a ^ 2 + b ^ 2)
    (hb : 0 < b) (hba : b < a)
    (hn : ((a ^ p - b ^ p) / (a-b)).Prime) : ¬(IsSquare a ∧ IsSquare b) := by
  have ho := hp.odd_of_ne_two (by nlinarith)
  have hx : 2 ≤ p := hp.two_le
  rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  rw [← sq] at hu hv
  subst a b
  have hvu : v < u := by nlinarith
  have hvo : 0 < v := by nlinarith
  have hu2 : 2 ≤ u := by omega
  let X := (u ^ p - v ^ p) / (u-v)
  let Y := (u ^ p + v ^ p) / (u+v)
  have hX : 1 < X := by
    apply lt_of_lt_of_le _ (lower_bound hp.pos hvu)
    have ht := Nat.pow_le_pow_right (by omega : 0 < u) (show 1 ≤ p-1 by omega)
    rw [pow_one] at ht
    omega
  have hY : 1 < Y := by
    have ht := Nat.pow_le_pow_right (by omega : 0 < u) hx
    have hu' : u < u ^ p := by nlinarith
    have hv' := Nat.le_self_pow hp.ne_zero v
    have hdiv : Y * (u+v) = u^p + v^p :=
      Nat.div_mul_cancel (ho.nat_add_dvd_pow_add_pow u v)
    by_contra! hle
    have := Nat.mul_le_mul_right (u+v) hle
    omega
  have hmul : (u ^ 2) ^ p - (v ^ 2) ^ p = Y * X * (u ^ 2 - v ^ 2) := by
    rw [pow_right_comm, pow_right_comm v, Nat.sq_sub_sq, Nat.sq_sub_sq,
      mul_mul_mul_comm Y X, show Y * (u+v) = u^p+v^p from
        Nat.div_mul_cancel (ho.nat_add_dvd_pow_add_pow u v),
      show X * (u-v) = u^p-v^p from Nat.div_mul_cancel (Nat.sub_dvd_pow_sub_pow _ _ _)]
  rw [hmul, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hba)] at hn
  have hlt : Y < Y * X := by nlinarith
  exact hlt.ne ((hn.eq_one_or_self_of_dvd Y (dvd_mul_right _ _)).resolve_left (by omega))

/-- Each tested auxiliary prime is larger than the gap and smaller than the quotient. -/
lemma sieve {p a b : ℕ} (he : p = a ^ 2 + b ^ 2) (hb : 0 < b)
    (h : b < a) (ha : 22 < a) (hn : ((a ^ p - b ^ p) / (a-b)).Prime) :
    ∀ k : ℕ, 1 ≤ k → k ≤ 2*p → (2*k*p+1).Prime →
      a ^ p % (2*k*p+1) ≠ b ^ p % (2*k*p+1) := by
  intro k hk hle hr heq
  have hp : 7 ≤ p := by nlinarith
  have hl : a-b < 2*k*p+1 := by
    have hp' : a < p := by nlinarith
    have := Nat.mul_le_mul_right p hk
    rw [Nat.mul_assoc]
    omega
  have hu : 2*k*p+1 < a ^ (p-1) := by
    have ht : p < 2*a^2 := by nlinarith
    have h' : 2*k*p ≤ 4*p^2 := by nlinarith
    have h'' : 4*p^2 < 16*a^4 := by nlinarith
    have hpw : 16*a^4+1 < a^5 := by
      have : 1 ≤ a^4 := Nat.one_le_pow _ _ (by omega)
      nlinarith [Nat.mul_le_mul_right (a^4) ha]
    exact lt_of_lt_of_le (lt_of_le_of_lt (by omega) hpw)
      (Nat.pow_le_pow_right (by omega) (by omega))
  apply exclude_divisor (by omega : 0 < p) h hr hl hu _ hn
  rw [← Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
  exact heq

lemma short_symbol {n x : ℕ} (hn : n.Prime) (hn3 : 3 ≤ n) (hx : 0 < x)
    (hlt : (x-1)^3 < n) : jacobiSym x n ≠ 0 := by
  have hxn : x < n := by
    by_contra! h
    have ht : 2 ≤ x-1 := by omega
    have hl := Nat.pow_le_pow_right (by omega : 0 < x-1) (show 2 ≤ 3 by omega)
    have : x ≤ (x-1)^2 := by nlinarith [Nat.sub_add_cancel (show 1 ≤ x by omega)]
    omega
  have hc : x.Coprime n :=
    (hn.coprime_iff_not_dvd.mpr (fun h => hxn.not_ge (Nat.le_of_dvd hx h))).symm
  have hs : jacobiSym x n ^ 2 = 1 := jacobiSym.sq_one
    ((Int.gcd_natCast_natCast _ _).trans hc)
  intro he
  simp [he] at hs

/-- Evaluate x^e modulo n one base-four digit at a time. -/
lemma residue_block (n x k e : ℕ) (hn : 1 < n) (he : e < 4^k) :
    (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun _ f t => (f (t / 4) ^ 4 * x ^ (t % 4)) % n) k e) = x ^ e % n := by
  induction k generalizing e with
  | zero =>
    rw [pow_zero] at he
    have : e = 0 := by omega
    rw [this, pow_zero, Nat.mod_eq_of_lt hn]
    rfl
  | succ k ih =>
    rw [pow_succ] at he
    have hk : e / 4 < 4 ^ k := (Nat.div_lt_iff_lt_mul (by decide)).mpr he
    change (_ ^ 4 * x ^ (e % 4)) % n = _
    rw [ih _ hk, ← Nat.mod_mul_mod, ← Nat.pow_mod, Nat.mod_mul_mod,
      ← pow_mul, ← pow_add, Nat.div_add_mod']

/-- Soundness of the finite check for one interval of first coordinates. -/
lemma bounded_by_test {p a b lo len bound : ℕ} (divisors : List ℕ)
    (ht : (List.range' lo len).all (fun a : ℕ => (List.range a).all (fun b =>
    let p := a ^ 2 + b ^ 2
    if 0 < b ∧ b + 1 < a ∧ p ≤ bound ∧ p.Prime then
      let n := (a ^ p - b ^ p) / (a - b)
      let x := a - b
      let k := (5 * p + 1) / 2
      let e := n - 1
      divisors.any (fun r => decide (r ∣ n ∧ r ≠ 1 ∧ r ≠ n)) ||
      decide (e < 4 ^ k ∧ (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun _ f t => (f (t / 4) ^ 4 * x ^ (t % 4)) % n) k e) ≠ 1)
    else true)) = true)
    (hl : lo ≤ a) (hu : a < lo + len) (hbd : p ≤ bound) (hp : p.Prime)
    (hb : 0 < b) (hab : b + 1 < a) (he : p = a^2+b^2) :
    ¬ ((a ^ p - b ^ p) / (a-b)).Prime := by
  have ha : a ∈ List.range' lo len :=
    List.mem_range'.2 ⟨a-lo, by omega, by omega⟩
  have hh := List.all_eq_true.1 (List.all_eq_true.1 ht a ha) b
    (List.mem_range.2 (show b < a by omega))
  dsimp only at hh
  rw [← he, if_pos ⟨hb, hab, hbd, hp⟩, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at hh
  rcases hh with ⟨r,_,hr⟩|hh
  · obtain ⟨hd,ho,hn⟩ := of_decide_eq_true hr
    exact Nat.not_prime_of_dvd_of_ne hd ho hn
  intro hq
  have ha2 : 2 ≤ a := by omega
  have hp5 : 5 ≤ p := by nlinarith
  have hd : a - b < (a ^ p - b ^ p) / (a-b) :=
    lt_of_lt_of_le (lt_of_lt_of_le (show a-b < a^2 from lt_of_le_of_lt (Nat.sub_le _ _) (by nlinarith))
      (Nat.pow_le_pow_right (by omega) (by omega))) (lower_bound hp.pos (by omega))
  have hcop := (hq.coprime_iff_not_dvd.mpr
    (fun h' => hd.not_ge (Nat.le_of_dvd (by omega) h'))).symm
  have hf := Nat.pow_totient_mod_eq_one hq.one_lt hcop
  rw [Nat.totient_prime hq] at hf
  exact hh.2 ((residue_block _ _ _ _ hq.one_lt hh.1).trans hf)

/- Each row uses either a proper divisor in its list or a failed Fermat
congruence to base a-b. The lists serve only as witnesses. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
lemma first_block {p a b : ℕ} (ha : a ≤ 22) (hbd : p ≤ 1024) (hp : p.Prime)
    (hb : 0 < b) (hab : b + 1 < a) (he : p = a ^ 2 + b ^ 2) :
    ¬ ((a ^ p - b ^ p) / (a-b)).Prime := by
  exact bounded_by_test (lo := 2) (len := 21) (bound := 1024)
    [43691, 1277, 149, 107, 8038837, 389, 1193, 5110979, 59167, 6991, 2153,
      8669, 9973, 280229, 1447, 28564009, 14051, 99079, 1759, 4943, 2833553,
      24509, 234461, 3209, 1637, 8984491, 3801067, 3919, 2837, 46381]
    (by decide +kernel) (by omega) (by omega) hbd hp hb hab he

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
lemma small_exponent {p a b : ℕ} (hbd : p ≤ 1024) (hp : p.Prime)
    (hb : 0 < b) (hab : b + 1 < a) (he : p = a ^ 2 + b ^ 2) :
    ¬ ((a ^ p - b ^ p) / (a-b)).Prime := by
  by_cases hl : a ≤ 22
  · exact first_block hl hbd hp hb hab he
  have ha : a < 32 := by nlinarith
  exact bounded_by_test (lo := 23) (len := 9) (bound := 1024)
    [3559, 157483, 124111501, 2309, 225977, 15717239, 1283, 27763, 99971,
      16421, 24534089, 5417, 344893, 39731903, 11159, 172433, 6473, 1907, 121081,
      6857, 189433, 27129031, 377771]
    (by decide +kernel) (by omega) (by omega) hbd hp hb hab he

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a321616.main := by
  intro h1 h2 p a b hp hba hb he hn
  have hd := gap_odd hp he hb hba
  by_contra hne
  have hg : b + 3 ≤ a := by
    have ht := Nat.odd_iff.mp hd
    omega
  have hlarge : 1024 < p := by
    by_contra! hl
    exact small_exponent hl hp hb (by omega) he hn
  have ha : 22 < a := by
    have hsq : b^2 < a^2 := Nat.pow_lt_pow_left hba (by decide)
    by_contra! hle
    have ha2 := Nat.pow_le_pow_left hle 2
    omega
  have hs := square_pair hp he hb hba hn
  have htrial := sieve he hb hba ha hn
  have hn3 : 3 ≤ (a ^ p - b ^ p) / (a-b) := by
    apply le_trans _ (lower_bound hp.pos hba)
    exact le_trans (by simpa using (show 3 ≤ a by omega) : 3 ≤ a^1)
      (Nat.pow_le_pow_right (by omega) (by have := hp.two_le; omega))
  have hodd := hn.odd_of_ne_two (by omega)
  have htest := gap_test hp he hb hba rfl hn
  subst p
  rcases symbol_sign hd with hj|hj
  · rw [hj, Int.cast_one] at htest
    rcases h1 a b hb hg hs hp hlarge hj htrial with hfail|⟨x,y,hx,hxl,_,_,heq,hx0⟩
    · exact hfail htest
    rcases hx0 with hz|hns
    · exact short_symbol hn hn3 hx hxl hz
    · exact hns (paired_test hn hodd x y heq)
  · rw [hj, Int.cast_neg, Int.cast_one] at htest
    rcases h2 a b hb hg hs hp hlarge hj htrial with hfail|⟨x,hx,hxl,hx0⟩
    · exact hfail htest
    rcases hx0 with hz|⟨hns,hns'⟩
    · exact short_symbol hn hn3 hx hxl hz
    · exact (gap_twist hn hodd _ htest x).elim hns hns'

end OMA.R_oeis_a321616_R2
