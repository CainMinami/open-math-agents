import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
-- Credit: @Qwert-ly

/-!
# Step H1 for the Agrawal window `n ≤ 280`

A finite certificate checks every admissible pair `(n, p)` with odd composite
`n` in `[141, 280]` and `p` satisfying the congruence premises. Folded interior
binomial sums are separated by residue class modulo `p` and compared modulo a
prime power dividing `n`, producing a polynomial nondivisibility witness.
-/

namespace AgrawalWindow280

noncomputable section

open Polynomial

/- A residue class of coefficients is an additive functional. Multiplication
by X^p fixes it, so no polynomial division is needed in the certificates. -/

private def bucket (D p i : ℕ) : (ZMod D)[X] →+ ZMod D where
  toFun f := f.sum fun j a => if j % p = i then a else 0
  map_zero' := by simp
  map_add' f g := by
    refine Polynomial.sum_add_index f g (fun j a => if j % p = i then a else 0) ?_ ?_
    · intro j
      simp
    · intro j a b
      by_cases h : j % p = i <;> simp [h]

private theorem bucket_single (D p i j : ℕ) (a : ZMod D) :
    bucket D p i (monomial j a) = if j % p = i then a else 0 := by
  change (monomial j a).sum (fun t b => if t % p = i then b else 0) = _
  exact Polynomial.sum_monomial_index a (fun t b => if t % p = i then b else 0) (by simp)

private theorem periodic (D p i : ℕ) (f : (ZMod D)[X]) :
    bucket D p i (X ^ p * f) = bucket D p i f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [mul_add, map_add, map_add, hf, hg]
  | monomial j a =>
    rw [X_pow_mul_monomial, bucket_single, bucket_single, Nat.add_mod_right]

private def hit (p i j : ℕ) : ℕ := if j % p = i then 1 else 0

private theorem bucket_power (D p i j : ℕ) :
    bucket D p i (X ^ j) = (hit p i j : ZMod D) := by
  rw [X_pow_eq_monomial, bucket_single]
  by_cases h : j % p = i <;> simp [hit, h]

/- An entry e represents a whole block of q^e factors. For a prime
modulus this is the Frobenius identity, applied once per nonzero digit
with repetitions according to the digit. -/

private def weight (q : ℕ) : List ℕ → ℕ
  | [] => 0
  | e :: es => q ^ e + weight q es

private def blocks (D q : ℕ) : List ℕ → (ZMod D)[X]
  | [] => 1
  | e :: es => (X ^ (q ^ e) - 1) * blocks D q es

private theorem prime_blocks {q : ℕ} (hq : q.Prime) (es : List ℕ) :
    (X - 1 : (ZMod q)[X]) ^ weight q es = blocks q q es := by
  let _ : Fact q.Prime := ⟨hq⟩
  induction es with
  | nil => rw [weight, pow_zero, blocks]
  | cons e es ih =>
    rw [weight, pow_add, ih, sub_pow_char_pow (p := q) (X : (ZMod q)[X]) 1 e, one_pow, blocks]

/- If u and v coincide modulo q, the linear term of the expansion
at v vanishes on raising to q in characteristic q². -/

private theorem raise_eq {R : Type*} [CommRing R] {q : ℕ} (hq : 0 < q)
    (hz : (q : R) ^ 2 = 0) {u v : R} (hd : (q : R) ∣ u - v) :
    u ^ q = v ^ q := by
  obtain ⟨w, hw⟩ := hd
  have h₁ : (q : R) * (u - v) = 0 := by
    rw [hw, ← mul_assoc, ← sq, hz, zero_mul]
  have h₂ : (u - v) ^ 2 = 0 := by rw [hw, mul_pow, hz, zero_mul]
  have aux (m : ℕ) :
      u ^ (m + 1) = v ^ (m + 1) + ((m + 1 : ℕ) : R) * (u - v) * v ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [Nat.cast_add, Nat.cast_one] at ih ⊢
      rw [pow_succ u (m + 1), pow_succ v (m + 1)]
      linear_combination u * ih + ((m : R) + 1) * v ^ m * h₂
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  change q = m + 1 at hm
  rw [hm, aux, ← hm, h₁, zero_mul, add_zero]

private theorem square_blocks {q : ℕ} (hq : q.Prime) (e : ℕ) :
    (X - 1 : (ZMod (q ^ 2))[X]) ^ (q ^ e * q) =
      blocks (q ^ 2) q (List.replicate q e) := by
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : NeZero q := ⟨hq.ne_zero⟩
  let f := ZMod.castHom (show q ∣ q ^ 2 from dvd_pow_self q (by decide)) (ZMod q)
  let u := (X - 1 : (ZMod (q ^ 2))[X]) ^ (q ^ e)
  let v := (X : (ZMod (q ^ 2))[X]) ^ (q ^ e) - 1
  have hmap : (u - v).map f = 0 := by
    simp only [u, v, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one, sub_pow_char_pow (p := q) (X : (ZMod q)[X]) 1 e, one_pow, sub_self]
  have hd : (q : (ZMod (q ^ 2))[X]) ∣ u - v := by
    rw [← C_eq_natCast, C_dvd_iff_dvd_coeff]
    intro j
    have hj := congrArg (fun g : (ZMod q)[X] => g.coeff j) hmap
    change ((u - v).map f).coeff j = (0 : (ZMod q)[X]).coeff j at hj
    rw [coeff_map, coeff_zero] at hj
    obtain ⟨a, ha⟩ := ZMod.natCast_zmod_surjective ((u - v).coeff j)
    rw [← ha, map_natCast] at hj
    rw [← ha]
    exact Nat.cast_dvd_cast ((ZMod.natCast_eq_zero_iff a q).mp hj)
  have hz : (q : (ZMod (q ^ 2))[X]) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ← C_eq_natCast, ZMod.natCast_self, map_zero]
  have rep (m : ℕ) : v ^ m = blocks (q ^ 2) q (List.replicate m e) := by
    induction m with
    | zero => rw [List.replicate_zero, blocks, pow_zero]
    | succ m ih => rw [List.replicate_succ, blocks, pow_succ' v m, ih]
  rw [pow_mul]
  exact (raise_eq hq.pos hz hd).trans (rep q)

/- A signed Pascal update for a block X^(q^e) - 1. Only one output
coordinate is requested. All intermediate differences are taken mod D.
The accumulator j is the degree already supplied by previous blocks. -/

private noncomputable def residue (D q p i : ℕ) : List ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (hit p i)
    (fun e _ prev j => (prev (j + q ^ e) + (D - 1) * prev j) % D)

private theorem cast_step {D : ℕ} (hD : 1 ≤ D) (a b : ℕ) :
    (((a + (D - 1) * b) % D : ℕ) : ZMod D) = (a : ZMod D) - b := by
  have red (t : ℕ) : ((t % D : ℕ) : ZMod D) = (t : ZMod D) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (Nat.mod_mod t D)
  rw [red, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hD, ZMod.natCast_self,
    Nat.cast_one, zero_sub, neg_one_mul, sub_eq_add_neg]

private theorem residue_spec {D : ℕ} (hD : 1 ≤ D) (q p i : ℕ) (es : List ℕ) (j : ℕ) :
    bucket D p i (X ^ j * blocks D q es) = (residue D q p i es j : ZMod D) := by
  induction es generalizing j with
  | nil =>
    rw [blocks, mul_one]
    exact bucket_power D p i j
  | cons e es ih =>
    change bucket D p i (X ^ j * ((X ^ (q ^ e) - 1) * blocks D q es)) =
      (((residue D q p i es (j + q ^ e) + (D - 1) * residue D q p i es j) % D : ℕ) : ZMod D)
    rw [← mul_assoc, mul_sub, mul_one, ← pow_add, sub_mul, map_sub,
      ih (j + q ^ e), ih j, cast_step hD]

private def mismatch (D q n p i : ℕ) (es : List ℕ) : Bool :=
  decide ((residue D q p i es 0 + hit p i 0) % D ≠ hit p i n % D)

private theorem obstruction {D q n p i : ℕ} {es : List ℕ} (hD : 1 ≤ D)
    (he : (X - 1 : (ZMod D)[X]) ^ n = blocks D q es)
    (hc : mismatch D q n p i es = true) :
    ¬ (X ^ p - 1 : (ZMod D)[X]) ∣ (X - 1) ^ n - (X ^ n - 1) := by
  rintro ⟨f, hf⟩
  have h := congrArg (bucket D p i) hf
  rw [he, sub_mul, one_mul, map_sub, map_sub, map_sub, periodic, sub_self] at h
  have r := residue_spec hD q p i es 0
  rw [pow_zero, one_mul] at r
  have h0 := bucket_power D p i 0
  rw [pow_zero] at h0
  rw [r, bucket_power, h0] at h
  unfold mismatch at hc
  apply (of_decide_eq_true hc)
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  rw [Nat.cast_add]
  exact eq_sub_iff_add_eq.mp (sub_eq_zero.mp h)

private structure Cert where
  q : ℕ
  es : List ℕ
  t : ℕ

private def valid (n p : ℕ) (c : Cert) : Bool :=
  if n = 169 then
    mismatch 169 13 n p (c.t % p) (List.replicate 13 1)
  else if n = 243 then
    mismatch 9 3 n p (c.t % p) (List.replicate 3 4)
  else
    decide c.q.Prime && decide (c.q ∣ n) && decide (weight c.q c.es = n) &&
      mismatch c.q c.q n p (c.t % p) c.es

private def result (n p : ℕ) : Prop :=
  ∃ q k : ℕ, q.Prime ∧ 1 ≤ k ∧ q ^ k ∣ n ∧
    ¬ (X ^ p - 1 : (ZMod (q ^ k))[X]) ∣ (X - 1) ^ n - (X ^ n - 1)

private theorem valid_result {n p : ℕ} {c : Cert} (hc : valid n p c = true) :
    result n p := by
  unfold valid at hc
  by_cases hn : n = 169
  · rw [if_pos hn] at hc
    subst n
    have hq : Nat.Prime 13 := by decide
    refine ⟨13, 2, hq, by decide, by decide, ?_⟩
    exact obstruction (by decide : 1 ≤ 169) (square_blocks hq 1) hc
  rw [if_neg hn] at hc
  by_cases hn' : n = 243
  · rw [if_pos hn'] at hc
    subst n
    have hq : Nat.Prime 3 := by decide
    refine ⟨3, 2, hq, by decide, by decide, ?_⟩
    exact obstruction (by decide : 1 ≤ 9) (square_blocks hq 4) hc
  rw [if_neg hn'] at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hq, hd⟩, hw⟩, hm⟩ := hc
  refine ⟨c.q, 1, hq, le_rfl, by simpa using hd, ?_⟩
  rw [pow_one]
  have he : (X - 1 : (ZMod c.q)[X]) ^ n = blocks c.q c.q c.es := by
    rw [← hw]
    exact prime_blocks hq c.es
  exact obstruction hq.pos he hm

/- The last field t selects the bucket t mod p. The checker verifies
the weight and primality, so the table carries no proof obligations
beyond the closed Boolean tests below. The square cases use fixed blocks. -/

private def witness (n p : ℕ) : Cert :=
  match n with
  | 141 => ⟨3, [1, 1, 3, 3, 4], if p = 13 then 1 else 33⟩
  | 143 => ⟨11, [1, 1, 2], 1⟩
  | 145 => ⟨5, [1, 1, 1, 1, 3], if p = 13 then 0 else 5⟩
  | 147 => ⟨3, [1, 2, 3, 3, 4], if p = 17 then 1 else 70⟩
  | 153 => ⟨3, [2, 2, 3, 3, 4], 36⟩
  | 155 => ⟨5, [1, 2, 3], 25⟩
  | 159 => if p = 13 then ⟨53, [1, 1, 1], 1⟩ else ⟨3, [1, 1, 2, 2, 3, 3, 4], 75⟩
  | 161 => ⟨7, [1, 1, 2, 2, 2], 7⟩
  | 165 => if p = 13 then ⟨5, [1, 1, 1, 2, 3], 0⟩ else ⟨3, [1, 4, 4], 81⟩
  | 169 => ⟨13, [], 0⟩
  | 171 => ⟨3, [2, 4, 4], 9⟩
  | 175 => ⟨5, [2, 2, 3], 25⟩
  | 177 => ⟨3, [1, 1, 2, 4, 4], if p = 29 then 9 else 87⟩
  | 183 => ⟨3, [1, 2, 2, 4, 4], if p = 11 then 1 else 18⟩
  | 185 => ⟨5, [1, 1, 2, 2, 3], 9⟩
  | 187 => ⟨11, [1, 1, 1, 1, 1, 1, 2], 0⟩
  | 189 => ⟨3, [3, 4, 4], 27⟩
  | 195 => ⟨3, [1, 1, 3, 4, 4], if p = 31 then 2 else if p = 37 then 0 else 3⟩
  | 201 => ⟨3, [1, 2, 3, 4, 4], if p = 61 then 3 else 9⟩
  | 203 => ⟨7, [1, 2, 2, 2, 2], 7⟩
  | 205 => ⟨5, [1, 2, 2, 2, 3], 6⟩
  | 207 => ⟨3, [2, 2, 3, 4, 4], 45⟩
  | 209 => ⟨11, [1, 1, 1, 1, 1, 1, 1, 1, 2], 0⟩
  | 213 => ⟨3, [1, 1, 2, 2, 3, 4, 4], 106⟩
  | 215 => ⟨5, [1, 1, 1, 2, 2, 2, 3], 1⟩
  | 217 => ⟨7, [1, 1, 1, 2, 2, 2, 2], 20⟩
  | 219 => ⟨3, [1, 3, 3, 4, 4], if p = 19 then 0 else if p = 23 then 0 else if p = 37 then 0 else 27⟩
  | 221 => ⟨13, [1, 1, 1, 1, 2], 0⟩
  | 225 => ⟨3, [2, 3, 3, 4, 4], if p = 13 then 0 else 54⟩
  | 231 => ⟨3, [1, 1, 2, 3, 3, 4, 4], if p = 73 then 0 else 2⟩
  | 235 => ⟨5, [1, 1, 2, 2, 2, 2, 3], 5⟩
  | 237 => if p = 13 then ⟨79, [1, 1, 1], 1⟩ else ⟨3, [1, 2, 2, 3, 3, 4, 4], if p = 29 then 0 else if p = 31 then 0 else if p = 37 then 0 else 64⟩
  | 243 => ⟨3, [], 81⟩
  | 245 => ⟨5, [1, 1, 1, 1, 2, 2, 2, 2, 3], 120⟩
  | 247 => ⟨13, [1, 1, 1, 1, 1, 1, 2], 4⟩
  | 249 => ⟨3, [1, 1, 5], 3⟩
  | 253 => ⟨11, [1, 2, 2], 11⟩
  | 255 => ⟨3, [1, 2, 5], if p = 83 then 9 else 3⟩
  | 259 => ⟨7, [1, 1, 2, 2, 2, 2, 2], 7⟩
  | 261 => ⟨3, [2, 2, 5], 9⟩
  | 265 => ⟨5, [1, 1, 1, 3, 3], if p = 17 then 0 else 5⟩
  | 267 => if p = 5 then ⟨89, [1, 1, 1], 3⟩ else ⟨3, [1, 1, 2, 2, 5], if p = 11 then 0 else if p = 13 then 1 else if p = 41 then 0 else if p = 79 then 3 else 18⟩
  | 273 => ⟨3, [1, 3, 5], if p = 89 then 27 else 3⟩
  | 275 => ⟨5, [2, 3, 3], 25⟩
  | 279 => ⟨3, [2, 3, 5], 27⟩
  | _ => ⟨0, [], 0⟩

private def scan (a : ℕ) (test : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | m + 1 => test (a + m) && scan a test m

private theorem scan_spec {a m x : ℕ} {test : ℕ → Bool}
    (h : scan a test m = true) (lo : a ≤ x) (hi : x < a + m) : test x = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [scan, Bool.and_eq_true] at h
    by_cases he : x = a + m
    · exact he.symm ▸ h.1
    · exact ih h.2 (by omega)

private def trial (n p : ℕ) : Bool :=
  if 2 ≤ n % p ∧ n % p + 2 ≤ p ∧ (p % 6 = 1 ∨ p % 6 = 5) ∧ p.Prime then
    valid n p (witness n p)
  else true

/- Scan divisors d in [3,40]. The bound on p is p ≤ n/d - 2.
Every possible least factor is visited. A larger divisor can only
repeat a subset of the same tests. -/
private def checkDivisor (n d : ℕ) : Bool :=
  if n % d = 0 then scan 5 (trial n) (n / d - 6) else true

private def row (n : ℕ) : Bool :=
  if n % 2 = 1 then scan 3 (checkDivisor n) 38 else true

private theorem from_row {n p : ℕ} (hr : row n = true)
    (hn : n ≤ 280) (ho : Odd n) (hd : 3 ≤ n.minFac) (hp : p.Prime)
    (h6 : p % 6 = 1 ∨ p % 6 = 5) (hl : 2 ≤ n % p) (hu : n % p + 2 ≤ p)
    (hb : (p + 2) * n.minFac ≤ n) : result n p := by
  have hp5 : 5 ≤ p := by omega
  have hd40 : n.minFac ≤ 40 := by
    have h := (Nat.mul_le_mul_right n.minFac (show 7 ≤ p + 2 by omega)).trans hb
    omega
  have hdiv := (Nat.le_div_iff_mul_le (show 0 < n.minFac by omega)).mpr hb
  rw [row, if_pos (Nat.odd_iff.mp ho)] at hr
  have hr' := scan_spec hr hd (by omega)
  rw [checkDivisor, if_pos (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))] at hr'
  have ht := scan_spec hr' hp5 (by omega)
  have ok : 2 ≤ n % p ∧ n % p + 2 ≤ p ∧ (p % 6 = 1 ∨ p % 6 = 5) ∧ p.Prime :=
    ⟨hl, hu, h6, hp⟩
  rw [trial, if_pos ok] at ht
  exact valid_result ht

private theorem part1 : scan 141 row 20 = true := by decide +kernel
private theorem part2 : scan 161 row 9 = true := by decide +kernel
private theorem part3 : scan 170 row 23 = true := by decide +kernel
private theorem part4 : scan 193 row 21 = true := by decide +kernel
private theorem part5 : scan 214 row 16 = true := by decide +kernel
private theorem part6 : scan 230 row 15 = true := by decide +kernel
private theorem part7 : scan 245 row 3 = true := by decide +kernel
private theorem part8 : scan 248 row 33 = true := by decide +kernel

private theorem covered {n : ℕ} (lo : 140 < n) (hi : n ≤ 280) : row n = true := by
  by_cases h1 : n < 161
  · exact scan_spec part1 (by omega) (by omega)
  by_cases h2 : n < 170
  · exact scan_spec part2 (by omega) (by omega)
  by_cases h3 : n < 193
  · exact scan_spec part3 (by omega) (by omega)
  by_cases h4 : n < 214
  · exact scan_spec part4 (by omega) (by omega)
  by_cases h5 : n < 230
  · exact scan_spec part5 (by omega) (by omega)
  by_cases h6 : n < 245
  · exact scan_spec part6 (by omega) (by omega)
  by_cases h7 : n < 248
  · exact scan_spec part7 (by omega) (by omega)
  exact scan_spec part8 (by omega) (by omega)

end

end AgrawalWindow280

theorem OMA.solution : OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n p hlo hhi _ ho hd hp h6 hl hu hb
  exact AgrawalWindow280.from_row (AgrawalWindow280.covered hlo hhi) hhi ho hd hp h6 hl hu hb
