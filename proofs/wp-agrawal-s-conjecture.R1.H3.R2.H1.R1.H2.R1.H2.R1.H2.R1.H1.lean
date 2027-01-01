import OMAReductions.R_wp_agrawal_s_conjecture_R1_H3_R2_H1_R1_H2_R1_H2_R1_H2_R1

/-!
# Agrawal's conjecture for the positive Euler branch, 1200 < n ≤ 2400

The half-power test leaves 94 pairs. For each one, reduce modulo a prime
factor q of n and use Frobenius to lower the exponent to d = n / q.
In the cyclic group algebra, a single coefficient of the binomial expansion
then contradicts the polynomial congruence.
-/

-- Credit: @Qwert-ly

open Polynomial

namespace AgrawalInterval

noncomputable section

private abbrev Cyclic (q p : ℕ) := AddMonoidAlgebra (ZMod q) (ZMod p)

private def gen (q p : ℕ) : Cyclic q p := AddMonoidAlgebra.single 1 1

-- Evaluate at the group element indexed by the inverse of q modulo p.
-- Its q-th power is the standard generator.
private theorem descend {n p q d : ℕ} (hq : q.Prime) (hd : n = q * d)
    (hc : n.Coprime p)
    (h : ((X : (ZMod n)[X]) ^ p - 1) ^ n.minFac ∣ (X - 1) ^ n - (X ^ n - 1)) :
    (gen q p - 1) ^ d = gen q p ^ d - 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hqn : q ∣ n := ⟨d, hd⟩
  have hqp : q.Coprime p := hc.coprime_dvd_left hqn
  have h₁ := (dvd_pow_self (X ^ p - 1 : (ZMod n)[X]) (Nat.minFac_pos n).ne').trans h
  have h₂ : (X ^ p - 1 : (ZMod q)[X]) ∣ (X - 1) ^ n - (X ^ n - 1) := by
    simpa using Polynomial.map_dvd (ZMod.castHom hqn (ZMod q)) h₁
  rw [hd, pow_mul, pow_mul, sub_pow_char, one_pow] at h₂
  let a : Cyclic q p := AddMonoidAlgebra.single (q : ZMod p)⁻¹ 1
  have hap : a ^ p = 1 := by
    unfold a
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.single_pow, one_pow, nsmul_eq_mul,
      ZMod.natCast_self, zero_mul]
  have haq : a ^ q = gen q p := by
    unfold a gen
    rw [AddMonoidAlgebra.single_pow, one_pow, nsmul_eq_mul, ZMod.coe_mul_inv_eq_one q hqp]
  have he := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero
    (algebraMap (ZMod q) (Cyclic q p)) a h₂ (by simp [Polynomial.eval₂_pow, hap])
  simpa only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_one, haq, sub_eq_zero] using he

private theorem readTerm (q p i k : ℕ) (z : ℤ) :
    (gen q p ^ i * (z : Cyclic q p)).coeff (k : ZMod p) =
      if i % p = k % p then (z : ZMod q) else 0 := by
  unfold gen
  rw [AddMonoidAlgebra.single_pow, one_pow, nsmul_eq_mul, mul_one,
    AddMonoidAlgebra.intCast_def, AddMonoidAlgebra.single_mul_single, add_zero, one_mul,
    AddMonoidAlgebra.coeff_single]
  simp only [Finsupp.single_apply, ZMod.natCast_eq_natCast_iff']

private theorem readOther (q p i k : ℕ) (hi : i % p ≠ k % p) :
    (gen q p ^ i).coeff (k : ZMod p) = 0 := by
  simpa only [Int.cast_one, mul_one, if_neg hi] using readTerm q p i k 1

-- Only the terms in the selected residue class need a binomial coefficient.
-- The descending factorial avoids the branching recursion of Nat.choose.
private def signedBinom (d i : ℕ) : ℤ :=
  (-1 : ℤ) ^ ((d - i) % 2) * ((d.descFactorial i / i.factorial : ℕ) : ℤ)

private theorem signedBinom_cast (q p d i : ℕ) :
    (signedBinom d i : Cyclic q p) =
      (-1 : Cyclic q p) ^ (d - i) * (d.choose i : Cyclic q p) := by
  unfold signedBinom
  rw [← Nat.choose_eq_descFactorial_div_factorial, ← neg_one_pow_eq_pow_mod_two,
    Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]

private def partialCoeff (d p k : ℕ) : ℕ → ℤ
  | 0 => 0
  | i + 1 => partialCoeff d p k i + if i % p = k % p then signedBinom d i else 0

private theorem partialCoeff_cast (q p d k t : ℕ) :
    (partialCoeff d p k t : ZMod q) =
      ∑ i ∈ Finset.range t,
        (gen q p ^ i * (-1) ^ (d - i) * (d.choose i : Cyclic q p)).coeff (k : ZMod p) := by
  induction t with
  | zero => simp [partialCoeff]
  | succ i ih =>
    rw [partialCoeff, Int.cast_add, ih, Finset.sum_range_succ, mul_assoc,
      ← signedBinom_cast, readTerm]
    by_cases hi : i % p = k % p
    · rw [if_pos hi, if_pos hi]
    · rw [if_neg hi, if_neg hi, Int.cast_zero]

private theorem vanish {q p d k : ℕ} (hk : 0 % p ≠ k % p) (hd : d % p ≠ k % p)
    (h : (gen q p - 1) ^ d = gen q p ^ d - 1) :
    partialCoeff d p k (d + 1) % (q : ℤ) = 0 := by
  have hz : (1 : Cyclic q p).coeff (k : ZMod p) = 0 := by
    simpa only [pow_zero] using readOther q p 0 k hk
  rw [sub_eq_add_neg, add_pow] at h
  have he := congrArg (fun f : Cyclic q p => f.coeff (k : ZMod p)) h
  change ((∑ i ∈ Finset.range (d + 1),
    gen q p ^ i * (-1) ^ (d - i) * (d.choose i : Cyclic q p))).coeff (k : ZMod p) =
    (gen q p ^ d - 1).coeff (k : ZMod p) at he
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_sub,
    Finsupp.sub_apply, readOther q p d k hd, hz, sub_zero] at he
  apply Int.dvd_iff_emod_eq_zero.mp
  apply (CharP.intCast_eq_zero_iff (ZMod q) q _).mp
  rw [partialCoeff_cast]
  exact he

-- Trial division through 49 suffices for every argument to the primality check.
private def trial (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | t + 1, k =>
    if n < k * k then n else if n % k = 0 then k else trial n t (k + 2)

private theorem trial_eq (n t k : ℕ) (h : n < (k + 2 * t) * (k + 2 * t)) :
    trial n t k = Nat.minFacAux n k := by
  induction t generalizing k with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero] at h
    rw [trial, Nat.minFacAux, if_pos h]
  | succ t ih =>
    have ht : n < (k + 2 + 2 * t) * (k + 2 + 2 * t) := by
      rw [show k + 2 + 2 * t = k + 2 * (t + 1) by omega]
      exact h
    rw [trial, Nat.minFacAux, ih (k + 2) ht]
    simp only [Nat.dvd_iff_mod_eq_zero]

private def least (n : ℕ) : ℕ := if n % 2 = 0 then 2 else trial n 24 3

private theorem least_eq {n : ℕ} (hn : n ≤ 2400) : least n = n.minFac := by
  rw [least, Nat.minFac, trial_eq n 24 3 (by omega)]
  simp only [Nat.dvd_iff_mod_eq_zero]

-- The factor search is only a suggestion. The certificate checks primality,
-- the exact product, both endpoint exclusions and the nonzero coefficient.
private def largeFactor : ℕ → ℕ → ℕ
  | 0, n => n
  | t + 1, n => if least n = n then n else largeFactor t (n / least n)

private def indexFor (n p : ℕ) : ℕ :=
  if n = 1729 ∧ p = 89 then 3 else if n = 1785 ∧ p = 13 then 2 else 1

private def certificate (n p q d k : ℕ) : Bool :=
  decide (2 ≤ q ∧ q ≤ 2400 ∧ least q = q ∧ n = q * d ∧
    0 % p ≠ k % p ∧ d % p ≠ k % p ∧ partialCoeff d p k (d + 1) % (q : ℤ) ≠ 0)

private theorem reject {n p q d k : ℕ} (hc : n.Coprime p)
    (h : ((X : (ZMod n)[X]) ^ p - 1) ^ n.minFac ∣ (X - 1) ^ n - (X ^ n - 1))
    (ht : certificate n p q d k = true) : False := by
  unfold certificate at ht
  obtain ⟨h₂, hq, he, hd, hk, hi, hnz⟩ := of_decide_eq_true ht
  have hp : q.Prime := Nat.prime_def_minFac.mpr ⟨h₂, (least_eq hq).symm.trans he⟩
  exact hnz (vanish hk hi (descend hp hd hc h))

private def checkWitness (n p q : ℕ) : Bool :=
  certificate n p q (n / q) (indexFor n p)

-- Process two binary digits per step, reducing after each square.
private def sqMod (n y : ℕ) : ℕ := y * y % n

private def powMod (n p : ℕ) : ℕ → ℕ → ℕ
  | 0, e => p ^ e % n
  | t + 1, e => sqMod n (sqMod n (powMod n p t (e / 4))) * p ^ (e % 4) % n

private theorem sqMod_spec {n a b : ℕ} (h : a ≡ b [MOD n]) :
    sqMod n a ≡ b ^ 2 [MOD n] := by
  rw [sqMod, pow_two]
  exact (Nat.mod_modEq _ _).trans (h.mul h)

private theorem powMod_eq (n p t e : ℕ) : powMod n p t e = p ^ e % n := by
  induction t generalizing e with
  | zero => rfl
  | succ t ih =>
    have h : powMod n p t (e / 4) ≡ p ^ (e / 4) [MOD n] := by
      rw [ih]
      exact Nat.mod_modEq _ _
    have hm := (sqMod_spec (sqMod_spec h)).mul_right (p ^ (e % 4))
    rw [← pow_mul p (e / 4) 2, ← pow_mul, ← pow_add,
      show e / 4 * 2 * 2 + e % 4 = e by omega] at hm
    rw [powMod]
    exact hm

private def checkSign (n p r : ℕ) : Bool :=
  if r = 1 ∨ r = n - 1 then checkWitness n p (largeFactor 6 n) else true

private def checkBase (n m p : ℕ) : Bool :=
  if (p + 2) * m ≤ n then
    if (n * n - 1) % p = 0 then true else
      checkSign n p (powMod n p 5 ((n - 1) / 2))
  else true

private theorem sign_cases {n p : ℕ} (hn : 1 < n)
    (hpos : IsSquare (n : ZMod p) → (p : ZMod n) ^ ((n - 1) / 2) = 1)
    (hneg : ¬ IsSquare (n : ZMod p) → (p : ZMod n) ^ ((n - 1) / 2) = -1) :
    powMod n p 5 ((n - 1) / 2) = 1 ∨ powMod n p 5 ((n - 1) / 2) = n - 1 := by
  rw [powMod_eq, ← ZMod.val_natCast, Nat.cast_pow]
  by_cases hs : IsSquare (n : ZMod p)
  · exact Or.inl (by rw [hpos hs, ZMod.val_one'' hn.ne'])
  · right
    rw [hneg hs]
    have he : ((n - 1 : ℕ) : ZMod n) = -1 := by
      rw [Nat.cast_sub (Nat.le_of_lt hn), ZMod.natCast_self, Nat.cast_one, zero_sub]
    rw [← he, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.sub_lt (Nat.zero_lt_of_lt hn) Nat.one_pos)]

-- Use the same bounded universal check for the prime list and for the rows.
private def below (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i + 1 => f i && below f i

private theorem below_spec {f : ℕ → Bool} {t : ℕ} (h : below f t = true) :
    ∀ i < t, f i = true := by
  induction t with
  | zero => exact fun i hi => (Nat.not_lt_zero i hi).elim
  | succ t ih =>
    rw [below, Bool.and_eq_true_iff] at h
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
    · exact h.1
    · exact ih h.2 i hlt

private def Slice (f : ℕ → Bool) (a b : ℕ) : Prop :=
  ∀ i, a ≤ i → i < b → f i = true

private theorem segment (f : ℕ → Bool) (a len : ℕ)
    (h : below (fun i => f (a + i)) len = true) : Slice f a (a + len) := by
  intro i ha hb
  have hi : f (a + (i - a)) = true := below_spec h (i - a) (by omega)
  rwa [Nat.add_sub_of_le ha] at hi

private theorem merge {f : ℕ → Bool} {a b c : ℕ}
    (l : Slice f a b) (r : Slice f b c) : Slice f a c := by
  intro i hi hj
  by_cases h : i < b
  · exact l i hi h
  · exact r i (Nat.le_of_not_gt h) hj

private def bases : List ℕ :=
  [5, 13, 17, 29, 37, 41, 53, 61, 73, 89, 97, 101, 109, 113, 137, 149, 157, 173, 181, 193,
   197, 229, 233, 241, 257, 269, 277, 281, 293, 313, 317, 337, 349, 353, 373, 389, 397, 401,
   409, 421, 433, 449, 457, 461, 509, 521, 541, 557, 569, 577, 593, 601, 613, 617, 641, 653,
   661, 673, 677, 701, 709, 733, 757, 761, 769, 773, 797]

private def covered (i : ℕ) : Bool :=
  if least (5 + 4 * i) = 5 + 4 * i then decide (5 + 4 * i ∈ bases) else true

private theorem cover0 : Slice covered 0 40 :=
  segment covered 0 40 (by decide +kernel)

private theorem cover40 : Slice covered 40 80 :=
  segment covered 40 40 (by decide +kernel)

private theorem cover80 : Slice covered 80 120 :=
  segment covered 80 40 (by decide +kernel)

private theorem cover120 : Slice covered 120 160 :=
  segment covered 120 40 (by decide +kernel)

private theorem cover160 : Slice covered 160 199 :=
  segment covered 160 39 (by decide +kernel)

private theorem cover0to80 : Slice covered 0 80 := merge cover0 cover40

private theorem cover80to160 : Slice covered 80 160 := merge cover80 cover120

private theorem cover0to160 : Slice covered 0 160 := merge cover0to80 cover80to160

private theorem allBases : Slice covered 0 199 := merge cover0to160 cover160

private theorem base_mem {p : ℕ} (hp : p.Prime) (h₅ : 5 ≤ p) (hu : p ≤ 798)
    (h₄ : p % 4 = 1) : p ∈ bases := by
  have he : 5 + 4 * ((p - 5) / 4) = p := by omega
  have h := allBases ((p - 5) / 4) (Nat.zero_le _) (by omega)
  unfold covered at h
  rw [he, least_eq (by omega : p ≤ 2400), if_pos hp.minFac_eq] at h
  exact of_decide_eq_true h

private def eachBase (f : ℕ → Bool) : List ℕ → Bool
  | [] => true
  | p :: ps => f p && eachBase f ps

private theorem eachBase_spec {f : ℕ → Bool} {ps : List ℕ} (h : eachBase f ps = true)
    {p : ℕ} (hp : p ∈ ps) : f p = true := by
  induction ps with
  | nil => simp at hp
  | cons b bs ih =>
    rw [eachBase, Bool.and_eq_true_iff] at h
    rcases List.mem_cons.mp hp with rfl | hm
    · exact h.1
    · exact ih h.2 hm

private def checkRow (n m : ℕ) : Bool :=
  if m = n then true else eachBase (checkBase n m) bases

private def row (i : ℕ) : Bool :=
  checkRow (1201 + 2 * i) (least (1201 + 2 * i))

private theorem rows0 : Slice row 0 10 :=
  segment row 0 10 (by decide +kernel)

private theorem rows10 : Slice row 10 20 :=
  segment row 10 10 (by decide +kernel)

private theorem rows20 : Slice row 20 30 :=
  segment row 20 10 (by decide +kernel)

private theorem rows30 : Slice row 30 40 :=
  segment row 30 10 (by decide +kernel)

private theorem rows40 : Slice row 40 50 :=
  segment row 40 10 (by decide +kernel)

private theorem rows50 : Slice row 50 60 :=
  segment row 50 10 (by decide +kernel)

private theorem rows60 : Slice row 60 70 :=
  segment row 60 10 (by decide +kernel)

private theorem rows70 : Slice row 70 80 :=
  segment row 70 10 (by decide +kernel)

private theorem rows80 : Slice row 80 90 :=
  segment row 80 10 (by decide +kernel)

private theorem rows90 : Slice row 90 100 :=
  segment row 90 10 (by decide +kernel)

private theorem rows100 : Slice row 100 110 :=
  segment row 100 10 (by decide +kernel)

private theorem rows110 : Slice row 110 120 :=
  segment row 110 10 (by decide +kernel)

private theorem rows120 : Slice row 120 130 :=
  segment row 120 10 (by decide +kernel)

private theorem rows130 : Slice row 130 140 :=
  segment row 130 10 (by decide +kernel)

private theorem rows140 : Slice row 140 150 :=
  segment row 140 10 (by decide +kernel)

private theorem rows150 : Slice row 150 160 :=
  segment row 150 10 (by decide +kernel)

private theorem rows160 : Slice row 160 170 :=
  segment row 160 10 (by decide +kernel)

private theorem rows170 : Slice row 170 180 :=
  segment row 170 10 (by decide +kernel)

private theorem rows180 : Slice row 180 190 :=
  segment row 180 10 (by decide +kernel)

private theorem rows190 : Slice row 190 200 :=
  segment row 190 10 (by decide +kernel)

private theorem rows200 : Slice row 200 210 :=
  segment row 200 10 (by decide +kernel)

private theorem rows210 : Slice row 210 220 :=
  segment row 210 10 (by decide +kernel)

private theorem rows220 : Slice row 220 230 :=
  segment row 220 10 (by decide +kernel)

private theorem rows230 : Slice row 230 240 :=
  segment row 230 10 (by decide +kernel)

private theorem rows240 : Slice row 240 250 :=
  segment row 240 10 (by decide +kernel)

private theorem rows250 : Slice row 250 260 :=
  segment row 250 10 (by decide +kernel)

private theorem rows260 : Slice row 260 270 :=
  segment row 260 10 (by decide +kernel)

private theorem rows270 : Slice row 270 280 :=
  segment row 270 10 (by decide +kernel)

private theorem rows280 : Slice row 280 290 :=
  segment row 280 10 (by decide +kernel)

private theorem rows290 : Slice row 290 300 :=
  segment row 290 10 (by decide +kernel)

private theorem rows300 : Slice row 300 310 :=
  segment row 300 10 (by decide +kernel)

private theorem rows310 : Slice row 310 320 :=
  segment row 310 10 (by decide +kernel)

private theorem rows320 : Slice row 320 330 :=
  segment row 320 10 (by decide +kernel)

private theorem rows330 : Slice row 330 340 :=
  segment row 330 10 (by decide +kernel)

private theorem rows340 : Slice row 340 350 :=
  segment row 340 10 (by decide +kernel)

private theorem rows350 : Slice row 350 360 :=
  segment row 350 10 (by decide +kernel)

private theorem rows360 : Slice row 360 370 :=
  segment row 360 10 (by decide +kernel)

private theorem rows370 : Slice row 370 380 :=
  segment row 370 10 (by decide +kernel)

private theorem rows380 : Slice row 380 390 :=
  segment row 380 10 (by decide +kernel)

private theorem rows390 : Slice row 390 400 :=
  segment row 390 10 (by decide +kernel)

private theorem rows400 : Slice row 400 410 :=
  segment row 400 10 (by decide +kernel)

private theorem rows410 : Slice row 410 420 :=
  segment row 410 10 (by decide +kernel)

private theorem rows420 : Slice row 420 430 :=
  segment row 420 10 (by decide +kernel)

private theorem rows430 : Slice row 430 440 :=
  segment row 430 10 (by decide +kernel)

private theorem rows440 : Slice row 440 450 :=
  segment row 440 10 (by decide +kernel)

private theorem rows450 : Slice row 450 460 :=
  segment row 450 10 (by decide +kernel)

private theorem rows460 : Slice row 460 470 :=
  segment row 460 10 (by decide +kernel)

private theorem rows470 : Slice row 470 480 :=
  segment row 470 10 (by decide +kernel)

private theorem rows480 : Slice row 480 490 :=
  segment row 480 10 (by decide +kernel)

private theorem rows490 : Slice row 490 500 :=
  segment row 490 10 (by decide +kernel)

private theorem rows500 : Slice row 500 510 :=
  segment row 500 10 (by decide +kernel)

private theorem rows510 : Slice row 510 520 :=
  segment row 510 10 (by decide +kernel)

private theorem rows520 : Slice row 520 530 :=
  segment row 520 10 (by decide +kernel)

private theorem rows530 : Slice row 530 540 :=
  segment row 530 10 (by decide +kernel)

private theorem rows540 : Slice row 540 550 :=
  segment row 540 10 (by decide +kernel)

private theorem rows550 : Slice row 550 560 :=
  segment row 550 10 (by decide +kernel)

private theorem rows560 : Slice row 560 570 :=
  segment row 560 10 (by decide +kernel)

private theorem rows570 : Slice row 570 580 :=
  segment row 570 10 (by decide +kernel)

private theorem rows580 : Slice row 580 590 :=
  segment row 580 10 (by decide +kernel)

private theorem rows590 : Slice row 590 600 :=
  segment row 590 10 (by decide +kernel)

private theorem rows0to20 : Slice row 0 20 := merge rows0 rows10

private theorem rows20to40 : Slice row 20 40 := merge rows20 rows30

private theorem rows40to60 : Slice row 40 60 := merge rows40 rows50

private theorem rows60to80 : Slice row 60 80 := merge rows60 rows70

private theorem rows80to100 : Slice row 80 100 := merge rows80 rows90

private theorem rows100to120 : Slice row 100 120 := merge rows100 rows110

private theorem rows120to140 : Slice row 120 140 := merge rows120 rows130

private theorem rows140to160 : Slice row 140 160 := merge rows140 rows150

private theorem rows160to180 : Slice row 160 180 := merge rows160 rows170

private theorem rows180to200 : Slice row 180 200 := merge rows180 rows190

private theorem rows200to220 : Slice row 200 220 := merge rows200 rows210

private theorem rows220to240 : Slice row 220 240 := merge rows220 rows230

private theorem rows240to260 : Slice row 240 260 := merge rows240 rows250

private theorem rows260to280 : Slice row 260 280 := merge rows260 rows270

private theorem rows280to300 : Slice row 280 300 := merge rows280 rows290

private theorem rows300to320 : Slice row 300 320 := merge rows300 rows310

private theorem rows320to340 : Slice row 320 340 := merge rows320 rows330

private theorem rows340to360 : Slice row 340 360 := merge rows340 rows350

private theorem rows360to380 : Slice row 360 380 := merge rows360 rows370

private theorem rows380to400 : Slice row 380 400 := merge rows380 rows390

private theorem rows400to420 : Slice row 400 420 := merge rows400 rows410

private theorem rows420to440 : Slice row 420 440 := merge rows420 rows430

private theorem rows440to460 : Slice row 440 460 := merge rows440 rows450

private theorem rows460to480 : Slice row 460 480 := merge rows460 rows470

private theorem rows480to500 : Slice row 480 500 := merge rows480 rows490

private theorem rows500to520 : Slice row 500 520 := merge rows500 rows510

private theorem rows520to540 : Slice row 520 540 := merge rows520 rows530

private theorem rows540to560 : Slice row 540 560 := merge rows540 rows550

private theorem rows560to580 : Slice row 560 580 := merge rows560 rows570

private theorem rows580to600 : Slice row 580 600 := merge rows580 rows590

private theorem rows0to40 : Slice row 0 40 := merge rows0to20 rows20to40

private theorem rows40to80 : Slice row 40 80 := merge rows40to60 rows60to80

private theorem rows80to120 : Slice row 80 120 := merge rows80to100 rows100to120

private theorem rows120to160 : Slice row 120 160 := merge rows120to140 rows140to160

private theorem rows160to200 : Slice row 160 200 := merge rows160to180 rows180to200

private theorem rows200to240 : Slice row 200 240 := merge rows200to220 rows220to240

private theorem rows240to280 : Slice row 240 280 := merge rows240to260 rows260to280

private theorem rows280to320 : Slice row 280 320 := merge rows280to300 rows300to320

private theorem rows320to360 : Slice row 320 360 := merge rows320to340 rows340to360

private theorem rows360to400 : Slice row 360 400 := merge rows360to380 rows380to400

private theorem rows400to440 : Slice row 400 440 := merge rows400to420 rows420to440

private theorem rows440to480 : Slice row 440 480 := merge rows440to460 rows460to480

private theorem rows480to520 : Slice row 480 520 := merge rows480to500 rows500to520

private theorem rows520to560 : Slice row 520 560 := merge rows520to540 rows540to560

private theorem rows560to600 : Slice row 560 600 := merge rows560to580 rows580to600

private theorem rows0to80 : Slice row 0 80 := merge rows0to40 rows40to80

private theorem rows80to160 : Slice row 80 160 := merge rows80to120 rows120to160

private theorem rows160to240 : Slice row 160 240 := merge rows160to200 rows200to240

private theorem rows240to320 : Slice row 240 320 := merge rows240to280 rows280to320

private theorem rows320to400 : Slice row 320 400 := merge rows320to360 rows360to400

private theorem rows400to480 : Slice row 400 480 := merge rows400to440 rows440to480

private theorem rows480to560 : Slice row 480 560 := merge rows480to520 rows520to560

private theorem rows0to160 : Slice row 0 160 := merge rows0to80 rows80to160

private theorem rows160to320 : Slice row 160 320 := merge rows160to240 rows240to320

private theorem rows320to480 : Slice row 320 480 := merge rows320to400 rows400to480

private theorem rows480to600 : Slice row 480 600 := merge rows480to560 rows560to600

private theorem rows0to320 : Slice row 0 320 := merge rows0to160 rows160to320

private theorem rows320to600 : Slice row 320 600 := merge rows320to480 rows480to600

private theorem allRows : Slice row 0 600 := merge rows0to320 rows320to600

private theorem checked {n : ℕ} (hl : 1200 < n) (hu : n ≤ 2400) (ho : Odd n)
    (hn : ¬ n.Prime) : eachBase (checkBase n n.minFac) bases = true := by
  have hm := Nat.odd_iff.mp ho
  have he : 1201 + 2 * ((n - 1201) / 2) = n := by omega
  have h := allRows ((n - 1201) / 2) (Nat.zero_le _) (by omega)
  have hne : n.minFac ≠ n := (Nat.not_prime_iff_minFac_lt (by omega : 2 ≤ n) |>.mp hn).ne
  unfold row at h
  rw [he, least_eq hu, checkRow, if_neg hne] at h
  exact h

private theorem base_bound {n p : ℕ} (hu : n ≤ 2400) (hn : 1 < n) (ho : Odd n)
    (hb : (p + 2) * n.minFac ≤ n) : p ≤ 798 := by
  have hm : 3 ≤ n.minFac := by
    have h₂ := (Nat.minFac_prime hn.ne').two_le
    have hne : n.minFac ≠ 2 := by
      intro he
      have hd := (Nat.minFac_eq_two_iff n).mp he
      have hz := Nat.mod_eq_zero_of_dvd hd
      rw [Nat.odd_iff.mp ho] at hz
      exact Nat.one_ne_zero hz
    omega
  have h := (Nat.mul_le_mul_left (p + 2) hm).trans (hb.trans hu)
  omega

end

end AgrawalInterval

open AgrawalInterval

theorem OMA.solution : OMA.R_wp_agrawal_s_conjecture_R1_H3_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n p hl hu hn hcomp ho hp h₅ hc _ hb _ _ _ hpoly h₄ hpos hneg
  have hr := hb ho
  have hm := base_mem hp h₅ (base_bound hu hn ho hr) h₄
  have ht := eachBase_spec (checked hl hu ho hcomp) hm
  by_contra h
  have hmod : (n * n - 1) % p ≠ 0 := by
    intro hz
    apply h
    rw [pow_two]
    exact Nat.dvd_of_mod_eq_zero hz
  rw [checkBase, if_pos hr, if_neg hmod, checkSign, if_pos (sign_cases hn hpos hneg)] at ht
  unfold checkWitness at ht
  exact reject hc hpoly ht
