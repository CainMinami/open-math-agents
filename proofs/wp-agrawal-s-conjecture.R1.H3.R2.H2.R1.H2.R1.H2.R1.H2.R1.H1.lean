import OMAReductions.R_wp_agrawal_s_conjecture_R1_H3_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-!
# The negative Euler branch for 1200 < n ≤ 2400

The half-power test leaves only a few pairs. For each survivor, a single
coefficient in the cyclic group algebra disproves polynomial divisibility.
Reduction modulo a prime divisor usually shortens the binomial expansion.
For the prime square 1849 we keep the full modulus and exponent.
-/

-- Credit: @Qwert-ly

open Polynomial

namespace Agrawal2400

noncomputable section

/-! ## One coefficient of the binomial expansion -/

private def pick (p k i : ℕ) (a : ℤ) : ℤ :=
  if i % p = k % p then a else 0

private def term (d p k i c : ℕ) : ℤ :=
  pick p k i ((if (d - i) % 2 = 0 then 1 else -1) * (c : ℤ))

-- The state at index i carries the exact binomial coefficient d.choose i.
private def scan (d p k : ℕ) (t : ℕ) : ℕ → ℕ → ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℤ) (fun _ _ => 0)
    (fun _ next i c =>
      next (i + 1) (c * (d - i) / (i + 1)) + term d p k i c) t

private theorem scan_eq (d p k t i : ℕ) :
    scan d p k t i (d.choose i) =
      ∑ j ∈ Finset.range t, term d p k (i + j) (d.choose (i + j)) := by
  induction t generalizing i with
  | zero => simp [scan]
  | succ t ih =>
    change scan d p k t (i + 1) (d.choose i * (d - i) / (i + 1)) +
      term d p k i (d.choose i) = _
    rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos i), ih,
      Finset.sum_range_succ']
    have shift (j : ℕ) : i + 1 + j = i + (j + 1) := by omega
    simp only [Nat.add_zero, shift]

private def residue (d p k : ℕ) : ℤ :=
  scan d p k (d + 1) 0 1 - (pick p k d 1 - pick p k 0 1)

private abbrev Cyc (q p : ℕ) := AddMonoidAlgebra (ZMod q) (ZMod p)

private def gen (q p : ℕ) : Cyc q p :=
  AddMonoidAlgebra.single 1 1

private theorem gen_pow (q p i : ℕ) :
    gen q p ^ i = AddMonoidAlgebra.single (i : ZMod p) (1 : ZMod q) := by
  rw [gen, AddMonoidAlgebra.single_pow, nsmul_eq_mul, mul_one, one_pow]

private theorem coeff_gen (q p i k : ℕ) :
    (gen q p ^ i).coeff (k : ZMod p) = (pick p k i 1 : ZMod q) := by
  rw [gen_pow, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp only [ZMod.natCast_eq_natCast_iff', pick, Int.cast_ite, Int.cast_one, Int.cast_zero]

private theorem coeff_term (q p d i k : ℕ) :
    (gen q p ^ i * (-1 : Cyc q p) ^ (d - i) * (d.choose i : Cyc q p)).coeff
      (k : ZMod p) = (term d p k i (d.choose i) : ZMod q) := by
  have hneg : (-1 : Cyc q p) = AddMonoidAlgebra.single 0 (-1) := by
    rw [AddMonoidAlgebra.single_neg, AddMonoidAlgebra.one_def]
  have hc : (d.choose i : Cyc q p) =
      AddMonoidAlgebra.single 0 (d.choose i : ZMod q) := rfl
  rw [gen_pow, hneg, hc, AddMonoidAlgebra.single_pow, smul_zero,
    AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
    add_zero, add_zero, one_mul, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp only [term, pick, ZMod.natCast_eq_natCast_iff', neg_one_pow_eq_ite, Nat.even_iff,
    Int.cast_ite, Int.cast_zero, Int.cast_mul, Int.cast_one, Int.cast_neg, Int.cast_natCast]

private theorem vanishes {q p d : ℕ} (k : ℕ)
    (h : (gen q p - 1) ^ d = gen q p ^ d - 1) :
    residue d p k % (q : ℤ) = 0 := by
  have e := congrArg (fun z : Cyc q p => z.coeff (k : ZMod p)) h
  change ((gen q p - 1) ^ d).coeff (k : ZMod p) =
    (gen q p ^ d - 1).coeff (k : ZMod p) at e
  have h0 := coeff_gen q p 0 k
  rw [pow_zero] at h0
  rw [sub_eq_add_neg (gen q p) 1, add_pow, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    coeff_gen, h0] at e
  simp only [coeff_term] at e
  have hs := scan_eq d p k (d + 1) 0
  simp only [Nat.choose_zero_right, Nat.zero_add] at hs
  rw [← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    residue, hs, Int.cast_sub, Int.cast_sub, Int.cast_sum, sub_eq_zero]
  exact e

/-! ## Evaluate at a suitable p-th root of unity -/

private def Divides (n p : ℕ) : Prop :=
  ((X : (ZMod n)[X]) ^ p - 1) ∣ (X - 1) ^ n - (X ^ n - 1)

private theorem evaluate {n p q : ℕ} (h : Divides n p) (hq : q ∣ n)
    (a : ZMod p) :
    let u : Cyc q p := AddMonoidAlgebra.single a 1
    (u - 1) ^ n = u ^ n - 1 := by
  let u : Cyc q p := AddMonoidAlgebra.single a 1
  have hu : u ^ p = 1 := by
    dsimp only [u]
    rw [AddMonoidAlgebra.single_pow, one_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rfl
  have hq' : ((X : (ZMod q)[X]) ^ p - 1) ∣ (X - 1) ^ n - (X ^ n - 1) := by
    unfold Divides at h
    simpa using Polynomial.map_dvd (ZMod.castHom hq (ZMod q)) h
  have hv := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero
    (algebraMap (ZMod q) (Cyc q p)) u hq' (by simp [Polynomial.eval₂_pow, hu])
  change (u - 1) ^ n = u ^ n - 1
  simpa [Polynomial.eval₂_pow, sub_eq_zero] using hv

-- Taking the inverse of q in the index group makes the q-th power of u
-- the standard generator, so the short expansion needs no reindexing.
private theorem reduced {n p q : ℕ} (h : Divides n p) (cop : n.Coprime p)
    (hq : q ∣ n) (prime : q.Prime) (k : ℕ) :
    residue (n / q) p k % (q : ℤ) = 0 := by
  let _ : Fact q.Prime := ⟨prime⟩
  let _ : CharP (Cyc q p) q := ⟨fun i => by
    change AddMonoidAlgebra.single (0 : ZMod p) (i : ZMod q) = 0 ↔ q ∣ i
    rw [AddMonoidAlgebra.single_eq_zero, ZMod.natCast_eq_zero_iff]⟩
  let u : Cyc q p := AddMonoidAlgebra.single (q : ZMod p)⁻¹ 1
  have hu : u ^ q = gen q p := by
    have unit := (ZMod.isUnit_iff_coprime q p).mpr (cop.coprime_dvd_left hq)
    dsimp only [u, gen]
    rw [AddMonoidAlgebra.single_pow, one_pow, nsmul_eq_mul, ZMod.mul_inv_of_unit _ unit]
  have e : (u - 1) ^ n = u ^ n - 1 := evaluate h hq (q : ZMod p)⁻¹
  have hn : q * (n / q) = n := Nat.mul_div_cancel' hq
  have shorter : (u - 1) ^ n = (u ^ q - 1) ^ (n / q) := by
    calc
      _ = (u - 1) ^ (q * (n / q)) := by rw [hn]
      _ = _ := by rw [pow_mul, sub_pow_char, one_pow]
  apply vanishes
  rw [← hu, ← pow_mul, hn, ← e, shorter]

/-! ## Small factors and the admissible bases -/

private def trial (n t : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => n)
    (fun _ next a => if n % a = 0 then a else next (a + 1)) t

private theorem trial_eq (n t a : ℕ) (ha : 2 ≤ a) (lo : a ≤ n.minFac)
    (hi : n.minFac < a + t ∨ n.minFac = n) : trial n t a = n.minFac := by
  induction t generalizing a with
  | zero =>
    change n = n.minFac
    omega
  | succ t ih =>
    change (if n % a = 0 then a else trial n t (a + 1)) = n.minFac
    split
    · rename_i h
      exact le_antisymm lo (Nat.minFac_le_of_dvd ha (Nat.dvd_of_mod_eq_zero h))
    · rename_i h
      have ne : a ≠ n.minFac := by
        intro he
        apply h
        rw [he]
        exact Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
      exact ih (a + 1) (by omega) (by omega) (by omega)

private def factor (n : ℕ) : ℕ := trial n 47 2

private theorem factor_eq {n : ℕ} (hn : 1 < n) (hu : n ≤ 2400) :
    factor n = n.minFac := by
  apply trial_eq n 47 2 le_rfl (Nat.minFac_prime hn.ne').two_le
  by_cases h : n.Prime
  · exact Or.inr h.minFac_eq
  · left
    by_contra! hbig
    have hsq := Nat.minFac_sq_le_self (Nat.zero_lt_of_lt hn) h
    have hle := Nat.mul_le_mul hbig hbig
    rw [sq] at hsq
    omega

private def bases : List ℕ :=
  [7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103, 107,
    127, 131, 139, 151, 163, 167, 179, 191, 199, 211, 223, 227, 239, 251,
    263, 271, 283, 307, 311, 331, 347, 359, 367, 379, 383, 419, 431, 439,
    443, 463, 467, 479, 487, 491, 499, 503, 523, 547, 563, 571, 587, 599,
    607, 619, 631, 643, 647, 659, 683, 691, 719, 727, 739, 743, 751, 787]

private theorem base_table :
    ((List.range 199).map (fun i => 7 + 4 * i)).filter
      (fun p => decide (factor p = p)) = bases := by
  decide +kernel

private theorem mem_bases {p : ℕ} (hp : p.Prime) (low : 5 ≤ p) (high : p ≤ 798)
    (r : p % 4 = 3) : p ∈ bases := by
  rw [← base_table, List.mem_filter, List.mem_map]
  refine ⟨⟨(p - 7) / 4, List.mem_range.mpr (by omega), by omega⟩, ?_⟩
  exact decide_eq_true ((factor_eq hp.one_lt (by omega)).trans hp.minFac_eq)

/-! ## The half-power test -/

-- Split the binary exponent at bit five. Both blocks are small enough for
-- kernel Nat powers, and the high block uses the reduced 32nd power.
private def powMod (x e n : ℕ) : ℕ :=
  (x ^ (e % 32) * (x ^ 32 % n) ^ (e / 32)) % n

private theorem powMod_eq (x e n : ℕ) : powMod x e n = x ^ e % n := by
  have h := ((Nat.mod_modEq (x ^ 32) n).pow (e / 32)).mul_left (x ^ (e % 32))
  rw [← pow_mul, ← pow_add, Nat.mod_add_div] at h
  exact h

private def signOK (n r : ℕ) : Bool := decide (r = 1) || decide (r = n - 1)

private theorem signOK_of_pow {n p e : ℕ} (hn : 1 < n)
    (h : (-(p : ZMod n)) ^ e = 1 ∨ (-(p : ZMod n)) ^ e = -1) :
    signOK n (powMod p e n) = true := by
  have hp : (p : ZMod n) ^ e = 1 ∨ (p : ZMod n) ^ e = -1 := by
    rw [neg_pow] at h
    rcases neg_one_pow_eq_or (ZMod n) e with he | he
    · simpa only [he, one_mul] using h
    · rw [he, neg_one_mul] at h
      rcases h with h | h
      · exact Or.inr (neg_eq_iff_eq_neg.mp h)
      · exact Or.inl (neg_inj.mp h)
  have hneg : (-1 : ZMod n).val = n - 1 := by
    cases n with
    | zero => omega
    | succ n => exact ZMod.val_neg_one n
  rw [powMod_eq, ← ZMod.val_natCast, Nat.cast_pow, signOK, Bool.or_eq_true_iff]
  rcases hp with h | h
  · exact Or.inl (decide_eq_true (by rw [h, ZMod.val_one'' hn.ne']))
  · exact Or.inr (decide_eq_true (by rw [h, hneg]))

/-! ## Certificate selection and verification -/

-- The table is only a hint. Every use of a smaller modulus checks both
-- its primality and its divisibility into n.
private def moduli : List (ℕ × ℕ) :=
  [(1209, 31), (1221, 37), (1233, 137), (1245, 83), (1271, 41), (1281, 61),
    (1305, 29), (1309, 17), (1353, 41), (1377, 17), (1387, 73), (1393, 199),
    (1425, 19), (1431, 53), (1519, 31), (1541, 67), (1581, 31), (1625, 13),
    (1649, 97), (1651, 127), (1653, 29), (1661, 151), (1665, 37), (1705, 31),
    (1729, 19), (1737, 193), (1785, 17), (1825, 73), (1849, 1849), (1881, 19),
    (1885, 29), (1891, 61), (1905, 127), (1921, 113), (1981, 283), (1991, 181),
    (2041, 157), (2071, 109), (2097, 233), (2107, 43), (2121, 101), (2133, 79),
    (2145, 13), (2233, 29), (2245, 449), (2257, 61), (2275, 13), (2289, 109),
    (2317, 331), (2321, 211), (2329, 137), (2337, 41), (2353, 181), (2385, 53)]

private def modulus (n : ℕ) : ℕ :=
  moduli.foldr (fun a rest => if a.1 = n then a.2 else rest) n

private def indexFor (n d p : ℕ) : ℕ :=
  if p < d ∧ n ≠ 1309 then 0 else 1

private def witness (n p q : ℕ) : Bool :=
  if q = n then
    decide (residue n p (indexFor n n p) % (n : ℤ) ≠ 0)
  else if 1 < q ∧ q ≤ 2400 ∧ factor q = q ∧ n % q = 0 then
    decide (residue (n / q) p (indexFor n (n / q) p) % (q : ℤ) ≠ 0)
  else false

private theorem witness_false {n p : ℕ} (h : Divides n p) (cop : n.Coprime p)
    (q : ℕ) : witness n p q = false := by
  unfold witness
  split
  · have e : (gen n p - 1) ^ n = gen n p ^ n - 1 := evaluate h (dvd_refl n) 1
    exact decide_eq_false_iff_not.mpr (fun hn => hn (vanishes _ e))
  · split
    · rename_i hg
      obtain ⟨hl, hu, hf, hd⟩ := hg
      have prime : q.Prime := Nat.prime_def_minFac.mpr
        ⟨hl, (factor_eq hl hu).symm.trans hf⟩
      exact decide_eq_false_iff_not.mpr
        (fun hn => hn (reduced h cop (Nat.dvd_of_mod_eq_zero hd) prime _))
    · rfl

private def cell (n bound p : ℕ) : Bool :=
  if p + 2 ≤ bound then
    if (n * n - 1) % p = 0 then true
    else if signOK n (powMod p ((n - 1) / 2) n) = true then witness n p (modulus n)
    else true
  else true

private def every (f : ℕ → Bool) : List ℕ → Bool
  | [] => true
  | x :: xs => f x && every f xs

private theorem every_spec {f : ℕ → Bool} {xs : List ℕ} {x : ℕ}
    (h : every f xs = true) (hx : x ∈ xs) : f x = true := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rw [every, Bool.and_eq_true_iff] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact ih h.2 hx

private def row (n : ℕ) : Bool :=
  if factor n = n then true else every (cell n (n / factor n)) bases

private theorem row_spec {n p : ℕ} (ok : row n = true)
    (hn : 1 < n) (hu : n ≤ 2400) (hc : ¬ n.Prime) (mem : p ∈ bases)
    (bound : (p + 2) * n.minFac ≤ n)
    (sign : signOK n (powMod p ((n - 1) / 2) n) = true)
    (h : Divides n p) (cop : n.Coprime p) : p ∣ n ^ 2 - 1 := by
  have ne := (Nat.not_prime_iff_minFac_lt hn).mp hc
  rw [row, factor_eq hn hu, if_neg ne.ne] at ok
  have e := every_spec ok mem
  have hb := (Nat.le_div_iff_mul_le (Nat.minFac_prime hn.ne').pos).mpr bound
  rw [cell, if_pos hb] at e
  by_cases hd : (n * n - 1) % p = 0
  · rw [sq]
    exact Nat.dvd_of_mod_eq_zero hd
  · rw [if_neg hd, if_pos sign, witness_false h cop] at e
    cases e

/-! ## Bounded kernel checks -/

private def batch (a t : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun i prev => row (1201 + 2 * (a + i)) && prev) t

private def Covered (a t : ℕ) : Prop :=
  ∀ i : ℕ, a ≤ i → i < a + t → row (1201 + 2 * i) = true

private theorem cover (a t : ℕ) (h : batch a t = true) : Covered a t := by
  induction t with
  | zero => intro i hi hi'; omega
  | succ t ih =>
    change (row (1201 + 2 * (a + t)) && batch a t) = true at h
    rw [Bool.and_eq_true_iff] at h
    intro i lo hi
    by_cases he : i = a + t
    · rw [he]
      exact h.1
    · exact ih h.2 i lo (by omega)

private theorem join (a t u : ℕ) (l : Covered a t) (r : Covered (a + t) u) :
    Covered a (t + u) := by
  intro i lo hi
  by_cases h : i < a + t
  · exact l i lo h
  · exact r i (Nat.le_of_not_gt h) (by omega)

private theorem b0 : Covered 0 10 := cover 0 10 (by decide +kernel)
private theorem b10 : Covered 10 10 := cover 10 10 (by decide +kernel)
private theorem b20 : Covered 20 10 := cover 20 10 (by decide +kernel)
private theorem b30 : Covered 30 10 := cover 30 10 (by decide +kernel)
private theorem b40 : Covered 40 10 := cover 40 10 (by decide +kernel)
private theorem b50 : Covered 50 10 := cover 50 10 (by decide +kernel)
private theorem b60 : Covered 60 10 := cover 60 10 (by decide +kernel)
private theorem b70 : Covered 70 10 := cover 70 10 (by decide +kernel)
private theorem b80 : Covered 80 10 := cover 80 10 (by decide +kernel)
private theorem b90 : Covered 90 10 := cover 90 10 (by decide +kernel)
private theorem b100 : Covered 100 10 := cover 100 10 (by decide +kernel)
private theorem b110 : Covered 110 10 := cover 110 10 (by decide +kernel)
private theorem b120 : Covered 120 10 := cover 120 10 (by decide +kernel)
private theorem b130 : Covered 130 10 := cover 130 10 (by decide +kernel)
private theorem b140 : Covered 140 10 := cover 140 10 (by decide +kernel)
private theorem b150 : Covered 150 10 := cover 150 10 (by decide +kernel)
private theorem b160 : Covered 160 10 := cover 160 10 (by decide +kernel)
private theorem b170 : Covered 170 10 := cover 170 10 (by decide +kernel)
private theorem b180 : Covered 180 10 := cover 180 10 (by decide +kernel)
private theorem b190 : Covered 190 10 := cover 190 10 (by decide +kernel)
private theorem b200 : Covered 200 10 := cover 200 10 (by decide +kernel)
private theorem b210 : Covered 210 10 := cover 210 10 (by decide +kernel)
private theorem b220 : Covered 220 10 := cover 220 10 (by decide +kernel)
private theorem b230 : Covered 230 10 := cover 230 10 (by decide +kernel)
private theorem b240 : Covered 240 10 := cover 240 10 (by decide +kernel)
private theorem b250 : Covered 250 10 := cover 250 10 (by decide +kernel)
private theorem b260 : Covered 260 10 := cover 260 10 (by decide +kernel)
private theorem b270 : Covered 270 10 := cover 270 10 (by decide +kernel)
private theorem b280 : Covered 280 10 := cover 280 10 (by decide +kernel)
private theorem b290 : Covered 290 10 := cover 290 10 (by decide +kernel)
private theorem b300 : Covered 300 10 := cover 300 10 (by decide +kernel)
private theorem b310 : Covered 310 10 := cover 310 10 (by decide +kernel)
private theorem b320 : Covered 320 10 := cover 320 10 (by decide +kernel)
private theorem b330 : Covered 330 10 := cover 330 10 (by decide +kernel)
private theorem b340 : Covered 340 10 := cover 340 10 (by decide +kernel)
private theorem b350 : Covered 350 10 := cover 350 10 (by decide +kernel)
private theorem b360 : Covered 360 10 := cover 360 10 (by decide +kernel)
private theorem b370 : Covered 370 10 := cover 370 10 (by decide +kernel)
private theorem b380 : Covered 380 10 := cover 380 10 (by decide +kernel)
private theorem b390 : Covered 390 10 := cover 390 10 (by decide +kernel)
private theorem b400 : Covered 400 10 := cover 400 10 (by decide +kernel)
private theorem b410 : Covered 410 10 := cover 410 10 (by decide +kernel)
private theorem b420 : Covered 420 10 := cover 420 10 (by decide +kernel)
private theorem b430 : Covered 430 10 := cover 430 10 (by decide +kernel)
private theorem b440 : Covered 440 10 := cover 440 10 (by decide +kernel)
private theorem b450 : Covered 450 10 := cover 450 10 (by decide +kernel)
private theorem b460 : Covered 460 10 := cover 460 10 (by decide +kernel)
private theorem b470 : Covered 470 10 := cover 470 10 (by decide +kernel)
private theorem b480 : Covered 480 10 := cover 480 10 (by decide +kernel)
private theorem b490 : Covered 490 10 := cover 490 10 (by decide +kernel)
private theorem b500 : Covered 500 10 := cover 500 10 (by decide +kernel)
private theorem b510 : Covered 510 10 := cover 510 10 (by decide +kernel)
private theorem b520 : Covered 520 10 := cover 520 10 (by decide +kernel)
private theorem b530 : Covered 530 10 := cover 530 10 (by decide +kernel)
private theorem b540 : Covered 540 10 := cover 540 10 (by decide +kernel)
private theorem b550 : Covered 550 10 := cover 550 10 (by decide +kernel)
private theorem b560 : Covered 560 10 := cover 560 10 (by decide +kernel)
private theorem b570 : Covered 570 10 := cover 570 10 (by decide +kernel)
private theorem b580 : Covered 580 10 := cover 580 10 (by decide +kernel)
private theorem b590 : Covered 590 10 := cover 590 10 (by decide +kernel)

private theorem interval : Covered 0 600 :=
  join 0 300 300 (join 0 150 150 (join 0 70 80 (join 0 30 40 (join 0 10 20 b0 (join 10 10 10
    b10 b20)) (join 30 20 20 (join 30 10 10 b30 b40) (join 50 10 10 b50 b60))) (join 70 40 40
    (join 70 20 20 (join 70 10 10 b70 b80) (join 90 10 10 b90 b100)) (join 110 20 20 (join 110
    10 10 b110 b120) (join 130 10 10 b130 b140)))) (join 150 70 80 (join 150 30 40 (join 150
    10 20 b150 (join 160 10 10 b160 b170)) (join 180 20 20 (join 180 10 10 b180 b190) (join
    200 10 10 b200 b210))) (join 220 40 40 (join 220 20 20 (join 220 10 10 b220 b230) (join
    240 10 10 b240 b250)) (join 260 20 20 (join 260 10 10 b260 b270) (join 280 10 10 b280
    b290))))) (join 300 150 150 (join 300 70 80 (join 300 30 40 (join 300 10 20 b300 (join 310
    10 10 b310 b320)) (join 330 20 20 (join 330 10 10 b330 b340) (join 350 10 10 b350 b360)))
    (join 370 40 40 (join 370 20 20 (join 370 10 10 b370 b380) (join 390 10 10 b390 b400))
    (join 410 20 20 (join 410 10 10 b410 b420) (join 430 10 10 b430 b440)))) (join 450 70 80
    (join 450 30 40 (join 450 10 20 b450 (join 460 10 10 b460 b470)) (join 480 20 20 (join 480
    10 10 b480 b490) (join 500 10 10 b500 b510))) (join 520 40 40 (join 520 20 20 (join 520 10
    10 b520 b530) (join 540 10 10 b540 b550)) (join 560 20 20 (join 560 10 10 b560 b570) (join
    580 10 10 b580 b590)))))

private theorem row_ok {n : ℕ} (hl : 1200 < n) (hu : n ≤ 2400) (odd : Odd n) :
    row n = true := by
  have hr := Nat.odd_iff.mp odd
  have e : 1201 + 2 * ((n - 1201) / 2) = n := by omega
  have ok := interval ((n - 1201) / 2) (Nat.zero_le _) (by omega)
  rwa [e] at ok

private theorem base_bound {n p : ℕ} (hn : 1 < n) (hu : n ≤ 2400) (odd : Odd n)
    (b : (p + 2) * n.minFac ≤ n) : p ≤ 798 := by
  have h2 := (Nat.minFac_prime hn.ne').two_le
  have ne : n.minFac ≠ 2 := by
    intro he
    have hd := Nat.minFac_dvd n
    rw [he] at hd
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr hd)
  have h3 : 3 ≤ n.minFac := by omega
  have h := (Nat.mul_le_mul_left (p + 2) h3).trans (b.trans hu)
  omega

end

end Agrawal2400

open Agrawal2400

theorem OMA.solution : OMA.R_wp_agrawal_s_conjecture_R1_H3_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n p hl hu hn hc odd hp low cop _ bound _ _ _ mult r pos neg
  have b := bound odd
  have mem := mem_bases hp low (base_bound hn hu odd b) r
  have h : Divides n p := (dvd_pow_self _ (Nat.minFac_prime hn.ne').ne_zero).trans mult
  refine row_spec (row_ok hl hu odd) hn hu hc mem b (signOK_of_pow hn ?_) h cop
  by_cases hs : IsSquare (n : ZMod p)
  · exact Or.inl (pos hs)
  · exact Or.inr (neg hs)
