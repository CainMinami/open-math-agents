import OMAReductions.R_OeisA103662_conjecture_variants_a_40_R1_H2_R2_H2_R1
import Mathlib

/- Run 33 addendum. Check 4000 lifts in parallel, using exact natural-number
   arithmetic. The reduction supplies the prefix bound, eight-digit congruence,
   digit transfer, and scalar scan lemma. -/

namespace FortyBlocks

open Finset FortiethPowerSieve

def clean (h x : ℕ) : Prop := ∀ i < h, x / 10^i % 10 ≠ 0

def scan (h x : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ more v => (v % 10 == 0) || more (v / 10)) h x

theorem scan_sound {h x : ℕ} (a : scan h x = true) :
    ∃ i < h, x / 10^i % 10 = 0 :=
  (tail_scan_correct h x).mp a

-- Only small bounds use this fold. Its index is the exponent.
def total (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i s => s + f i) n

theorem total_eq (n : ℕ) (f : ℕ → ℕ) :
    total n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    change total n f + f n = _
    rw [ih, sum_range_succ]

-- The specification is a finite sum. It never has to be enumerated in
-- the closed calculation.
def pack (w n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range n, f i * (2^w)^i

theorem pack_zero (w : ℕ) (f : ℕ → ℕ) : pack w 0 f = 0 := by
  simp [pack]

theorem pack_head (w n : ℕ) (f : ℕ → ℕ) :
    pack w (n+1) f = 2^w * pack w n (fun i => f (i+1)) + f 0 := by
  unfold pack
  rw [sum_range_succ', mul_sum]
  simp only [pow_zero, mul_one]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

theorem pack_add (w n : ℕ) (f g : ℕ → ℕ) :
    pack w n f + pack w n g = pack w n (fun i => f i + g i) := by
  simp only [pack, add_mul, sum_add_distrib]

theorem pack_mul (w n a : ℕ) (f : ℕ → ℕ) :
    a * pack w n f = pack w n (fun i => a * f i) := by
  simp only [pack, mul_sum, mul_assoc]

theorem pack_congr {w n : ℕ} {f g : ℕ → ℕ}
    (h : ∀ i < n, f i = g i) : pack w n f = pack w n g := by
  apply sum_congr rfl
  intro i hi
  rw [h i (mem_range.mp hi)]

theorem pack_get (w n : ℕ) (f : ℕ → ℕ)
    (bound : ∀ i < n, f i < 2^w) (i : ℕ) (hi : i < n) :
    pack w n f / 2^(w*i) % 2^w = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    have h0 := bound 0 (Nat.zero_lt_succ n)
    rw [pack_head]
    cases i with
    | zero => simp [Nat.mod_eq_of_lt h0]
    | succ i =>
      rw [Nat.mul_succ, Nat.add_comm (w*i), pow_add, ← Nat.div_div_eq_div_mul,
        Nat.mul_add_div (Nat.two_pow_pos w), Nat.div_eq_of_lt h0, add_zero]
      exact ih (fun j => f (j+1)) (fun j hj => bound (j+1) (by omega)) i (by omega)

def stamp (w n v : ℕ) : ℕ := v * (((1 <<< (w*n))-1) / ((1 <<< w)-1))

theorem stamp_eq {w : ℕ} (hw : 0 < w) (n v : ℕ) :
    stamp w n v = pack w n (fun _ => v) := by
  have h : 1 < 2^w := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hw.ne'
  unfold stamp pack
  rw [Nat.one_shiftLeft, Nat.one_shiftLeft, pow_mul, ← geom_sum_mul_of_one_le h.le n,
    Nat.mul_div_cancel _ (by omega), mul_sum]

-- Shift and mask each field. No shift across a field boundary can enter
-- the retained part. The caller must bound the input fields first.
def cut (w n j l x : ℕ) : ℕ := (x >>> j) &&& stamp w n (2^l-1)

theorem divmod_ext {a b d : ℕ} (hm : a % d = b % d) (hd : a / d = b / d) :
    a = b := by
  calc
    a = d * (a / d) + a % d := (Nat.div_add_mod _ _).symm
    _ = b := by rw [hm, hd, Nat.div_add_mod]

theorem cut_pack {w j l : ℕ} (hw : 0 < w) (fit : j + l ≤ w)
    (n : ℕ) (f : ℕ → ℕ) (bound : ∀ i < n, f i < 2^w) :
    cut w n j l (pack w n f) = pack w n (fun i => f i / 2^j % 2^l) := by
  unfold cut
  rw [stamp_eq hw, Nat.shiftRight_eq_div_pow]
  have hm : 2^l - 1 < (2:ℕ)^w := by
    have hb := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show l ≤ w by omega)
    have hp := Nat.two_pow_pos l
    omega
  induction n generalizing f with
  | zero => simp [pack_zero]
  | succ n ih =>
    have h0 := bound 0 (Nat.zero_lt_succ n)
    have h1 := Nat.mod_lt (f 0 / 2^j) (Nat.two_pow_pos l)
    have h2 := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show l ≤ w by omega)
    have h3 : 2^j * 2^l ∣ (2:ℕ)^w := by
      rw [← pow_add]
      exact pow_dvd_pow _ fit
    rw [pack_head, pack_head w n (fun _ => 2^l - 1),
      pack_head w n (fun i => f i / 2^j % 2^l)]
    apply divmod_ext (d := 2^w)
    · rw [Nat.and_mod_two_pow, Nat.mul_add_mod, Nat.mod_eq_of_lt hm,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (lt_of_lt_of_le h1 h2)]
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (show l ≤ w by omega)),
        ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (f 0)]
      rw [← Nat.mod_mod_of_dvd _ h3, Nat.mul_add_mod, Nat.mod_eq_of_lt h0]
    · rw [Nat.and_div_two_pow, Nat.div_div_eq_div_mul, mul_comm (2^j) (2^w),
        ← Nat.div_div_eq_div_mul, Nat.mul_add_div (Nat.two_pow_pos w),
        Nat.div_eq_of_lt h0, add_zero, Nat.mul_add_div (Nat.two_pow_pos w),
        Nat.div_eq_of_lt hm, add_zero, Nat.mul_add_div (Nat.two_pow_pos w),
        Nat.div_eq_of_lt (lt_of_lt_of_le h1 h2), add_zero]
      exact ih (fun i => f (i+1)) (fun i hi => bound (i+1) (by omega))

-- Exact division by p via a single reciprocal multiply in each field.
theorem reciprocal {x p R : ℕ} (hp : 0 < p) (h : x*p < R) :
    x * (R / p + 1) / R = x / p := by
  apply Nat.div_eq_of_lt_le
  · calc
      x / p * R ≤ x / p * (p * (R / p + 1)) :=
        Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ R hp).le
      _ = (x / p * p) * (R / p + 1) := by rw [mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self x p)
  · apply Nat.lt_of_mul_lt_mul_left (a := p)
    calc
      p * (x * (R / p + 1)) = x * (p * (R / p) + p) := by ring
      _ ≤ x * (R + p) := Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_div_le R p) _)
      _ < (x + 1) * R := by rw [mul_add, add_mul, one_mul]; omega
      _ ≤ p * (x / p + 1) * R := Nat.mul_le_mul_right _ (Nat.lt_mul_div_succ x hp)
      _ = _ := by ring

def half (t : ℕ) (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k % 2 = 0 then f (k/2) % 10^t else f (k/2) / 10^t

theorem half_even (t : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    half t f (2*i) = f i % 10^t := by
  simp [half]

theorem half_odd (t : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    half t f (2*i+1) = f i / 10^t := by
  unfold half
  rw [show (2*i+1) % 2 = 1 by omega, show (2*i+1) / 2 = i by omega]
  simp

theorem regroup (t n : ℕ) (f : ℕ → ℕ) :
    pack (9*(2*t)) n (fun i => f i % 10^t + 2^(9*t) * (f i / 10^t)) =
      pack (9*t) (2*n) (half t f) := by
  induction n with
  | zero => simp [pack_zero]
  | succ n ih =>
    rw [show 2*n.succ = 2*n+1+1 by omega]
    unfold pack at ih ⊢
    rw [sum_range_succ, sum_range_succ _ (2*n+1), sum_range_succ _ (2*n), ih,
      half_even, half_odd, show 9*(2*t) = 9*t*2 by omega, pow_mul,
      ← pow_mul, pow_succ (2^(9*t)) (2*n)]
    ring

-- The reciprocal still needs 10*t bits of precision. The quotient uses
-- fewer than 8*t bits, so both fit inside one 18*t-bit field.
def separate (t n x : ℕ) : ℕ :=
  let R := 2^(9*t)
  let p := 10^t
  let y := cut (9*(2*t)) n (10*t) (8*t) ((2^(10*t) / p + 1) * x)
  x + (R-p)*y

theorem separate_pack (t n : ℕ) (ht : 0 < t) (f : ℕ → ℕ)
    (hb : ∀ i < n, f i < 10^(2*t)) :
    separate t n (pack (9*(2*t)) n f) = pack (9*t) (2*n) (half t f) := by
  let R : ℕ := 2^(9*t)
  let S : ℕ := 2^(10*t)
  let p : ℕ := 10^t
  have hp : 0 < p := by unfold p; positivity
  have hS : 0 < S := Nat.two_pow_pos _
  have pr : p ≤ R := by
    unfold p R
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hp3 : p^3 ≤ S := by
    unfold p S
    rw [← pow_mul, mul_comm t 3, pow_mul 10, pow_mul 2]
    exact Nat.pow_le_pow_left (by decide) _
  have fx (i : ℕ) (hi : i < n) : f i < p*p := by
    simpa only [p, two_mul, pow_add] using hb i hi
  have reci (i : ℕ) (hi : i < n) :
      (S/p+1)*f i / S = f i / p := by
    rw [mul_comm (S/p+1)]
    apply reciprocal hp
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (fx i hi) hp)
      (by simpa only [pow_succ, pow_zero, one_mul] using hp3)
  have small (i : ℕ) (hi : i < n) : f i / p < 2^(8*t) := by
    refine lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul hp).2 (fx i hi)) ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have bound (i : ℕ) (hi : i < n) : (S/p+1)*f i < 2^(9*(2*t)) := by
    rw [show 9*(2*t) = 8*t+10*t by omega, pow_add]
    exact (Nat.div_lt_iff_lt_mul hS).1 (by rw [reci i hi]; exact small i hi)
  unfold separate
  dsimp only
  rw [pack_mul, cut_pack (by omega) (by omega) _ _ bound, pack_mul,
    pack_add, ← regroup t n f]
  apply pack_congr
  intro i hi
  change f i + (R-p) * (((S/p+1)*f i / S) % 2^(8*t)) = f i % p + R*(f i / p)
  rw [reci i hi, Nat.mod_eq_of_lt (small i hi)]
  calc
    _ = (p * (f i / p) + f i % p) + (R-p)*(f i / p) :=
      congrArg (fun z => z + (R-p)*(f i / p)) (Nat.div_add_mod (f i) p).symm
    _ = f i % p + (R-p+p)*(f i / p) := by ring
    _ = _ := by rw [Nat.sub_add_cancel pr]

theorem clean_low {h n x : ℕ} (a : clean n x) (le : h ≤ n) :
    clean h (x % 10^h) := by
  intro i hi
  have he : x % 10^h ≡ x [MOD 10^h] := Nat.mod_modEq _ _
  rw [congruent_digit he hi]
  exact a i (hi.trans_le le)

theorem clean_drop {h n k x : ℕ} (a : clean n x) (le : k+h ≤ n) :
    clean h (x / 10^k) := by
  intro i hi
  rw [Nat.div_div_eq_div_mul, ← pow_add]
  exact a (k+i) (by omega)

-- Convert 2^k decimal digits per field to one digit per nine-bit field.
-- Adding 15 sets bit 4 precisely at the nonzero decimal digits.
def marks (k : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun n x => x + stamp 9 n 15)
    (fun a recFn n x => recFn (2*n) (separate (2^a) n x)) k

theorem marks_sound (k n : ℕ) (f : ℕ → ℕ)
    (hb : ∀ i < n, f i < 10^(2^k)) (i : ℕ) (hi : i < n)
    (ok : clean (2^k) (f i)) (j : ℕ) (hj : j < 2^k) :
    (marks k n (pack (9*2^k) n f)).testBit (9*(2^k*i+j)+4) = true := by
  induction k generalizing n f i j with
  | zero =>
    have z : j = 0 := by simpa using hj
    subst j
    have non := ok 0 (by decide)
    have hs : ∀ x < n, f x < 10 := by simpa using hb
    simp only [pow_zero, Nat.div_one] at non
    change (pack 9 n f + stamp 9 n 15).testBit (9*(1*i+0)+4) = true
    rw [one_mul, add_zero, stamp_eq (by decide : 0 < 9), pack_add]
    have u := pack_get 9 n (fun x => f x + 15)
      (fun x hx => by have := hs x hx; omega) i hi
    rw [Nat.testBit_eq_decide_div_mod_eq, pow_add, ← Nat.div_div_eq_div_mul]
    apply decide_eq_true
    have e : ∀ m : ℕ, m / 2^4 % 2 = (m % 2^9) / 2^4 % 2 := by
      intro m
      omega
    rw [e, u]
    have := hs i hi
    omega
  | succ k ih =>
    let t := 2^k
    have ht : 0 < t := Nat.two_pow_pos k
    rw [pow_succ' (2:ℕ) k] at hb ok hj ⊢
    change (marks k (2*n) (separate t n (pack (9*(2*t)) n f))).testBit
      (9*(2*t*i+j)+4) = true
    rw [separate_pack t n ht f hb]
    have bound : ∀ x < 2*n, half t f x < 10^t := by
      intro x hx
      have h := hb (x/2) (by omega)
      rw [two_mul, pow_add] at h
      unfold half
      split
      · exact Nat.mod_lt _ (by positivity)
      · exact (Nat.div_lt_iff_lt_mul (by positivity)).2 h
    by_cases h : j < t
    · rw [show 2*t*i+j = t*(2*i)+j by ring]
      apply ih (2*n) (half t f) bound (2*i) (by omega) _ j h
      rw [half_even]
      exact clean_low ok (by omega)
    · have h' : j-t < t := by change j < 2*t at hj; omega
      rw [show 2*t*i+j = t*(2*i+1)+(j-t) by
        rw [mul_add, mul_one, add_assoc, Nat.add_sub_of_le (le_of_not_gt h)]; ring]
      apply ih (2*n) (half t f) bound (2*i+1) (by omega) _ (j-t) h'
      rw [half_odd]
      exact clean_drop ok (by omega)

def collapse (k x : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) x
    (fun a z => z &&& (z >>> (9*2^a))) k

theorem collapse_sound (k x p : ℕ)
    (ok : ∀ j < 2^k, x.testBit (p+9*j) = true) :
    (collapse k x).testBit p = true := by
  induction k generalizing p with
  | zero => simpa [collapse] using ok 0 (by decide)
  | succ k ih =>
    change (collapse k x &&& (collapse k x >>> (9*2^k))).testBit p = true
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
    rw [pow_succ] at ok
    constructor
    · exact ih p (fun j hj => ok j (by omega))
    · apply ih
      intro j hj
      rw [show 9*2^k+p+9*j = p+9*(2^k+j) by ring]
      exact ok (2^k+j) (by omega)

-- Build the twelve packed vectors of monomials by a triangular recurrence.
-- The recurrence depends only on the common field width and row length.
def series (q n m : ℕ) : ℕ := ∑ i ∈ range n, i^m * q^i

theorem series_shift (q n m : ℕ) :
    q * ((∑ j ∈ range m, m.choose j * series q n j) + series q n m) + 0^m =
    series q n m + n^m * q^n := by
  have a : (∑ j ∈ range (m+1), m.choose j * series q n j) =
      ∑ i ∈ range n, (i+1)^m * q^i := by
    unfold series
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro i _
    rw [add_pow, sum_mul]
    refine sum_congr rfl ?_
    intro j _
    simp only [Nat.cast_id, one_pow, mul_one]
    ring
  rw [sum_range_succ, Nat.choose_self, one_mul] at a
  rw [a]
  calc
    _ = ∑ i ∈ range (n+1), i^m * q^i := by
      rw [sum_range_succ', mul_sum, pow_zero, mul_one]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [pow_succ]
      ring
    _ = _ := sum_range_succ (fun i => i^m * q^i) n

def bigPower (q n : ℕ) : ℕ :=
  if q == 2^576 then 1 <<< (576*n) else q^n

theorem bigPower_eq (q n : ℕ) : bigPower q n = q^n := by
  unfold bigPower
  split
  · next h => rw [Nat.one_shiftLeft, pow_mul, beq_iff_eq.mp h]
  · rfl

def nextSeries (q n m : ℕ) (v : ℕ → ℕ) : ℕ :=
  (n^m * bigPower q n - (0^m + q * total m (fun j => m.choose j * v j))) / (q-1)

theorem nextSeries_eq {q : ℕ} (hq : 1 < q) (n m : ℕ)
    (v : ℕ → ℕ) (hv : ∀ j < m, v j = series q n j) :
    nextSeries q n m v = series q n m := by
  have sumEq : total m (fun j => m.choose j * v j) =
      ∑ j ∈ range m, m.choose j * series q n j := by
    rw [total_eq]
    apply sum_congr rfl
    intro j hj
    rw [hv j (mem_range.mp hj)]
  let a := ∑ j ∈ range m, m.choose j * series q n j
  let b := series q n m
  have shift : q*(a+b)+0^m = b+n^m*q^n := series_shift q n m
  have hh : n^m*q^n = (q-1)*b + (0^m + q*a) := by
    have key : b + n^m*q^n = b + ((q-1)*b + (0^m+q*a)) := by
      rw [← shift]
      calc
        _ = q*a + (q-1+1)*b + 0^m := by rw [Nat.sub_add_cancel hq.le]; ring
        _ = _ := by ring
    exact Nat.add_left_cancel key
  unfold nextSeries
  rw [bigPower_eq, sumEq]
  change (n^m*q^n - (0^m+q*a)) / (q-1) = b
  rw [hh, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega)]

def table (q n k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun m v j => if j == m then nextSeries q n m v else v j) k

theorem table_eq {q : ℕ} (hq : 1 < q) (n k j : ℕ) (hj : j < k) :
    table q n k j = series q n j := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    change (if j == k then nextSeries q n k (table q n k) else table q n k j) = _
    by_cases h : j = k
    · subst j
      simp only [beq_self_eq_true, if_true]
      exact nextSeries_eq hq n k _ ih
    · simp only [beq_iff_eq, h, if_false]
      exact ih j (by omega)

-- b = 2*r + 250000*t. Terms of order 12 or more vanish modulo 10^71.
def base (r t : ℕ) : ℕ := 2*r + 250000*t
def coeff (r j : ℕ) : ℕ :=
  2^40 * 125000^j * r^(40-j) * (40:ℕ).choose j
def poly (r t : ℕ) : ℕ := ∑ j ∈ range 12, coeff r j * t^j

theorem expand (r t : ℕ) :
    (base r t)^40 = ∑ j ∈ range 41, coeff r j * t^j := by
  rw [show base r t = 2*(125000*t+r) by unfold base; ring, mul_pow, add_pow, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_pow, Nat.cast_id]
  unfold coeff
  ring

theorem chop (r t m k n : ℕ) (h : m ∣ 2^40 * 125000^k) :
    (∑ i ∈ range (k+n), coeff r i * t^i) % m =
    (∑ i ∈ range k, coeff r i * t^i) % m := by
  rw [sum_range_add]
  have hd : m ∣ ∑ i ∈ range n, coeff r (k+i) * t^(k+i) := by
    apply dvd_sum
    intro i _
    unfold coeff
    rw [pow_add 125000, ← mul_assoc (2^40)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _) _
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, add_zero, Nat.mod_mod]

theorem poly_mod (r t : ℕ) :
    (base r t)^40 % 10^71 = poly r t % 10^71 := by
  rw [expand]
  exact chop r t (10^71) 12 29 (by decide)

theorem base_low (r t : ℕ) :
    (base r t)^40 ≡ (2*r)^40 [MOD 10^7] := by
  have hd : 10^7 ∣ coeff r 1 * t^1 := by
    unfold coeff
    rw [Nat.choose_one_right, mul_right_comm (2^40 * 125000^1) _ 40]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
  change (base r t)^40 % 10^7 = (2*r)^40 % 10^7
  rw [expand, chop r t (10^7) 2 39 (by decide), sum_range_succ, Nat.add_mod,
    Nat.mod_eq_zero_of_dvd hd, add_zero, Nat.mod_mod, sum_range_one]
  simp [coeff, mul_pow]

-- All variables here are naturals, including the one-sided rounding.
-- B is the scale, M the modulus, E the discarded decimal factor, D = M/E.
def up (B M x : ℕ) : ℕ := B*x/M+1

theorem rounded_sum {B M : ℕ} (hM : 0 < M) (f w : ℕ → ℕ) (n : ℕ)
    (err : M * (∑ j ∈ range n, w j) < B) :
    M * (∑ j ∈ range n, up B M (f j) * w j) / B =
    ∑ j ∈ range n, f j * w j := by
  apply Nat.div_eq_of_lt_le
  · rw [sum_mul, mul_sum]
    apply sum_le_sum
    intro j _
    calc
      f j * w j * B = B*f j*w j := by ring
      _ ≤ M * up B M (f j) * w j :=
        Nat.mul_le_mul_right _ (Nat.lt_mul_div_succ (B*f j) hM).le
      _ = _ := by ring
  · rw [add_mul, one_mul]
    refine lt_of_le_of_lt ?_ (Nat.add_lt_add_left err _)
    rw [mul_sum, sum_mul, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    calc
      M * (up B M (f j) * w j) = (M * (B*f j/M) + M) * w j := by unfold up; ring
      _ ≤ (B*f j+M) * w j :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_div_le _ _) _)
      _ = _ := by ring

theorem recover {B D E F S A : ℕ} (hE : 0 < E)
    (he : E*D*S/B = F) (ha : A % B = S % B) :
    D * (A % B) / B = F % (E*D) / E := by
  rw [ha, ← Nat.mul_mod_mul_left, Nat.mod_mul_left_div_self,
    Nat.mod_mul_right_div_self, ← he, Nat.div_div_eq_div_mul, mul_comm B E,
    mul_assoc E, Nat.mul_div_mul_left _ _ hE]

-- For j > 0 absorb the common divisor into the fixed table. Only a
-- much smaller scalar depends on r. The constant term is handled directly.
def factor (j : ℕ) : ℕ := Nat.gcd (2^40 * 125000^j * (40:ℕ).choose j) (10^71)
def basis (r j : ℕ) : ℕ := if j == 0 then coeff r j % 10^71 else factor j
def mult (r j : ℕ) : ℕ := if j == 0 then 1 else coeff r j % 10^71 / factor j
def cap (j : ℕ) : ℕ := if j == 0 then 1 else 10^71 / factor j
def scaled (r j : ℕ) : ℕ := up (2^426) (10^71) (basis r j) * mult r j
def raw (r t : ℕ) : ℕ := ∑ j ∈ range 12, scaled r j * t^j
def reduced (r t : ℕ) : ℕ := ∑ j ∈ range 12, coeff r j % 10^71 * t^j

theorem basis_mult (r j : ℕ) : basis r j * mult r j = coeff r j % 10^71 := by
  unfold basis mult
  split
  · exact mul_one _
  · apply Nat.mul_div_cancel'
    apply (Nat.dvd_mod_iff (show factor j ∣ 10^71 from Nat.gcd_dvd_right _ _)).2
    unfold coeff
    rw [mul_right_comm (2^40 * 125000^j)]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _

theorem mult_bound (r j : ℕ) : mult r j ≤ cap j := by
  unfold mult cap
  split
  · exact le_rfl
  · exact Nat.div_le_div_right (Nat.mod_lt _ (by decide : 0 < (10:ℕ)^71)).le

theorem error_limit : 10^71 * total 12 (fun j => cap j * 4000^j) < 2^426 := by
  decide +kernel

theorem raw_div (r t : ℕ) (ht : t < 4000) :
    10^71 * raw r t / 2^426 = reduced r t := by
  have limit := error_limit
  rw [total_eq] at limit
  have err : 10^71 * (∑ j ∈ range 12, mult r j * t^j) < 2^426 := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) limit
    exact sum_le_sum fun j _ => Nat.mul_le_mul (mult_bound r j) (Nat.pow_le_pow_left ht.le j)
  have h := rounded_sum (B := 2^426) (by decide : 0 < (10:ℕ)^71)
    (basis r) (fun j => mult r j * t^j) 12 err
  simp only [← mul_assoc, basis_mult] at h
  exact h

theorem weight_bound {t : ℕ} (ht : t < 4000) :
    (∑ j ∈ range 12, t^j) ≤ 12 * 4000^11 := by
  calc
    _ ≤ ∑ _j ∈ range 12, (4000:ℕ)^11 := by
      apply sum_le_sum
      intro j hj
      exact (Nat.pow_le_pow_left ht.le j).trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (mem_range.mp hj)))
    _ = _ := by simp

theorem sum_reduce (n B t : ℕ) (f : ℕ → ℕ) :
    (∑ j ∈ range n, f j % B * t^j) % B =
    (∑ j ∈ range n, f j * t^j) % B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, Nat.add_mod, ih, Nat.mod_mul_mod,
      ← Nat.add_mod]

theorem raw_bound (r t : ℕ) (ht : t < 4000) : raw r t < 2^576 := by
  have hf : 10^71 * raw r t / 2^426 < 2^150 * 10^71 := by
    rw [raw_div r t ht]
    calc
      reduced r t ≤ 10^71 * ∑ j ∈ range 12, t^j := by
        rw [mul_sum]
        exact sum_le_sum fun j _ =>
          Nat.mul_le_mul_right _ (Nat.mod_lt _ (by decide : 0 < (10:ℕ)^71)).le
      _ ≤ 10^71 * (12 * 4000^11) := Nat.mul_le_mul_left _ (weight_bound ht)
      _ < _ := by decide +kernel
  apply Nat.lt_of_mul_lt_mul_left (a := 10^71)
  calc
    _ < 2^150 * 10^71 * 2^426 :=
      (Nat.div_lt_iff_lt_mul (x := 10^71 * raw r t) (y := 2^150 * 10^71)
        (by decide +kernel : 0 < (2:ℕ)^426)).1 hf
    _ = _ := by decide +kernel

def middle (r t : ℕ) : ℕ := (base r t)^40 % 10^71 / 10^7

theorem raw_exact (r t : ℕ) (ht : t < 4000) :
    10^64 * (raw r t % 2^426) / 2^426 = middle r t := by
  unfold middle
  rw [poly_mod]
  have congr : reduced r t % 10^71 = poly r t % 10^71 := sum_reduce 12 _ t (coeff r)
  have a := raw_div r t ht
  have em : (10:ℕ)^7 * 10^64 = 10^71 := by decide +kernel
  rw [← em] at a
  rw [← congr, ← em]
  exact recover (B := 2^426) (D := 10^64) (E := 10^7) (F := reduced r t) (A := raw r t)
    (by decide) a rfl

theorem middle_small (r t : ℕ) : middle r t < 10^64 := by
  apply (Nat.div_lt_iff_lt_mul (by decide : 0 < (10:ℕ)^7)).2
  exact Nat.mod_lt _ (by decide : 0 < (10:ℕ)^71)

def term (r j : ℕ) : ℕ :=
  if j == 0 then up (2^426) (10^71) (coeff r j % 10^71) * table (2^576) 4000 12 j
  else mult r j * (up (2^426) (10^71) (factor j) * table (2^576) 4000 12 j)

def polynomialRow (r : ℕ) : ℕ := total 12 (term r)

theorem polynomialRow_eq (r : ℕ) :
    polynomialRow r = pack 576 4000 (raw r) := by
  unfold polynomialRow
  rw [total_eq]
  calc
    _ = ∑ j ∈ range 12, scaled r j * series (2^576) 4000 j := by
      apply sum_congr rfl
      intro j hj
      have h := table_eq (by decide +kernel : 1 < (2:ℕ)^576) 4000 12 j (mem_range.mp hj)
      unfold term scaled basis
      rw [h]
      split
      · next hz => simp only [mult, hz, if_true, mul_one]
      · ring
    _ = _ := by
      unfold series pack raw
      simp only [mul_sum, sum_mul, mul_assoc]
      rw [sum_comm]

-- Cancel the power of two in 10^64 before the packed multiplication.
def middleRow (r : ℕ) : ℕ :=
  cut 576 4000 362 214 (5^64 * cut 576 4000 0 426 (polynomialRow r))

theorem low_le (a n : ℕ) : a % 2^n ≤ 2^n :=
  (Nat.mod_lt a (Nat.two_pow_pos n)).le

theorem cancel_scale (z n : ℕ) : 10^64 * z / 2^(64+n) = 5^64 * z / 2^n := by
  rw [show (10:ℕ)^64 = 2^64 * 5^64 by decide +kernel, pow_add, mul_assoc,
    Nat.mul_div_mul_left _ _ (Nat.two_pow_pos 64)]

theorem middleRow_eq (r : ℕ) :
    middleRow r = pack 576 4000 (middle r) := by
  have le (t : ℕ) (_ : t < 4000) :
      5^64 * (raw r t % 2^426) < 2^576 :=
    lt_of_le_of_lt
      (Nat.mul_le_mul_left (5^64) (low_le (raw r t) 426))
      (by decide +kernel)
  unfold middleRow
  rw [polynomialRow_eq, cut_pack (by decide) (by decide) _ _ (raw_bound r)]
  simp only [pow_zero, Nat.div_one]
  rw [pack_mul, cut_pack (by decide) (by decide) _ _ le]
  apply pack_congr
  intro t ht
  have h : 5^64 * (raw r t % 2^426) / 2^362 = middle r t :=
    (cancel_scale (raw r t % 2^426) 362).symm.trans (raw_exact r t ht)
  rw [h, Nat.mod_eq_of_lt (lt_trans (middle_small r t) (by decide))]

-- One bit at position 576*t for each lift surviving the middle window.
def flags (r : ℕ) : ℕ :=
  (collapse 6 (marks 6 4000 (middleRow r)) >>> 4) &&& stamp 576 4000 1

theorem flags_sound (r t : ℕ) (ht : t < 4000) (hc : clean 191 ((base r t)^40)) :
    (flags r).testBit (576*t) = true := by
  have hm : clean 64 (middle r t) :=
    clean_drop (k := 7) (clean_low hc (by decide : 71 ≤ 191)) (by decide)
  have low : (stamp 576 4000 1).testBit (576*t) = true := by
    rw [stamp_eq (by decide : 0 < 576), Nat.testBit_eq_decide_div_mod_eq]
    apply decide_eq_true
    have h := pack_get 576 4000 (fun _ => 1) (fun _ _ => by decide +kernel) t ht
    rw [← Nat.mod_mod_of_dvd _ (show (2:ℕ) ∣ 2^576 from dvd_pow_self 2 (by decide)), h]
  unfold flags
  rw [Nat.testBit_and, low, Bool.and_true, Nat.testBit_shiftRight, middleRow_eq]
  apply collapse_sound
  intro j hj
  rw [show 4+576*t+9*j = 9*(2^6*t+j)+4 by ring]
  exact marks_sound 6 4000 (middle r) (fun i _ => middle_small r i) t ht hm j hj

-- If the lowest mark is bit 576*t, v XOR (v-1) is 2^(576*t+1)-1.
-- Modulo m^2, 2^18 = 1+m, so this gives 1+64*t*m. Correctness is
-- independent of the selection rule: each step checks its chosen lift,
-- toggles just that bit, and ultimately requires an empty mask.
def pick (v : ℕ) : ℕ :=
  let m := 2^18 - 1
  (v ^^^ (v-1)) % (m*m) / (64*m)

def sweep (r k : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool)
    (fun v => v == 0)
    (fun _ recFn v =>
      let u := pick v
      (v == 0) || (scan 120 ((base r u)^40 / 10^71) &&
        recFn (v ^^^ (1 <<< (576*u))))) k

theorem sweep_sound (r k v t : ℕ) (bit : v.testBit (576*t) = true)
    (cert : sweep r k v = true) : ¬ clean 191 ((base r t)^40) := by
  induction k generalizing v with
  | zero =>
    change (v == 0) = true at cert
    rw [beq_iff_eq.mp cert] at bit
    simp at bit
  | succ k ih =>
    let u := pick v
    change ((v == 0) || (scan 120 ((base r u)^40 / 10^71) &&
      sweep r k (v ^^^ (1 <<< (576*u))))) = true at cert
    rcases Bool.or_eq_true_iff.mp cert with he | he
    · rw [beq_iff_eq.mp he] at bit
      simp at bit
    obtain ⟨hit,rest⟩ := Bool.and_eq_true_iff.mp he
    by_cases h : u = t
    · rw [h] at hit
      obtain ⟨i,hi,hz⟩ := scan_sound hit
      intro hc
      exact (clean_drop (k := 71) (h := 120) hc (by decide)) i hi hz
    · apply ih _ _ rest
      rw [Nat.testBit_xor, bit, Nat.one_shiftLeft, Nat.testBit_two_pow_of_ne (by omega)]
      rfl

def row (r : ℕ) : Bool :=
  (r % 5 == 0) || (scan 7 ((2*r)^40) || sweep r 64 (flags r))

theorem row_sound (r t : ℕ) (ht : t < 4000) (h5 : r % 5 ≠ 0)
    (cert : row r = true) : ¬ clean 191 ((base r t)^40) := by
  intro hc
  unfold row at cert
  rcases Bool.or_eq_true_iff.mp cert with h | h
  · exact h5 (beq_iff_eq.mp h)
  rcases Bool.or_eq_true_iff.mp h with h | h
  · obtain ⟨i,hi,hz⟩ := scan_sound h
    exact hc i (by omega) ((congruent_digit (base_low r t) hi).trans hz)
  · exact sweep_sound r 64 (flags r) t (flags_sound r t ht hc) h hc

def rows (lo n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i old => old && row (lo+i)) n

theorem rows_sound (lo n i : ℕ) (hi : i < n) (h : rows lo n = true) :
    row (lo+i) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (rows lo n && row (lo+n)) = true at h
    obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
    by_cases hin : i = n
    · rwa [hin]
    · exact ih (by omega) h0

def page (p : ℕ) : Bool := rows (100*p) 100

def Span (l h : ℕ) : Prop := ∀ p : ℕ, l ≤ p → p < h → page p = true

theorem leaf (n : ℕ) (h : page n = true) : Span n (n+1) := by
  intro p hl hu
  rwa [show p = n by omega]

theorem glue {l m h : ℕ} (a : Span l m) (b : Span m h) : Span l h := by
  intro p hl hu
  by_cases hp : p < m
  · exact a p hl hp
  · exact b p (le_of_not_gt hp) hu

theorem finite_range (pages : Span 0 1250) (b : ℕ) (hb : b < 10^9)
    (h2 : b % 2 = 0) (h5 : b % 5 ≠ 0) : ¬ clean 191 (b^40) := by
  let r := b / 2 % 125000
  let t := b / 2 / 125000
  have hr : r < 125000 := Nat.mod_lt _ (by decide)
  have ht : t < 4000 := by unfold t; omega
  have decomp : b = base r t := by unfold base r t; omega
  have h5r : r % 5 ≠ 0 := by rw [decomp] at h5; unfold base at h5; omega
  have pageOk := pages (r / 100) (Nat.zero_le _) (by omega)
  have cert := rows_sound (100*(r/100)) 100 (r%100) (Nat.mod_lt _ (by decide)) pageOk
  rw [Nat.div_add_mod] at cert
  rw [decomp]
  exact row_sound r t ht h5r cert

theorem finish (pages : Span 0 1250) :
    OMA.R_OeisA103662_conjecture_variants_a_40_R1_H2_R2_H2_R1.H1 := by
  intro j e w hj hj' q d b s h2 h5 _hpure _hocc htail
  have hu := prefix_upper e w
  change b < 10^(j+1) at hu
  have hb : b < 10^9 := hu.trans_le
    (Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) (by omega))
  have hd : 195 ≤ d := by unfold d; omega
  have hs : b^40 ≡ s^40 [MOD 10^8] := suffix_congruence h2
  by_contra hn
  apply finite_range pages b hb h2 h5
  intro i hi hz
  by_cases h : i < 8
  · exact htail i h ((congruent_digit hs h).symm.trans hz)
  · exact hn ⟨i, by omega, by omega, hz⟩

-- The stronger finite result concerns actual decimal digits. A positive
-- quotient prevents a leading zero beyond the numeral from counting.
def realScan (h x : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ more v => ((0 < v) && (v % 10 == 0)) || more (v / 10)) h x

theorem realScan_sound (h x : ℕ) (a : realScan h x = true) :
    ∃ i < h, 0 < x / 10^i ∧ x / 10^i % 10 = 0 := by
  induction h generalizing x with
  | zero => cases a
  | succ h ih =>
    change (((0 < x) && (x % 10 == 0)) || realScan h (x/10)) = true at a
    rcases Bool.or_eq_true_iff.mp a with ha | ha
    · refine ⟨0, by omega, ?_⟩
      simpa using ha
    · obtain ⟨i,hi,hpos,hz⟩ := ih _ ha
      refine ⟨i+1, by omega, ?_⟩
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      exact ⟨hpos,hz⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tiny : ∀ a : Fin 1000, 1 < a.val → realScan 191 (a.val^40) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem other : ∀ a b : Fin 100, let r := 100*a.val+b.val
    (r % 2 ≠ 0 ∨ r % 5 = 0) → scan 4 (r^40) = true := by
  decide +kernel

theorem actual_zero (pages : Span 0 1250) (b : ℕ) (hb : 1 < b) (hu : b ≤ 10^9) :
    ∃ i < 191, 0 < b^40 / 10^i ∧ b^40 / 10^i % 10 = 0 := by
  by_cases hs : b < 1000
  · exact realScan_sound _ _ (tiny ⟨b,hs⟩ hb)
  have pos (i : ℕ) (hi : i < 117) : 0 < b^40 / 10^i := by
    apply Nat.div_pos _ (by positivity)
    exact (Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) (show i ≤ 120 by omega)).trans
      (Nat.pow_le_pow_left (show 1000 ≤ b by omega) 40)
  by_cases he : b % 2 ≠ 0 ∨ b % 5 = 0
  · let r := b % 10000
    have hr : r < 10000 := Nat.mod_lt _ (by decide)
    have ho := other ⟨r/100, by omega⟩ ⟨r%100, by omega⟩
    dsimp only at ho
    rw [Nat.div_add_mod] at ho
    obtain ⟨i,hi,hz⟩ := scan_sound (ho (by unfold r; omega))
    have hc : r^40 ≡ b^40 [MOD 10^4] := (Nat.mod_modEq b 10000).pow 40
    exact ⟨i, by omega, pos i (by omega), (congruent_digit hc hi).symm.trans hz⟩
  have h2 : b % 2 = 0 := by omega
  have h5 : b % 5 ≠ 0 := by omega
  by_cases hm : b < 100000
  · obtain ⟨i,hi,hz⟩ := small_tail_zero hm h2 h5
    exact ⟨i, by omega, pos i hi, hz⟩
  by_contra hn
  apply finite_range pages b (by omega) h2 h5
  intro i hi hz
  apply hn
  refine ⟨i,hi, Nat.div_pos ?_ (by positivity), hz⟩
  exact (Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) (show i ≤ 200 by omega)).trans
    (Nat.pow_le_pow_left (show 100000 ≤ b by omega) 40)

theorem attained : clean 190 (603893012^40) ∧
    0 < 603893012^40 / 10^190 ∧ 603893012^40 / 10^190 % 10 = 0 := by
  have h : scan 190 (603893012^40) = false := by decide +kernel
  refine ⟨?_, by decide +kernel⟩
  intro i hi hz
  have a : scan 190 (603893012^40) = true :=
    (tail_scan_correct _ _).mpr ⟨i,hi,hz⟩
  rw [h] at a
  cases a

-- Each local page proof gets a separate kernel check. Grouping them here
-- limits the number of top-level theorems waiting on other proof tasks.
-- Begin generated page proofs (pages.py).

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part0 : Span 0 625 := by
  -- Half-base residues 0 through 2499.
  have g0 : Span 0 25 := by
    have p0 : page 0 = true := by decide +kernel
    have p1 : page 1 = true := by decide +kernel
    have p2 : page 2 = true := by decide +kernel
    have p3 : page 3 = true := by decide +kernel
    have p4 : page 4 = true := by decide +kernel
    have p5 : page 5 = true := by decide +kernel
    have p6 : page 6 = true := by decide +kernel
    have p7 : page 7 = true := by decide +kernel
    have p8 : page 8 = true := by decide +kernel
    have p9 : page 9 = true := by decide +kernel
    have p10 : page 10 = true := by decide +kernel
    have p11 : page 11 = true := by decide +kernel
    have p12 : page 12 = true := by decide +kernel
    have p13 : page 13 = true := by decide +kernel
    have p14 : page 14 = true := by decide +kernel
    have p15 : page 15 = true := by decide +kernel
    have p16 : page 16 = true := by decide +kernel
    have p17 : page 17 = true := by decide +kernel
    have p18 : page 18 = true := by decide +kernel
    have p19 : page 19 = true := by decide +kernel
    have p20 : page 20 = true := by decide +kernel
    have p21 : page 21 = true := by decide +kernel
    have p22 : page 22 = true := by decide +kernel
    have p23 : page 23 = true := by decide +kernel
    have p24 : page 24 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 0 p0) (glue (leaf 1 p1) (leaf 2 p2))) (glue (leaf 3 p3) (glue (leaf 4 p4) (leaf 5 p5)))) (glue (glue (leaf 6 p6) (glue (leaf 7 p7) (leaf 8 p8))) (glue (leaf 9 p9) (glue (leaf 10 p10) (leaf 11 p11))))) (glue (glue (glue (leaf 12 p12) (glue (leaf 13 p13) (leaf 14 p14))) (glue (leaf 15 p15) (glue (leaf 16 p16) (leaf 17 p17)))) (glue (glue (leaf 18 p18) (glue (leaf 19 p19) (leaf 20 p20))) (glue (glue (leaf 21 p21) (leaf 22 p22)) (glue (leaf 23 p23) (leaf 24 p24))))))
  -- Half-base residues 2500 through 4999.
  have g25 : Span 25 50 := by
    have p25 : page 25 = true := by decide +kernel
    have p26 : page 26 = true := by decide +kernel
    have p27 : page 27 = true := by decide +kernel
    have p28 : page 28 = true := by decide +kernel
    have p29 : page 29 = true := by decide +kernel
    have p30 : page 30 = true := by decide +kernel
    have p31 : page 31 = true := by decide +kernel
    have p32 : page 32 = true := by decide +kernel
    have p33 : page 33 = true := by decide +kernel
    have p34 : page 34 = true := by decide +kernel
    have p35 : page 35 = true := by decide +kernel
    have p36 : page 36 = true := by decide +kernel
    have p37 : page 37 = true := by decide +kernel
    have p38 : page 38 = true := by decide +kernel
    have p39 : page 39 = true := by decide +kernel
    have p40 : page 40 = true := by decide +kernel
    have p41 : page 41 = true := by decide +kernel
    have p42 : page 42 = true := by decide +kernel
    have p43 : page 43 = true := by decide +kernel
    have p44 : page 44 = true := by decide +kernel
    have p45 : page 45 = true := by decide +kernel
    have p46 : page 46 = true := by decide +kernel
    have p47 : page 47 = true := by decide +kernel
    have p48 : page 48 = true := by decide +kernel
    have p49 : page 49 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 25 p25) (glue (leaf 26 p26) (leaf 27 p27))) (glue (leaf 28 p28) (glue (leaf 29 p29) (leaf 30 p30)))) (glue (glue (leaf 31 p31) (glue (leaf 32 p32) (leaf 33 p33))) (glue (leaf 34 p34) (glue (leaf 35 p35) (leaf 36 p36))))) (glue (glue (glue (leaf 37 p37) (glue (leaf 38 p38) (leaf 39 p39))) (glue (leaf 40 p40) (glue (leaf 41 p41) (leaf 42 p42)))) (glue (glue (leaf 43 p43) (glue (leaf 44 p44) (leaf 45 p45))) (glue (glue (leaf 46 p46) (leaf 47 p47)) (glue (leaf 48 p48) (leaf 49 p49))))))
  -- Half-base residues 5000 through 7499.
  have g50 : Span 50 75 := by
    have p50 : page 50 = true := by decide +kernel
    have p51 : page 51 = true := by decide +kernel
    have p52 : page 52 = true := by decide +kernel
    have p53 : page 53 = true := by decide +kernel
    have p54 : page 54 = true := by decide +kernel
    have p55 : page 55 = true := by decide +kernel
    have p56 : page 56 = true := by decide +kernel
    have p57 : page 57 = true := by decide +kernel
    have p58 : page 58 = true := by decide +kernel
    have p59 : page 59 = true := by decide +kernel
    have p60 : page 60 = true := by decide +kernel
    have p61 : page 61 = true := by decide +kernel
    have p62 : page 62 = true := by decide +kernel
    have p63 : page 63 = true := by decide +kernel
    have p64 : page 64 = true := by decide +kernel
    have p65 : page 65 = true := by decide +kernel
    have p66 : page 66 = true := by decide +kernel
    have p67 : page 67 = true := by decide +kernel
    have p68 : page 68 = true := by decide +kernel
    have p69 : page 69 = true := by decide +kernel
    have p70 : page 70 = true := by decide +kernel
    have p71 : page 71 = true := by decide +kernel
    have p72 : page 72 = true := by decide +kernel
    have p73 : page 73 = true := by decide +kernel
    have p74 : page 74 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 50 p50) (glue (leaf 51 p51) (leaf 52 p52))) (glue (leaf 53 p53) (glue (leaf 54 p54) (leaf 55 p55)))) (glue (glue (leaf 56 p56) (glue (leaf 57 p57) (leaf 58 p58))) (glue (leaf 59 p59) (glue (leaf 60 p60) (leaf 61 p61))))) (glue (glue (glue (leaf 62 p62) (glue (leaf 63 p63) (leaf 64 p64))) (glue (leaf 65 p65) (glue (leaf 66 p66) (leaf 67 p67)))) (glue (glue (leaf 68 p68) (glue (leaf 69 p69) (leaf 70 p70))) (glue (glue (leaf 71 p71) (leaf 72 p72)) (glue (leaf 73 p73) (leaf 74 p74))))))
  -- Half-base residues 7500 through 9999.
  have g75 : Span 75 100 := by
    have p75 : page 75 = true := by decide +kernel
    have p76 : page 76 = true := by decide +kernel
    have p77 : page 77 = true := by decide +kernel
    have p78 : page 78 = true := by decide +kernel
    have p79 : page 79 = true := by decide +kernel
    have p80 : page 80 = true := by decide +kernel
    have p81 : page 81 = true := by decide +kernel
    have p82 : page 82 = true := by decide +kernel
    have p83 : page 83 = true := by decide +kernel
    have p84 : page 84 = true := by decide +kernel
    have p85 : page 85 = true := by decide +kernel
    have p86 : page 86 = true := by decide +kernel
    have p87 : page 87 = true := by decide +kernel
    have p88 : page 88 = true := by decide +kernel
    have p89 : page 89 = true := by decide +kernel
    have p90 : page 90 = true := by decide +kernel
    have p91 : page 91 = true := by decide +kernel
    have p92 : page 92 = true := by decide +kernel
    have p93 : page 93 = true := by decide +kernel
    have p94 : page 94 = true := by decide +kernel
    have p95 : page 95 = true := by decide +kernel
    have p96 : page 96 = true := by decide +kernel
    have p97 : page 97 = true := by decide +kernel
    have p98 : page 98 = true := by decide +kernel
    have p99 : page 99 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 75 p75) (glue (leaf 76 p76) (leaf 77 p77))) (glue (leaf 78 p78) (glue (leaf 79 p79) (leaf 80 p80)))) (glue (glue (leaf 81 p81) (glue (leaf 82 p82) (leaf 83 p83))) (glue (leaf 84 p84) (glue (leaf 85 p85) (leaf 86 p86))))) (glue (glue (glue (leaf 87 p87) (glue (leaf 88 p88) (leaf 89 p89))) (glue (leaf 90 p90) (glue (leaf 91 p91) (leaf 92 p92)))) (glue (glue (leaf 93 p93) (glue (leaf 94 p94) (leaf 95 p95))) (glue (glue (leaf 96 p96) (leaf 97 p97)) (glue (leaf 98 p98) (leaf 99 p99))))))
  -- Half-base residues 10000 through 12499.
  have g100 : Span 100 125 := by
    have p100 : page 100 = true := by decide +kernel
    have p101 : page 101 = true := by decide +kernel
    have p102 : page 102 = true := by decide +kernel
    have p103 : page 103 = true := by decide +kernel
    have p104 : page 104 = true := by decide +kernel
    have p105 : page 105 = true := by decide +kernel
    have p106 : page 106 = true := by decide +kernel
    have p107 : page 107 = true := by decide +kernel
    have p108 : page 108 = true := by decide +kernel
    have p109 : page 109 = true := by decide +kernel
    have p110 : page 110 = true := by decide +kernel
    have p111 : page 111 = true := by decide +kernel
    have p112 : page 112 = true := by decide +kernel
    have p113 : page 113 = true := by decide +kernel
    have p114 : page 114 = true := by decide +kernel
    have p115 : page 115 = true := by decide +kernel
    have p116 : page 116 = true := by decide +kernel
    have p117 : page 117 = true := by decide +kernel
    have p118 : page 118 = true := by decide +kernel
    have p119 : page 119 = true := by decide +kernel
    have p120 : page 120 = true := by decide +kernel
    have p121 : page 121 = true := by decide +kernel
    have p122 : page 122 = true := by decide +kernel
    have p123 : page 123 = true := by decide +kernel
    have p124 : page 124 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 100 p100) (glue (leaf 101 p101) (leaf 102 p102))) (glue (leaf 103 p103) (glue (leaf 104 p104) (leaf 105 p105)))) (glue (glue (leaf 106 p106) (glue (leaf 107 p107) (leaf 108 p108))) (glue (leaf 109 p109) (glue (leaf 110 p110) (leaf 111 p111))))) (glue (glue (glue (leaf 112 p112) (glue (leaf 113 p113) (leaf 114 p114))) (glue (leaf 115 p115) (glue (leaf 116 p116) (leaf 117 p117)))) (glue (glue (leaf 118 p118) (glue (leaf 119 p119) (leaf 120 p120))) (glue (glue (leaf 121 p121) (leaf 122 p122)) (glue (leaf 123 p123) (leaf 124 p124))))))
  -- Half-base residues 12500 through 14999.
  have g125 : Span 125 150 := by
    have p125 : page 125 = true := by decide +kernel
    have p126 : page 126 = true := by decide +kernel
    have p127 : page 127 = true := by decide +kernel
    have p128 : page 128 = true := by decide +kernel
    have p129 : page 129 = true := by decide +kernel
    have p130 : page 130 = true := by decide +kernel
    have p131 : page 131 = true := by decide +kernel
    have p132 : page 132 = true := by decide +kernel
    have p133 : page 133 = true := by decide +kernel
    have p134 : page 134 = true := by decide +kernel
    have p135 : page 135 = true := by decide +kernel
    have p136 : page 136 = true := by decide +kernel
    have p137 : page 137 = true := by decide +kernel
    have p138 : page 138 = true := by decide +kernel
    have p139 : page 139 = true := by decide +kernel
    have p140 : page 140 = true := by decide +kernel
    have p141 : page 141 = true := by decide +kernel
    have p142 : page 142 = true := by decide +kernel
    have p143 : page 143 = true := by decide +kernel
    have p144 : page 144 = true := by decide +kernel
    have p145 : page 145 = true := by decide +kernel
    have p146 : page 146 = true := by decide +kernel
    have p147 : page 147 = true := by decide +kernel
    have p148 : page 148 = true := by decide +kernel
    have p149 : page 149 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 125 p125) (glue (leaf 126 p126) (leaf 127 p127))) (glue (leaf 128 p128) (glue (leaf 129 p129) (leaf 130 p130)))) (glue (glue (leaf 131 p131) (glue (leaf 132 p132) (leaf 133 p133))) (glue (leaf 134 p134) (glue (leaf 135 p135) (leaf 136 p136))))) (glue (glue (glue (leaf 137 p137) (glue (leaf 138 p138) (leaf 139 p139))) (glue (leaf 140 p140) (glue (leaf 141 p141) (leaf 142 p142)))) (glue (glue (leaf 143 p143) (glue (leaf 144 p144) (leaf 145 p145))) (glue (glue (leaf 146 p146) (leaf 147 p147)) (glue (leaf 148 p148) (leaf 149 p149))))))
  -- Half-base residues 15000 through 17499.
  have g150 : Span 150 175 := by
    have p150 : page 150 = true := by decide +kernel
    have p151 : page 151 = true := by decide +kernel
    have p152 : page 152 = true := by decide +kernel
    have p153 : page 153 = true := by decide +kernel
    have p154 : page 154 = true := by decide +kernel
    have p155 : page 155 = true := by decide +kernel
    have p156 : page 156 = true := by decide +kernel
    have p157 : page 157 = true := by decide +kernel
    have p158 : page 158 = true := by decide +kernel
    have p159 : page 159 = true := by decide +kernel
    have p160 : page 160 = true := by decide +kernel
    have p161 : page 161 = true := by decide +kernel
    have p162 : page 162 = true := by decide +kernel
    have p163 : page 163 = true := by decide +kernel
    have p164 : page 164 = true := by decide +kernel
    have p165 : page 165 = true := by decide +kernel
    have p166 : page 166 = true := by decide +kernel
    have p167 : page 167 = true := by decide +kernel
    have p168 : page 168 = true := by decide +kernel
    have p169 : page 169 = true := by decide +kernel
    have p170 : page 170 = true := by decide +kernel
    have p171 : page 171 = true := by decide +kernel
    have p172 : page 172 = true := by decide +kernel
    have p173 : page 173 = true := by decide +kernel
    have p174 : page 174 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 150 p150) (glue (leaf 151 p151) (leaf 152 p152))) (glue (leaf 153 p153) (glue (leaf 154 p154) (leaf 155 p155)))) (glue (glue (leaf 156 p156) (glue (leaf 157 p157) (leaf 158 p158))) (glue (leaf 159 p159) (glue (leaf 160 p160) (leaf 161 p161))))) (glue (glue (glue (leaf 162 p162) (glue (leaf 163 p163) (leaf 164 p164))) (glue (leaf 165 p165) (glue (leaf 166 p166) (leaf 167 p167)))) (glue (glue (leaf 168 p168) (glue (leaf 169 p169) (leaf 170 p170))) (glue (glue (leaf 171 p171) (leaf 172 p172)) (glue (leaf 173 p173) (leaf 174 p174))))))
  -- Half-base residues 17500 through 19999.
  have g175 : Span 175 200 := by
    have p175 : page 175 = true := by decide +kernel
    have p176 : page 176 = true := by decide +kernel
    have p177 : page 177 = true := by decide +kernel
    have p178 : page 178 = true := by decide +kernel
    have p179 : page 179 = true := by decide +kernel
    have p180 : page 180 = true := by decide +kernel
    have p181 : page 181 = true := by decide +kernel
    have p182 : page 182 = true := by decide +kernel
    have p183 : page 183 = true := by decide +kernel
    have p184 : page 184 = true := by decide +kernel
    have p185 : page 185 = true := by decide +kernel
    have p186 : page 186 = true := by decide +kernel
    have p187 : page 187 = true := by decide +kernel
    have p188 : page 188 = true := by decide +kernel
    have p189 : page 189 = true := by decide +kernel
    have p190 : page 190 = true := by decide +kernel
    have p191 : page 191 = true := by decide +kernel
    have p192 : page 192 = true := by decide +kernel
    have p193 : page 193 = true := by decide +kernel
    have p194 : page 194 = true := by decide +kernel
    have p195 : page 195 = true := by decide +kernel
    have p196 : page 196 = true := by decide +kernel
    have p197 : page 197 = true := by decide +kernel
    have p198 : page 198 = true := by decide +kernel
    have p199 : page 199 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 175 p175) (glue (leaf 176 p176) (leaf 177 p177))) (glue (leaf 178 p178) (glue (leaf 179 p179) (leaf 180 p180)))) (glue (glue (leaf 181 p181) (glue (leaf 182 p182) (leaf 183 p183))) (glue (leaf 184 p184) (glue (leaf 185 p185) (leaf 186 p186))))) (glue (glue (glue (leaf 187 p187) (glue (leaf 188 p188) (leaf 189 p189))) (glue (leaf 190 p190) (glue (leaf 191 p191) (leaf 192 p192)))) (glue (glue (leaf 193 p193) (glue (leaf 194 p194) (leaf 195 p195))) (glue (glue (leaf 196 p196) (leaf 197 p197)) (glue (leaf 198 p198) (leaf 199 p199))))))
  -- Half-base residues 20000 through 22499.
  have g200 : Span 200 225 := by
    have p200 : page 200 = true := by decide +kernel
    have p201 : page 201 = true := by decide +kernel
    have p202 : page 202 = true := by decide +kernel
    have p203 : page 203 = true := by decide +kernel
    have p204 : page 204 = true := by decide +kernel
    have p205 : page 205 = true := by decide +kernel
    have p206 : page 206 = true := by decide +kernel
    have p207 : page 207 = true := by decide +kernel
    have p208 : page 208 = true := by decide +kernel
    have p209 : page 209 = true := by decide +kernel
    have p210 : page 210 = true := by decide +kernel
    have p211 : page 211 = true := by decide +kernel
    have p212 : page 212 = true := by decide +kernel
    have p213 : page 213 = true := by decide +kernel
    have p214 : page 214 = true := by decide +kernel
    have p215 : page 215 = true := by decide +kernel
    have p216 : page 216 = true := by decide +kernel
    have p217 : page 217 = true := by decide +kernel
    have p218 : page 218 = true := by decide +kernel
    have p219 : page 219 = true := by decide +kernel
    have p220 : page 220 = true := by decide +kernel
    have p221 : page 221 = true := by decide +kernel
    have p222 : page 222 = true := by decide +kernel
    have p223 : page 223 = true := by decide +kernel
    have p224 : page 224 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 200 p200) (glue (leaf 201 p201) (leaf 202 p202))) (glue (leaf 203 p203) (glue (leaf 204 p204) (leaf 205 p205)))) (glue (glue (leaf 206 p206) (glue (leaf 207 p207) (leaf 208 p208))) (glue (leaf 209 p209) (glue (leaf 210 p210) (leaf 211 p211))))) (glue (glue (glue (leaf 212 p212) (glue (leaf 213 p213) (leaf 214 p214))) (glue (leaf 215 p215) (glue (leaf 216 p216) (leaf 217 p217)))) (glue (glue (leaf 218 p218) (glue (leaf 219 p219) (leaf 220 p220))) (glue (glue (leaf 221 p221) (leaf 222 p222)) (glue (leaf 223 p223) (leaf 224 p224))))))
  -- Half-base residues 22500 through 24999.
  have g225 : Span 225 250 := by
    have p225 : page 225 = true := by decide +kernel
    have p226 : page 226 = true := by decide +kernel
    have p227 : page 227 = true := by decide +kernel
    have p228 : page 228 = true := by decide +kernel
    have p229 : page 229 = true := by decide +kernel
    have p230 : page 230 = true := by decide +kernel
    have p231 : page 231 = true := by decide +kernel
    have p232 : page 232 = true := by decide +kernel
    have p233 : page 233 = true := by decide +kernel
    have p234 : page 234 = true := by decide +kernel
    have p235 : page 235 = true := by decide +kernel
    have p236 : page 236 = true := by decide +kernel
    have p237 : page 237 = true := by decide +kernel
    have p238 : page 238 = true := by decide +kernel
    have p239 : page 239 = true := by decide +kernel
    have p240 : page 240 = true := by decide +kernel
    have p241 : page 241 = true := by decide +kernel
    have p242 : page 242 = true := by decide +kernel
    have p243 : page 243 = true := by decide +kernel
    have p244 : page 244 = true := by decide +kernel
    have p245 : page 245 = true := by decide +kernel
    have p246 : page 246 = true := by decide +kernel
    have p247 : page 247 = true := by decide +kernel
    have p248 : page 248 = true := by decide +kernel
    have p249 : page 249 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 225 p225) (glue (leaf 226 p226) (leaf 227 p227))) (glue (leaf 228 p228) (glue (leaf 229 p229) (leaf 230 p230)))) (glue (glue (leaf 231 p231) (glue (leaf 232 p232) (leaf 233 p233))) (glue (leaf 234 p234) (glue (leaf 235 p235) (leaf 236 p236))))) (glue (glue (glue (leaf 237 p237) (glue (leaf 238 p238) (leaf 239 p239))) (glue (leaf 240 p240) (glue (leaf 241 p241) (leaf 242 p242)))) (glue (glue (leaf 243 p243) (glue (leaf 244 p244) (leaf 245 p245))) (glue (glue (leaf 246 p246) (leaf 247 p247)) (glue (leaf 248 p248) (leaf 249 p249))))))
  -- Half-base residues 25000 through 27499.
  have g250 : Span 250 275 := by
    have p250 : page 250 = true := by decide +kernel
    have p251 : page 251 = true := by decide +kernel
    have p252 : page 252 = true := by decide +kernel
    have p253 : page 253 = true := by decide +kernel
    have p254 : page 254 = true := by decide +kernel
    have p255 : page 255 = true := by decide +kernel
    have p256 : page 256 = true := by decide +kernel
    have p257 : page 257 = true := by decide +kernel
    have p258 : page 258 = true := by decide +kernel
    have p259 : page 259 = true := by decide +kernel
    have p260 : page 260 = true := by decide +kernel
    have p261 : page 261 = true := by decide +kernel
    have p262 : page 262 = true := by decide +kernel
    have p263 : page 263 = true := by decide +kernel
    have p264 : page 264 = true := by decide +kernel
    have p265 : page 265 = true := by decide +kernel
    have p266 : page 266 = true := by decide +kernel
    have p267 : page 267 = true := by decide +kernel
    have p268 : page 268 = true := by decide +kernel
    have p269 : page 269 = true := by decide +kernel
    have p270 : page 270 = true := by decide +kernel
    have p271 : page 271 = true := by decide +kernel
    have p272 : page 272 = true := by decide +kernel
    have p273 : page 273 = true := by decide +kernel
    have p274 : page 274 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 250 p250) (glue (leaf 251 p251) (leaf 252 p252))) (glue (leaf 253 p253) (glue (leaf 254 p254) (leaf 255 p255)))) (glue (glue (leaf 256 p256) (glue (leaf 257 p257) (leaf 258 p258))) (glue (leaf 259 p259) (glue (leaf 260 p260) (leaf 261 p261))))) (glue (glue (glue (leaf 262 p262) (glue (leaf 263 p263) (leaf 264 p264))) (glue (leaf 265 p265) (glue (leaf 266 p266) (leaf 267 p267)))) (glue (glue (leaf 268 p268) (glue (leaf 269 p269) (leaf 270 p270))) (glue (glue (leaf 271 p271) (leaf 272 p272)) (glue (leaf 273 p273) (leaf 274 p274))))))
  -- Half-base residues 27500 through 29999.
  have g275 : Span 275 300 := by
    have p275 : page 275 = true := by decide +kernel
    have p276 : page 276 = true := by decide +kernel
    have p277 : page 277 = true := by decide +kernel
    have p278 : page 278 = true := by decide +kernel
    have p279 : page 279 = true := by decide +kernel
    have p280 : page 280 = true := by decide +kernel
    have p281 : page 281 = true := by decide +kernel
    have p282 : page 282 = true := by decide +kernel
    have p283 : page 283 = true := by decide +kernel
    have p284 : page 284 = true := by decide +kernel
    have p285 : page 285 = true := by decide +kernel
    have p286 : page 286 = true := by decide +kernel
    have p287 : page 287 = true := by decide +kernel
    have p288 : page 288 = true := by decide +kernel
    have p289 : page 289 = true := by decide +kernel
    have p290 : page 290 = true := by decide +kernel
    have p291 : page 291 = true := by decide +kernel
    have p292 : page 292 = true := by decide +kernel
    have p293 : page 293 = true := by decide +kernel
    have p294 : page 294 = true := by decide +kernel
    have p295 : page 295 = true := by decide +kernel
    have p296 : page 296 = true := by decide +kernel
    have p297 : page 297 = true := by decide +kernel
    have p298 : page 298 = true := by decide +kernel
    have p299 : page 299 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 275 p275) (glue (leaf 276 p276) (leaf 277 p277))) (glue (leaf 278 p278) (glue (leaf 279 p279) (leaf 280 p280)))) (glue (glue (leaf 281 p281) (glue (leaf 282 p282) (leaf 283 p283))) (glue (leaf 284 p284) (glue (leaf 285 p285) (leaf 286 p286))))) (glue (glue (glue (leaf 287 p287) (glue (leaf 288 p288) (leaf 289 p289))) (glue (leaf 290 p290) (glue (leaf 291 p291) (leaf 292 p292)))) (glue (glue (leaf 293 p293) (glue (leaf 294 p294) (leaf 295 p295))) (glue (glue (leaf 296 p296) (leaf 297 p297)) (glue (leaf 298 p298) (leaf 299 p299))))))
  -- Half-base residues 30000 through 32499.
  have g300 : Span 300 325 := by
    have p300 : page 300 = true := by decide +kernel
    have p301 : page 301 = true := by decide +kernel
    have p302 : page 302 = true := by decide +kernel
    have p303 : page 303 = true := by decide +kernel
    have p304 : page 304 = true := by decide +kernel
    have p305 : page 305 = true := by decide +kernel
    have p306 : page 306 = true := by decide +kernel
    have p307 : page 307 = true := by decide +kernel
    have p308 : page 308 = true := by decide +kernel
    have p309 : page 309 = true := by decide +kernel
    have p310 : page 310 = true := by decide +kernel
    have p311 : page 311 = true := by decide +kernel
    have p312 : page 312 = true := by decide +kernel
    have p313 : page 313 = true := by decide +kernel
    have p314 : page 314 = true := by decide +kernel
    have p315 : page 315 = true := by decide +kernel
    have p316 : page 316 = true := by decide +kernel
    have p317 : page 317 = true := by decide +kernel
    have p318 : page 318 = true := by decide +kernel
    have p319 : page 319 = true := by decide +kernel
    have p320 : page 320 = true := by decide +kernel
    have p321 : page 321 = true := by decide +kernel
    have p322 : page 322 = true := by decide +kernel
    have p323 : page 323 = true := by decide +kernel
    have p324 : page 324 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 300 p300) (glue (leaf 301 p301) (leaf 302 p302))) (glue (leaf 303 p303) (glue (leaf 304 p304) (leaf 305 p305)))) (glue (glue (leaf 306 p306) (glue (leaf 307 p307) (leaf 308 p308))) (glue (leaf 309 p309) (glue (leaf 310 p310) (leaf 311 p311))))) (glue (glue (glue (leaf 312 p312) (glue (leaf 313 p313) (leaf 314 p314))) (glue (leaf 315 p315) (glue (leaf 316 p316) (leaf 317 p317)))) (glue (glue (leaf 318 p318) (glue (leaf 319 p319) (leaf 320 p320))) (glue (glue (leaf 321 p321) (leaf 322 p322)) (glue (leaf 323 p323) (leaf 324 p324))))))
  -- Half-base residues 32500 through 34999.
  have g325 : Span 325 350 := by
    have p325 : page 325 = true := by decide +kernel
    have p326 : page 326 = true := by decide +kernel
    have p327 : page 327 = true := by decide +kernel
    have p328 : page 328 = true := by decide +kernel
    have p329 : page 329 = true := by decide +kernel
    have p330 : page 330 = true := by decide +kernel
    have p331 : page 331 = true := by decide +kernel
    have p332 : page 332 = true := by decide +kernel
    have p333 : page 333 = true := by decide +kernel
    have p334 : page 334 = true := by decide +kernel
    have p335 : page 335 = true := by decide +kernel
    have p336 : page 336 = true := by decide +kernel
    have p337 : page 337 = true := by decide +kernel
    have p338 : page 338 = true := by decide +kernel
    have p339 : page 339 = true := by decide +kernel
    have p340 : page 340 = true := by decide +kernel
    have p341 : page 341 = true := by decide +kernel
    have p342 : page 342 = true := by decide +kernel
    have p343 : page 343 = true := by decide +kernel
    have p344 : page 344 = true := by decide +kernel
    have p345 : page 345 = true := by decide +kernel
    have p346 : page 346 = true := by decide +kernel
    have p347 : page 347 = true := by decide +kernel
    have p348 : page 348 = true := by decide +kernel
    have p349 : page 349 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 325 p325) (glue (leaf 326 p326) (leaf 327 p327))) (glue (leaf 328 p328) (glue (leaf 329 p329) (leaf 330 p330)))) (glue (glue (leaf 331 p331) (glue (leaf 332 p332) (leaf 333 p333))) (glue (leaf 334 p334) (glue (leaf 335 p335) (leaf 336 p336))))) (glue (glue (glue (leaf 337 p337) (glue (leaf 338 p338) (leaf 339 p339))) (glue (leaf 340 p340) (glue (leaf 341 p341) (leaf 342 p342)))) (glue (glue (leaf 343 p343) (glue (leaf 344 p344) (leaf 345 p345))) (glue (glue (leaf 346 p346) (leaf 347 p347)) (glue (leaf 348 p348) (leaf 349 p349))))))
  -- Half-base residues 35000 through 37499.
  have g350 : Span 350 375 := by
    have p350 : page 350 = true := by decide +kernel
    have p351 : page 351 = true := by decide +kernel
    have p352 : page 352 = true := by decide +kernel
    have p353 : page 353 = true := by decide +kernel
    have p354 : page 354 = true := by decide +kernel
    have p355 : page 355 = true := by decide +kernel
    have p356 : page 356 = true := by decide +kernel
    have p357 : page 357 = true := by decide +kernel
    have p358 : page 358 = true := by decide +kernel
    have p359 : page 359 = true := by decide +kernel
    have p360 : page 360 = true := by decide +kernel
    have p361 : page 361 = true := by decide +kernel
    have p362 : page 362 = true := by decide +kernel
    have p363 : page 363 = true := by decide +kernel
    have p364 : page 364 = true := by decide +kernel
    have p365 : page 365 = true := by decide +kernel
    have p366 : page 366 = true := by decide +kernel
    have p367 : page 367 = true := by decide +kernel
    have p368 : page 368 = true := by decide +kernel
    have p369 : page 369 = true := by decide +kernel
    have p370 : page 370 = true := by decide +kernel
    have p371 : page 371 = true := by decide +kernel
    have p372 : page 372 = true := by decide +kernel
    have p373 : page 373 = true := by decide +kernel
    have p374 : page 374 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 350 p350) (glue (leaf 351 p351) (leaf 352 p352))) (glue (leaf 353 p353) (glue (leaf 354 p354) (leaf 355 p355)))) (glue (glue (leaf 356 p356) (glue (leaf 357 p357) (leaf 358 p358))) (glue (leaf 359 p359) (glue (leaf 360 p360) (leaf 361 p361))))) (glue (glue (glue (leaf 362 p362) (glue (leaf 363 p363) (leaf 364 p364))) (glue (leaf 365 p365) (glue (leaf 366 p366) (leaf 367 p367)))) (glue (glue (leaf 368 p368) (glue (leaf 369 p369) (leaf 370 p370))) (glue (glue (leaf 371 p371) (leaf 372 p372)) (glue (leaf 373 p373) (leaf 374 p374))))))
  -- Half-base residues 37500 through 39999.
  have g375 : Span 375 400 := by
    have p375 : page 375 = true := by decide +kernel
    have p376 : page 376 = true := by decide +kernel
    have p377 : page 377 = true := by decide +kernel
    have p378 : page 378 = true := by decide +kernel
    have p379 : page 379 = true := by decide +kernel
    have p380 : page 380 = true := by decide +kernel
    have p381 : page 381 = true := by decide +kernel
    have p382 : page 382 = true := by decide +kernel
    have p383 : page 383 = true := by decide +kernel
    have p384 : page 384 = true := by decide +kernel
    have p385 : page 385 = true := by decide +kernel
    have p386 : page 386 = true := by decide +kernel
    have p387 : page 387 = true := by decide +kernel
    have p388 : page 388 = true := by decide +kernel
    have p389 : page 389 = true := by decide +kernel
    have p390 : page 390 = true := by decide +kernel
    have p391 : page 391 = true := by decide +kernel
    have p392 : page 392 = true := by decide +kernel
    have p393 : page 393 = true := by decide +kernel
    have p394 : page 394 = true := by decide +kernel
    have p395 : page 395 = true := by decide +kernel
    have p396 : page 396 = true := by decide +kernel
    have p397 : page 397 = true := by decide +kernel
    have p398 : page 398 = true := by decide +kernel
    have p399 : page 399 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 375 p375) (glue (leaf 376 p376) (leaf 377 p377))) (glue (leaf 378 p378) (glue (leaf 379 p379) (leaf 380 p380)))) (glue (glue (leaf 381 p381) (glue (leaf 382 p382) (leaf 383 p383))) (glue (leaf 384 p384) (glue (leaf 385 p385) (leaf 386 p386))))) (glue (glue (glue (leaf 387 p387) (glue (leaf 388 p388) (leaf 389 p389))) (glue (leaf 390 p390) (glue (leaf 391 p391) (leaf 392 p392)))) (glue (glue (leaf 393 p393) (glue (leaf 394 p394) (leaf 395 p395))) (glue (glue (leaf 396 p396) (leaf 397 p397)) (glue (leaf 398 p398) (leaf 399 p399))))))
  -- Half-base residues 40000 through 42499.
  have g400 : Span 400 425 := by
    have p400 : page 400 = true := by decide +kernel
    have p401 : page 401 = true := by decide +kernel
    have p402 : page 402 = true := by decide +kernel
    have p403 : page 403 = true := by decide +kernel
    have p404 : page 404 = true := by decide +kernel
    have p405 : page 405 = true := by decide +kernel
    have p406 : page 406 = true := by decide +kernel
    have p407 : page 407 = true := by decide +kernel
    have p408 : page 408 = true := by decide +kernel
    have p409 : page 409 = true := by decide +kernel
    have p410 : page 410 = true := by decide +kernel
    have p411 : page 411 = true := by decide +kernel
    have p412 : page 412 = true := by decide +kernel
    have p413 : page 413 = true := by decide +kernel
    have p414 : page 414 = true := by decide +kernel
    have p415 : page 415 = true := by decide +kernel
    have p416 : page 416 = true := by decide +kernel
    have p417 : page 417 = true := by decide +kernel
    have p418 : page 418 = true := by decide +kernel
    have p419 : page 419 = true := by decide +kernel
    have p420 : page 420 = true := by decide +kernel
    have p421 : page 421 = true := by decide +kernel
    have p422 : page 422 = true := by decide +kernel
    have p423 : page 423 = true := by decide +kernel
    have p424 : page 424 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 400 p400) (glue (leaf 401 p401) (leaf 402 p402))) (glue (leaf 403 p403) (glue (leaf 404 p404) (leaf 405 p405)))) (glue (glue (leaf 406 p406) (glue (leaf 407 p407) (leaf 408 p408))) (glue (leaf 409 p409) (glue (leaf 410 p410) (leaf 411 p411))))) (glue (glue (glue (leaf 412 p412) (glue (leaf 413 p413) (leaf 414 p414))) (glue (leaf 415 p415) (glue (leaf 416 p416) (leaf 417 p417)))) (glue (glue (leaf 418 p418) (glue (leaf 419 p419) (leaf 420 p420))) (glue (glue (leaf 421 p421) (leaf 422 p422)) (glue (leaf 423 p423) (leaf 424 p424))))))
  -- Half-base residues 42500 through 44999.
  have g425 : Span 425 450 := by
    have p425 : page 425 = true := by decide +kernel
    have p426 : page 426 = true := by decide +kernel
    have p427 : page 427 = true := by decide +kernel
    have p428 : page 428 = true := by decide +kernel
    have p429 : page 429 = true := by decide +kernel
    have p430 : page 430 = true := by decide +kernel
    have p431 : page 431 = true := by decide +kernel
    have p432 : page 432 = true := by decide +kernel
    have p433 : page 433 = true := by decide +kernel
    have p434 : page 434 = true := by decide +kernel
    have p435 : page 435 = true := by decide +kernel
    have p436 : page 436 = true := by decide +kernel
    have p437 : page 437 = true := by decide +kernel
    have p438 : page 438 = true := by decide +kernel
    have p439 : page 439 = true := by decide +kernel
    have p440 : page 440 = true := by decide +kernel
    have p441 : page 441 = true := by decide +kernel
    have p442 : page 442 = true := by decide +kernel
    have p443 : page 443 = true := by decide +kernel
    have p444 : page 444 = true := by decide +kernel
    have p445 : page 445 = true := by decide +kernel
    have p446 : page 446 = true := by decide +kernel
    have p447 : page 447 = true := by decide +kernel
    have p448 : page 448 = true := by decide +kernel
    have p449 : page 449 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 425 p425) (glue (leaf 426 p426) (leaf 427 p427))) (glue (leaf 428 p428) (glue (leaf 429 p429) (leaf 430 p430)))) (glue (glue (leaf 431 p431) (glue (leaf 432 p432) (leaf 433 p433))) (glue (leaf 434 p434) (glue (leaf 435 p435) (leaf 436 p436))))) (glue (glue (glue (leaf 437 p437) (glue (leaf 438 p438) (leaf 439 p439))) (glue (leaf 440 p440) (glue (leaf 441 p441) (leaf 442 p442)))) (glue (glue (leaf 443 p443) (glue (leaf 444 p444) (leaf 445 p445))) (glue (glue (leaf 446 p446) (leaf 447 p447)) (glue (leaf 448 p448) (leaf 449 p449))))))
  -- Half-base residues 45000 through 47499.
  have g450 : Span 450 475 := by
    have p450 : page 450 = true := by decide +kernel
    have p451 : page 451 = true := by decide +kernel
    have p452 : page 452 = true := by decide +kernel
    have p453 : page 453 = true := by decide +kernel
    have p454 : page 454 = true := by decide +kernel
    have p455 : page 455 = true := by decide +kernel
    have p456 : page 456 = true := by decide +kernel
    have p457 : page 457 = true := by decide +kernel
    have p458 : page 458 = true := by decide +kernel
    have p459 : page 459 = true := by decide +kernel
    have p460 : page 460 = true := by decide +kernel
    have p461 : page 461 = true := by decide +kernel
    have p462 : page 462 = true := by decide +kernel
    have p463 : page 463 = true := by decide +kernel
    have p464 : page 464 = true := by decide +kernel
    have p465 : page 465 = true := by decide +kernel
    have p466 : page 466 = true := by decide +kernel
    have p467 : page 467 = true := by decide +kernel
    have p468 : page 468 = true := by decide +kernel
    have p469 : page 469 = true := by decide +kernel
    have p470 : page 470 = true := by decide +kernel
    have p471 : page 471 = true := by decide +kernel
    have p472 : page 472 = true := by decide +kernel
    have p473 : page 473 = true := by decide +kernel
    have p474 : page 474 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 450 p450) (glue (leaf 451 p451) (leaf 452 p452))) (glue (leaf 453 p453) (glue (leaf 454 p454) (leaf 455 p455)))) (glue (glue (leaf 456 p456) (glue (leaf 457 p457) (leaf 458 p458))) (glue (leaf 459 p459) (glue (leaf 460 p460) (leaf 461 p461))))) (glue (glue (glue (leaf 462 p462) (glue (leaf 463 p463) (leaf 464 p464))) (glue (leaf 465 p465) (glue (leaf 466 p466) (leaf 467 p467)))) (glue (glue (leaf 468 p468) (glue (leaf 469 p469) (leaf 470 p470))) (glue (glue (leaf 471 p471) (leaf 472 p472)) (glue (leaf 473 p473) (leaf 474 p474))))))
  -- Half-base residues 47500 through 49999.
  have g475 : Span 475 500 := by
    have p475 : page 475 = true := by decide +kernel
    have p476 : page 476 = true := by decide +kernel
    have p477 : page 477 = true := by decide +kernel
    have p478 : page 478 = true := by decide +kernel
    have p479 : page 479 = true := by decide +kernel
    have p480 : page 480 = true := by decide +kernel
    have p481 : page 481 = true := by decide +kernel
    have p482 : page 482 = true := by decide +kernel
    have p483 : page 483 = true := by decide +kernel
    have p484 : page 484 = true := by decide +kernel
    have p485 : page 485 = true := by decide +kernel
    have p486 : page 486 = true := by decide +kernel
    have p487 : page 487 = true := by decide +kernel
    have p488 : page 488 = true := by decide +kernel
    have p489 : page 489 = true := by decide +kernel
    have p490 : page 490 = true := by decide +kernel
    have p491 : page 491 = true := by decide +kernel
    have p492 : page 492 = true := by decide +kernel
    have p493 : page 493 = true := by decide +kernel
    have p494 : page 494 = true := by decide +kernel
    have p495 : page 495 = true := by decide +kernel
    have p496 : page 496 = true := by decide +kernel
    have p497 : page 497 = true := by decide +kernel
    have p498 : page 498 = true := by decide +kernel
    have p499 : page 499 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 475 p475) (glue (leaf 476 p476) (leaf 477 p477))) (glue (leaf 478 p478) (glue (leaf 479 p479) (leaf 480 p480)))) (glue (glue (leaf 481 p481) (glue (leaf 482 p482) (leaf 483 p483))) (glue (leaf 484 p484) (glue (leaf 485 p485) (leaf 486 p486))))) (glue (glue (glue (leaf 487 p487) (glue (leaf 488 p488) (leaf 489 p489))) (glue (leaf 490 p490) (glue (leaf 491 p491) (leaf 492 p492)))) (glue (glue (leaf 493 p493) (glue (leaf 494 p494) (leaf 495 p495))) (glue (glue (leaf 496 p496) (leaf 497 p497)) (glue (leaf 498 p498) (leaf 499 p499))))))
  -- Half-base residues 50000 through 52499.
  have g500 : Span 500 525 := by
    have p500 : page 500 = true := by decide +kernel
    have p501 : page 501 = true := by decide +kernel
    have p502 : page 502 = true := by decide +kernel
    have p503 : page 503 = true := by decide +kernel
    have p504 : page 504 = true := by decide +kernel
    have p505 : page 505 = true := by decide +kernel
    have p506 : page 506 = true := by decide +kernel
    have p507 : page 507 = true := by decide +kernel
    have p508 : page 508 = true := by decide +kernel
    have p509 : page 509 = true := by decide +kernel
    have p510 : page 510 = true := by decide +kernel
    have p511 : page 511 = true := by decide +kernel
    have p512 : page 512 = true := by decide +kernel
    have p513 : page 513 = true := by decide +kernel
    have p514 : page 514 = true := by decide +kernel
    have p515 : page 515 = true := by decide +kernel
    have p516 : page 516 = true := by decide +kernel
    have p517 : page 517 = true := by decide +kernel
    have p518 : page 518 = true := by decide +kernel
    have p519 : page 519 = true := by decide +kernel
    have p520 : page 520 = true := by decide +kernel
    have p521 : page 521 = true := by decide +kernel
    have p522 : page 522 = true := by decide +kernel
    have p523 : page 523 = true := by decide +kernel
    have p524 : page 524 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 500 p500) (glue (leaf 501 p501) (leaf 502 p502))) (glue (leaf 503 p503) (glue (leaf 504 p504) (leaf 505 p505)))) (glue (glue (leaf 506 p506) (glue (leaf 507 p507) (leaf 508 p508))) (glue (leaf 509 p509) (glue (leaf 510 p510) (leaf 511 p511))))) (glue (glue (glue (leaf 512 p512) (glue (leaf 513 p513) (leaf 514 p514))) (glue (leaf 515 p515) (glue (leaf 516 p516) (leaf 517 p517)))) (glue (glue (leaf 518 p518) (glue (leaf 519 p519) (leaf 520 p520))) (glue (glue (leaf 521 p521) (leaf 522 p522)) (glue (leaf 523 p523) (leaf 524 p524))))))
  -- Half-base residues 52500 through 54999.
  have g525 : Span 525 550 := by
    have p525 : page 525 = true := by decide +kernel
    have p526 : page 526 = true := by decide +kernel
    have p527 : page 527 = true := by decide +kernel
    have p528 : page 528 = true := by decide +kernel
    have p529 : page 529 = true := by decide +kernel
    have p530 : page 530 = true := by decide +kernel
    have p531 : page 531 = true := by decide +kernel
    have p532 : page 532 = true := by decide +kernel
    have p533 : page 533 = true := by decide +kernel
    have p534 : page 534 = true := by decide +kernel
    have p535 : page 535 = true := by decide +kernel
    have p536 : page 536 = true := by decide +kernel
    have p537 : page 537 = true := by decide +kernel
    have p538 : page 538 = true := by decide +kernel
    have p539 : page 539 = true := by decide +kernel
    have p540 : page 540 = true := by decide +kernel
    have p541 : page 541 = true := by decide +kernel
    have p542 : page 542 = true := by decide +kernel
    have p543 : page 543 = true := by decide +kernel
    have p544 : page 544 = true := by decide +kernel
    have p545 : page 545 = true := by decide +kernel
    have p546 : page 546 = true := by decide +kernel
    have p547 : page 547 = true := by decide +kernel
    have p548 : page 548 = true := by decide +kernel
    have p549 : page 549 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 525 p525) (glue (leaf 526 p526) (leaf 527 p527))) (glue (leaf 528 p528) (glue (leaf 529 p529) (leaf 530 p530)))) (glue (glue (leaf 531 p531) (glue (leaf 532 p532) (leaf 533 p533))) (glue (leaf 534 p534) (glue (leaf 535 p535) (leaf 536 p536))))) (glue (glue (glue (leaf 537 p537) (glue (leaf 538 p538) (leaf 539 p539))) (glue (leaf 540 p540) (glue (leaf 541 p541) (leaf 542 p542)))) (glue (glue (leaf 543 p543) (glue (leaf 544 p544) (leaf 545 p545))) (glue (glue (leaf 546 p546) (leaf 547 p547)) (glue (leaf 548 p548) (leaf 549 p549))))))
  -- Half-base residues 55000 through 57499.
  have g550 : Span 550 575 := by
    have p550 : page 550 = true := by decide +kernel
    have p551 : page 551 = true := by decide +kernel
    have p552 : page 552 = true := by decide +kernel
    have p553 : page 553 = true := by decide +kernel
    have p554 : page 554 = true := by decide +kernel
    have p555 : page 555 = true := by decide +kernel
    have p556 : page 556 = true := by decide +kernel
    have p557 : page 557 = true := by decide +kernel
    have p558 : page 558 = true := by decide +kernel
    have p559 : page 559 = true := by decide +kernel
    have p560 : page 560 = true := by decide +kernel
    have p561 : page 561 = true := by decide +kernel
    have p562 : page 562 = true := by decide +kernel
    have p563 : page 563 = true := by decide +kernel
    have p564 : page 564 = true := by decide +kernel
    have p565 : page 565 = true := by decide +kernel
    have p566 : page 566 = true := by decide +kernel
    have p567 : page 567 = true := by decide +kernel
    have p568 : page 568 = true := by decide +kernel
    have p569 : page 569 = true := by decide +kernel
    have p570 : page 570 = true := by decide +kernel
    have p571 : page 571 = true := by decide +kernel
    have p572 : page 572 = true := by decide +kernel
    have p573 : page 573 = true := by decide +kernel
    have p574 : page 574 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 550 p550) (glue (leaf 551 p551) (leaf 552 p552))) (glue (leaf 553 p553) (glue (leaf 554 p554) (leaf 555 p555)))) (glue (glue (leaf 556 p556) (glue (leaf 557 p557) (leaf 558 p558))) (glue (leaf 559 p559) (glue (leaf 560 p560) (leaf 561 p561))))) (glue (glue (glue (leaf 562 p562) (glue (leaf 563 p563) (leaf 564 p564))) (glue (leaf 565 p565) (glue (leaf 566 p566) (leaf 567 p567)))) (glue (glue (leaf 568 p568) (glue (leaf 569 p569) (leaf 570 p570))) (glue (glue (leaf 571 p571) (leaf 572 p572)) (glue (leaf 573 p573) (leaf 574 p574))))))
  -- Half-base residues 57500 through 59999.
  have g575 : Span 575 600 := by
    have p575 : page 575 = true := by decide +kernel
    have p576 : page 576 = true := by decide +kernel
    have p577 : page 577 = true := by decide +kernel
    have p578 : page 578 = true := by decide +kernel
    have p579 : page 579 = true := by decide +kernel
    have p580 : page 580 = true := by decide +kernel
    have p581 : page 581 = true := by decide +kernel
    have p582 : page 582 = true := by decide +kernel
    have p583 : page 583 = true := by decide +kernel
    have p584 : page 584 = true := by decide +kernel
    have p585 : page 585 = true := by decide +kernel
    have p586 : page 586 = true := by decide +kernel
    have p587 : page 587 = true := by decide +kernel
    have p588 : page 588 = true := by decide +kernel
    have p589 : page 589 = true := by decide +kernel
    have p590 : page 590 = true := by decide +kernel
    have p591 : page 591 = true := by decide +kernel
    have p592 : page 592 = true := by decide +kernel
    have p593 : page 593 = true := by decide +kernel
    have p594 : page 594 = true := by decide +kernel
    have p595 : page 595 = true := by decide +kernel
    have p596 : page 596 = true := by decide +kernel
    have p597 : page 597 = true := by decide +kernel
    have p598 : page 598 = true := by decide +kernel
    have p599 : page 599 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 575 p575) (glue (leaf 576 p576) (leaf 577 p577))) (glue (leaf 578 p578) (glue (leaf 579 p579) (leaf 580 p580)))) (glue (glue (leaf 581 p581) (glue (leaf 582 p582) (leaf 583 p583))) (glue (leaf 584 p584) (glue (leaf 585 p585) (leaf 586 p586))))) (glue (glue (glue (leaf 587 p587) (glue (leaf 588 p588) (leaf 589 p589))) (glue (leaf 590 p590) (glue (leaf 591 p591) (leaf 592 p592)))) (glue (glue (leaf 593 p593) (glue (leaf 594 p594) (leaf 595 p595))) (glue (glue (leaf 596 p596) (leaf 597 p597)) (glue (leaf 598 p598) (leaf 599 p599))))))
  -- Half-base residues 60000 through 62499.
  have g600 : Span 600 625 := by
    have p600 : page 600 = true := by decide +kernel
    have p601 : page 601 = true := by decide +kernel
    have p602 : page 602 = true := by decide +kernel
    have p603 : page 603 = true := by decide +kernel
    have p604 : page 604 = true := by decide +kernel
    have p605 : page 605 = true := by decide +kernel
    have p606 : page 606 = true := by decide +kernel
    have p607 : page 607 = true := by decide +kernel
    have p608 : page 608 = true := by decide +kernel
    have p609 : page 609 = true := by decide +kernel
    have p610 : page 610 = true := by decide +kernel
    have p611 : page 611 = true := by decide +kernel
    have p612 : page 612 = true := by decide +kernel
    have p613 : page 613 = true := by decide +kernel
    have p614 : page 614 = true := by decide +kernel
    have p615 : page 615 = true := by decide +kernel
    have p616 : page 616 = true := by decide +kernel
    have p617 : page 617 = true := by decide +kernel
    have p618 : page 618 = true := by decide +kernel
    have p619 : page 619 = true := by decide +kernel
    have p620 : page 620 = true := by decide +kernel
    have p621 : page 621 = true := by decide +kernel
    have p622 : page 622 = true := by decide +kernel
    have p623 : page 623 = true := by decide +kernel
    have p624 : page 624 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 600 p600) (glue (leaf 601 p601) (leaf 602 p602))) (glue (leaf 603 p603) (glue (leaf 604 p604) (leaf 605 p605)))) (glue (glue (leaf 606 p606) (glue (leaf 607 p607) (leaf 608 p608))) (glue (leaf 609 p609) (glue (leaf 610 p610) (leaf 611 p611))))) (glue (glue (glue (leaf 612 p612) (glue (leaf 613 p613) (leaf 614 p614))) (glue (leaf 615 p615) (glue (leaf 616 p616) (leaf 617 p617)))) (glue (glue (leaf 618 p618) (glue (leaf 619 p619) (leaf 620 p620))) (glue (glue (leaf 621 p621) (leaf 622 p622)) (glue (leaf 623 p623) (leaf 624 p624))))))
  exact (glue (glue (glue (glue g0 (glue g25 g50)) (glue g75 (glue g100 g125))) (glue (glue g150 (glue g175 g200)) (glue g225 (glue g250 g275)))) (glue (glue (glue g300 (glue g325 g350)) (glue g375 (glue g400 g425))) (glue (glue g450 (glue g475 g500)) (glue (glue g525 g550) (glue g575 g600)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part625 : Span 625 1250 := by
  -- Half-base residues 62500 through 64999.
  have g625 : Span 625 650 := by
    have p625 : page 625 = true := by decide +kernel
    have p626 : page 626 = true := by decide +kernel
    have p627 : page 627 = true := by decide +kernel
    have p628 : page 628 = true := by decide +kernel
    have p629 : page 629 = true := by decide +kernel
    have p630 : page 630 = true := by decide +kernel
    have p631 : page 631 = true := by decide +kernel
    have p632 : page 632 = true := by decide +kernel
    have p633 : page 633 = true := by decide +kernel
    have p634 : page 634 = true := by decide +kernel
    have p635 : page 635 = true := by decide +kernel
    have p636 : page 636 = true := by decide +kernel
    have p637 : page 637 = true := by decide +kernel
    have p638 : page 638 = true := by decide +kernel
    have p639 : page 639 = true := by decide +kernel
    have p640 : page 640 = true := by decide +kernel
    have p641 : page 641 = true := by decide +kernel
    have p642 : page 642 = true := by decide +kernel
    have p643 : page 643 = true := by decide +kernel
    have p644 : page 644 = true := by decide +kernel
    have p645 : page 645 = true := by decide +kernel
    have p646 : page 646 = true := by decide +kernel
    have p647 : page 647 = true := by decide +kernel
    have p648 : page 648 = true := by decide +kernel
    have p649 : page 649 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 625 p625) (glue (leaf 626 p626) (leaf 627 p627))) (glue (leaf 628 p628) (glue (leaf 629 p629) (leaf 630 p630)))) (glue (glue (leaf 631 p631) (glue (leaf 632 p632) (leaf 633 p633))) (glue (leaf 634 p634) (glue (leaf 635 p635) (leaf 636 p636))))) (glue (glue (glue (leaf 637 p637) (glue (leaf 638 p638) (leaf 639 p639))) (glue (leaf 640 p640) (glue (leaf 641 p641) (leaf 642 p642)))) (glue (glue (leaf 643 p643) (glue (leaf 644 p644) (leaf 645 p645))) (glue (glue (leaf 646 p646) (leaf 647 p647)) (glue (leaf 648 p648) (leaf 649 p649))))))
  -- Half-base residues 65000 through 67499.
  have g650 : Span 650 675 := by
    have p650 : page 650 = true := by decide +kernel
    have p651 : page 651 = true := by decide +kernel
    have p652 : page 652 = true := by decide +kernel
    have p653 : page 653 = true := by decide +kernel
    have p654 : page 654 = true := by decide +kernel
    have p655 : page 655 = true := by decide +kernel
    have p656 : page 656 = true := by decide +kernel
    have p657 : page 657 = true := by decide +kernel
    have p658 : page 658 = true := by decide +kernel
    have p659 : page 659 = true := by decide +kernel
    have p660 : page 660 = true := by decide +kernel
    have p661 : page 661 = true := by decide +kernel
    have p662 : page 662 = true := by decide +kernel
    have p663 : page 663 = true := by decide +kernel
    have p664 : page 664 = true := by decide +kernel
    have p665 : page 665 = true := by decide +kernel
    have p666 : page 666 = true := by decide +kernel
    have p667 : page 667 = true := by decide +kernel
    have p668 : page 668 = true := by decide +kernel
    have p669 : page 669 = true := by decide +kernel
    have p670 : page 670 = true := by decide +kernel
    have p671 : page 671 = true := by decide +kernel
    have p672 : page 672 = true := by decide +kernel
    have p673 : page 673 = true := by decide +kernel
    have p674 : page 674 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 650 p650) (glue (leaf 651 p651) (leaf 652 p652))) (glue (leaf 653 p653) (glue (leaf 654 p654) (leaf 655 p655)))) (glue (glue (leaf 656 p656) (glue (leaf 657 p657) (leaf 658 p658))) (glue (leaf 659 p659) (glue (leaf 660 p660) (leaf 661 p661))))) (glue (glue (glue (leaf 662 p662) (glue (leaf 663 p663) (leaf 664 p664))) (glue (leaf 665 p665) (glue (leaf 666 p666) (leaf 667 p667)))) (glue (glue (leaf 668 p668) (glue (leaf 669 p669) (leaf 670 p670))) (glue (glue (leaf 671 p671) (leaf 672 p672)) (glue (leaf 673 p673) (leaf 674 p674))))))
  -- Half-base residues 67500 through 69999.
  have g675 : Span 675 700 := by
    have p675 : page 675 = true := by decide +kernel
    have p676 : page 676 = true := by decide +kernel
    have p677 : page 677 = true := by decide +kernel
    have p678 : page 678 = true := by decide +kernel
    have p679 : page 679 = true := by decide +kernel
    have p680 : page 680 = true := by decide +kernel
    have p681 : page 681 = true := by decide +kernel
    have p682 : page 682 = true := by decide +kernel
    have p683 : page 683 = true := by decide +kernel
    have p684 : page 684 = true := by decide +kernel
    have p685 : page 685 = true := by decide +kernel
    have p686 : page 686 = true := by decide +kernel
    have p687 : page 687 = true := by decide +kernel
    have p688 : page 688 = true := by decide +kernel
    have p689 : page 689 = true := by decide +kernel
    have p690 : page 690 = true := by decide +kernel
    have p691 : page 691 = true := by decide +kernel
    have p692 : page 692 = true := by decide +kernel
    have p693 : page 693 = true := by decide +kernel
    have p694 : page 694 = true := by decide +kernel
    have p695 : page 695 = true := by decide +kernel
    have p696 : page 696 = true := by decide +kernel
    have p697 : page 697 = true := by decide +kernel
    have p698 : page 698 = true := by decide +kernel
    have p699 : page 699 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 675 p675) (glue (leaf 676 p676) (leaf 677 p677))) (glue (leaf 678 p678) (glue (leaf 679 p679) (leaf 680 p680)))) (glue (glue (leaf 681 p681) (glue (leaf 682 p682) (leaf 683 p683))) (glue (leaf 684 p684) (glue (leaf 685 p685) (leaf 686 p686))))) (glue (glue (glue (leaf 687 p687) (glue (leaf 688 p688) (leaf 689 p689))) (glue (leaf 690 p690) (glue (leaf 691 p691) (leaf 692 p692)))) (glue (glue (leaf 693 p693) (glue (leaf 694 p694) (leaf 695 p695))) (glue (glue (leaf 696 p696) (leaf 697 p697)) (glue (leaf 698 p698) (leaf 699 p699))))))
  -- Half-base residues 70000 through 72499.
  have g700 : Span 700 725 := by
    have p700 : page 700 = true := by decide +kernel
    have p701 : page 701 = true := by decide +kernel
    have p702 : page 702 = true := by decide +kernel
    have p703 : page 703 = true := by decide +kernel
    have p704 : page 704 = true := by decide +kernel
    have p705 : page 705 = true := by decide +kernel
    have p706 : page 706 = true := by decide +kernel
    have p707 : page 707 = true := by decide +kernel
    have p708 : page 708 = true := by decide +kernel
    have p709 : page 709 = true := by decide +kernel
    have p710 : page 710 = true := by decide +kernel
    have p711 : page 711 = true := by decide +kernel
    have p712 : page 712 = true := by decide +kernel
    have p713 : page 713 = true := by decide +kernel
    have p714 : page 714 = true := by decide +kernel
    have p715 : page 715 = true := by decide +kernel
    have p716 : page 716 = true := by decide +kernel
    have p717 : page 717 = true := by decide +kernel
    have p718 : page 718 = true := by decide +kernel
    have p719 : page 719 = true := by decide +kernel
    have p720 : page 720 = true := by decide +kernel
    have p721 : page 721 = true := by decide +kernel
    have p722 : page 722 = true := by decide +kernel
    have p723 : page 723 = true := by decide +kernel
    have p724 : page 724 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 700 p700) (glue (leaf 701 p701) (leaf 702 p702))) (glue (leaf 703 p703) (glue (leaf 704 p704) (leaf 705 p705)))) (glue (glue (leaf 706 p706) (glue (leaf 707 p707) (leaf 708 p708))) (glue (leaf 709 p709) (glue (leaf 710 p710) (leaf 711 p711))))) (glue (glue (glue (leaf 712 p712) (glue (leaf 713 p713) (leaf 714 p714))) (glue (leaf 715 p715) (glue (leaf 716 p716) (leaf 717 p717)))) (glue (glue (leaf 718 p718) (glue (leaf 719 p719) (leaf 720 p720))) (glue (glue (leaf 721 p721) (leaf 722 p722)) (glue (leaf 723 p723) (leaf 724 p724))))))
  -- Half-base residues 72500 through 74999.
  have g725 : Span 725 750 := by
    have p725 : page 725 = true := by decide +kernel
    have p726 : page 726 = true := by decide +kernel
    have p727 : page 727 = true := by decide +kernel
    have p728 : page 728 = true := by decide +kernel
    have p729 : page 729 = true := by decide +kernel
    have p730 : page 730 = true := by decide +kernel
    have p731 : page 731 = true := by decide +kernel
    have p732 : page 732 = true := by decide +kernel
    have p733 : page 733 = true := by decide +kernel
    have p734 : page 734 = true := by decide +kernel
    have p735 : page 735 = true := by decide +kernel
    have p736 : page 736 = true := by decide +kernel
    have p737 : page 737 = true := by decide +kernel
    have p738 : page 738 = true := by decide +kernel
    have p739 : page 739 = true := by decide +kernel
    have p740 : page 740 = true := by decide +kernel
    have p741 : page 741 = true := by decide +kernel
    have p742 : page 742 = true := by decide +kernel
    have p743 : page 743 = true := by decide +kernel
    have p744 : page 744 = true := by decide +kernel
    have p745 : page 745 = true := by decide +kernel
    have p746 : page 746 = true := by decide +kernel
    have p747 : page 747 = true := by decide +kernel
    have p748 : page 748 = true := by decide +kernel
    have p749 : page 749 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 725 p725) (glue (leaf 726 p726) (leaf 727 p727))) (glue (leaf 728 p728) (glue (leaf 729 p729) (leaf 730 p730)))) (glue (glue (leaf 731 p731) (glue (leaf 732 p732) (leaf 733 p733))) (glue (leaf 734 p734) (glue (leaf 735 p735) (leaf 736 p736))))) (glue (glue (glue (leaf 737 p737) (glue (leaf 738 p738) (leaf 739 p739))) (glue (leaf 740 p740) (glue (leaf 741 p741) (leaf 742 p742)))) (glue (glue (leaf 743 p743) (glue (leaf 744 p744) (leaf 745 p745))) (glue (glue (leaf 746 p746) (leaf 747 p747)) (glue (leaf 748 p748) (leaf 749 p749))))))
  -- Half-base residues 75000 through 77499.
  have g750 : Span 750 775 := by
    have p750 : page 750 = true := by decide +kernel
    have p751 : page 751 = true := by decide +kernel
    have p752 : page 752 = true := by decide +kernel
    have p753 : page 753 = true := by decide +kernel
    have p754 : page 754 = true := by decide +kernel
    have p755 : page 755 = true := by decide +kernel
    have p756 : page 756 = true := by decide +kernel
    have p757 : page 757 = true := by decide +kernel
    have p758 : page 758 = true := by decide +kernel
    have p759 : page 759 = true := by decide +kernel
    have p760 : page 760 = true := by decide +kernel
    have p761 : page 761 = true := by decide +kernel
    have p762 : page 762 = true := by decide +kernel
    have p763 : page 763 = true := by decide +kernel
    have p764 : page 764 = true := by decide +kernel
    have p765 : page 765 = true := by decide +kernel
    have p766 : page 766 = true := by decide +kernel
    have p767 : page 767 = true := by decide +kernel
    have p768 : page 768 = true := by decide +kernel
    have p769 : page 769 = true := by decide +kernel
    have p770 : page 770 = true := by decide +kernel
    have p771 : page 771 = true := by decide +kernel
    have p772 : page 772 = true := by decide +kernel
    have p773 : page 773 = true := by decide +kernel
    have p774 : page 774 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 750 p750) (glue (leaf 751 p751) (leaf 752 p752))) (glue (leaf 753 p753) (glue (leaf 754 p754) (leaf 755 p755)))) (glue (glue (leaf 756 p756) (glue (leaf 757 p757) (leaf 758 p758))) (glue (leaf 759 p759) (glue (leaf 760 p760) (leaf 761 p761))))) (glue (glue (glue (leaf 762 p762) (glue (leaf 763 p763) (leaf 764 p764))) (glue (leaf 765 p765) (glue (leaf 766 p766) (leaf 767 p767)))) (glue (glue (leaf 768 p768) (glue (leaf 769 p769) (leaf 770 p770))) (glue (glue (leaf 771 p771) (leaf 772 p772)) (glue (leaf 773 p773) (leaf 774 p774))))))
  -- Half-base residues 77500 through 79999.
  have g775 : Span 775 800 := by
    have p775 : page 775 = true := by decide +kernel
    have p776 : page 776 = true := by decide +kernel
    have p777 : page 777 = true := by decide +kernel
    have p778 : page 778 = true := by decide +kernel
    have p779 : page 779 = true := by decide +kernel
    have p780 : page 780 = true := by decide +kernel
    have p781 : page 781 = true := by decide +kernel
    have p782 : page 782 = true := by decide +kernel
    have p783 : page 783 = true := by decide +kernel
    have p784 : page 784 = true := by decide +kernel
    have p785 : page 785 = true := by decide +kernel
    have p786 : page 786 = true := by decide +kernel
    have p787 : page 787 = true := by decide +kernel
    have p788 : page 788 = true := by decide +kernel
    have p789 : page 789 = true := by decide +kernel
    have p790 : page 790 = true := by decide +kernel
    have p791 : page 791 = true := by decide +kernel
    have p792 : page 792 = true := by decide +kernel
    have p793 : page 793 = true := by decide +kernel
    have p794 : page 794 = true := by decide +kernel
    have p795 : page 795 = true := by decide +kernel
    have p796 : page 796 = true := by decide +kernel
    have p797 : page 797 = true := by decide +kernel
    have p798 : page 798 = true := by decide +kernel
    have p799 : page 799 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 775 p775) (glue (leaf 776 p776) (leaf 777 p777))) (glue (leaf 778 p778) (glue (leaf 779 p779) (leaf 780 p780)))) (glue (glue (leaf 781 p781) (glue (leaf 782 p782) (leaf 783 p783))) (glue (leaf 784 p784) (glue (leaf 785 p785) (leaf 786 p786))))) (glue (glue (glue (leaf 787 p787) (glue (leaf 788 p788) (leaf 789 p789))) (glue (leaf 790 p790) (glue (leaf 791 p791) (leaf 792 p792)))) (glue (glue (leaf 793 p793) (glue (leaf 794 p794) (leaf 795 p795))) (glue (glue (leaf 796 p796) (leaf 797 p797)) (glue (leaf 798 p798) (leaf 799 p799))))))
  -- Half-base residues 80000 through 82499.
  have g800 : Span 800 825 := by
    have p800 : page 800 = true := by decide +kernel
    have p801 : page 801 = true := by decide +kernel
    have p802 : page 802 = true := by decide +kernel
    have p803 : page 803 = true := by decide +kernel
    have p804 : page 804 = true := by decide +kernel
    have p805 : page 805 = true := by decide +kernel
    have p806 : page 806 = true := by decide +kernel
    have p807 : page 807 = true := by decide +kernel
    have p808 : page 808 = true := by decide +kernel
    have p809 : page 809 = true := by decide +kernel
    have p810 : page 810 = true := by decide +kernel
    have p811 : page 811 = true := by decide +kernel
    have p812 : page 812 = true := by decide +kernel
    have p813 : page 813 = true := by decide +kernel
    have p814 : page 814 = true := by decide +kernel
    have p815 : page 815 = true := by decide +kernel
    have p816 : page 816 = true := by decide +kernel
    have p817 : page 817 = true := by decide +kernel
    have p818 : page 818 = true := by decide +kernel
    have p819 : page 819 = true := by decide +kernel
    have p820 : page 820 = true := by decide +kernel
    have p821 : page 821 = true := by decide +kernel
    have p822 : page 822 = true := by decide +kernel
    have p823 : page 823 = true := by decide +kernel
    have p824 : page 824 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 800 p800) (glue (leaf 801 p801) (leaf 802 p802))) (glue (leaf 803 p803) (glue (leaf 804 p804) (leaf 805 p805)))) (glue (glue (leaf 806 p806) (glue (leaf 807 p807) (leaf 808 p808))) (glue (leaf 809 p809) (glue (leaf 810 p810) (leaf 811 p811))))) (glue (glue (glue (leaf 812 p812) (glue (leaf 813 p813) (leaf 814 p814))) (glue (leaf 815 p815) (glue (leaf 816 p816) (leaf 817 p817)))) (glue (glue (leaf 818 p818) (glue (leaf 819 p819) (leaf 820 p820))) (glue (glue (leaf 821 p821) (leaf 822 p822)) (glue (leaf 823 p823) (leaf 824 p824))))))
  -- Half-base residues 82500 through 84999.
  have g825 : Span 825 850 := by
    have p825 : page 825 = true := by decide +kernel
    have p826 : page 826 = true := by decide +kernel
    have p827 : page 827 = true := by decide +kernel
    have p828 : page 828 = true := by decide +kernel
    have p829 : page 829 = true := by decide +kernel
    have p830 : page 830 = true := by decide +kernel
    have p831 : page 831 = true := by decide +kernel
    have p832 : page 832 = true := by decide +kernel
    have p833 : page 833 = true := by decide +kernel
    have p834 : page 834 = true := by decide +kernel
    have p835 : page 835 = true := by decide +kernel
    have p836 : page 836 = true := by decide +kernel
    have p837 : page 837 = true := by decide +kernel
    have p838 : page 838 = true := by decide +kernel
    have p839 : page 839 = true := by decide +kernel
    have p840 : page 840 = true := by decide +kernel
    have p841 : page 841 = true := by decide +kernel
    have p842 : page 842 = true := by decide +kernel
    have p843 : page 843 = true := by decide +kernel
    have p844 : page 844 = true := by decide +kernel
    have p845 : page 845 = true := by decide +kernel
    have p846 : page 846 = true := by decide +kernel
    have p847 : page 847 = true := by decide +kernel
    have p848 : page 848 = true := by decide +kernel
    have p849 : page 849 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 825 p825) (glue (leaf 826 p826) (leaf 827 p827))) (glue (leaf 828 p828) (glue (leaf 829 p829) (leaf 830 p830)))) (glue (glue (leaf 831 p831) (glue (leaf 832 p832) (leaf 833 p833))) (glue (leaf 834 p834) (glue (leaf 835 p835) (leaf 836 p836))))) (glue (glue (glue (leaf 837 p837) (glue (leaf 838 p838) (leaf 839 p839))) (glue (leaf 840 p840) (glue (leaf 841 p841) (leaf 842 p842)))) (glue (glue (leaf 843 p843) (glue (leaf 844 p844) (leaf 845 p845))) (glue (glue (leaf 846 p846) (leaf 847 p847)) (glue (leaf 848 p848) (leaf 849 p849))))))
  -- Half-base residues 85000 through 87499.
  have g850 : Span 850 875 := by
    have p850 : page 850 = true := by decide +kernel
    have p851 : page 851 = true := by decide +kernel
    have p852 : page 852 = true := by decide +kernel
    have p853 : page 853 = true := by decide +kernel
    have p854 : page 854 = true := by decide +kernel
    have p855 : page 855 = true := by decide +kernel
    have p856 : page 856 = true := by decide +kernel
    have p857 : page 857 = true := by decide +kernel
    have p858 : page 858 = true := by decide +kernel
    have p859 : page 859 = true := by decide +kernel
    have p860 : page 860 = true := by decide +kernel
    have p861 : page 861 = true := by decide +kernel
    have p862 : page 862 = true := by decide +kernel
    have p863 : page 863 = true := by decide +kernel
    have p864 : page 864 = true := by decide +kernel
    have p865 : page 865 = true := by decide +kernel
    have p866 : page 866 = true := by decide +kernel
    have p867 : page 867 = true := by decide +kernel
    have p868 : page 868 = true := by decide +kernel
    have p869 : page 869 = true := by decide +kernel
    have p870 : page 870 = true := by decide +kernel
    have p871 : page 871 = true := by decide +kernel
    have p872 : page 872 = true := by decide +kernel
    have p873 : page 873 = true := by decide +kernel
    have p874 : page 874 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 850 p850) (glue (leaf 851 p851) (leaf 852 p852))) (glue (leaf 853 p853) (glue (leaf 854 p854) (leaf 855 p855)))) (glue (glue (leaf 856 p856) (glue (leaf 857 p857) (leaf 858 p858))) (glue (leaf 859 p859) (glue (leaf 860 p860) (leaf 861 p861))))) (glue (glue (glue (leaf 862 p862) (glue (leaf 863 p863) (leaf 864 p864))) (glue (leaf 865 p865) (glue (leaf 866 p866) (leaf 867 p867)))) (glue (glue (leaf 868 p868) (glue (leaf 869 p869) (leaf 870 p870))) (glue (glue (leaf 871 p871) (leaf 872 p872)) (glue (leaf 873 p873) (leaf 874 p874))))))
  -- Half-base residues 87500 through 89999.
  have g875 : Span 875 900 := by
    have p875 : page 875 = true := by decide +kernel
    have p876 : page 876 = true := by decide +kernel
    have p877 : page 877 = true := by decide +kernel
    have p878 : page 878 = true := by decide +kernel
    have p879 : page 879 = true := by decide +kernel
    have p880 : page 880 = true := by decide +kernel
    have p881 : page 881 = true := by decide +kernel
    have p882 : page 882 = true := by decide +kernel
    have p883 : page 883 = true := by decide +kernel
    have p884 : page 884 = true := by decide +kernel
    have p885 : page 885 = true := by decide +kernel
    have p886 : page 886 = true := by decide +kernel
    have p887 : page 887 = true := by decide +kernel
    have p888 : page 888 = true := by decide +kernel
    have p889 : page 889 = true := by decide +kernel
    have p890 : page 890 = true := by decide +kernel
    have p891 : page 891 = true := by decide +kernel
    have p892 : page 892 = true := by decide +kernel
    have p893 : page 893 = true := by decide +kernel
    have p894 : page 894 = true := by decide +kernel
    have p895 : page 895 = true := by decide +kernel
    have p896 : page 896 = true := by decide +kernel
    have p897 : page 897 = true := by decide +kernel
    have p898 : page 898 = true := by decide +kernel
    have p899 : page 899 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 875 p875) (glue (leaf 876 p876) (leaf 877 p877))) (glue (leaf 878 p878) (glue (leaf 879 p879) (leaf 880 p880)))) (glue (glue (leaf 881 p881) (glue (leaf 882 p882) (leaf 883 p883))) (glue (leaf 884 p884) (glue (leaf 885 p885) (leaf 886 p886))))) (glue (glue (glue (leaf 887 p887) (glue (leaf 888 p888) (leaf 889 p889))) (glue (leaf 890 p890) (glue (leaf 891 p891) (leaf 892 p892)))) (glue (glue (leaf 893 p893) (glue (leaf 894 p894) (leaf 895 p895))) (glue (glue (leaf 896 p896) (leaf 897 p897)) (glue (leaf 898 p898) (leaf 899 p899))))))
  -- Half-base residues 90000 through 92499.
  have g900 : Span 900 925 := by
    have p900 : page 900 = true := by decide +kernel
    have p901 : page 901 = true := by decide +kernel
    have p902 : page 902 = true := by decide +kernel
    have p903 : page 903 = true := by decide +kernel
    have p904 : page 904 = true := by decide +kernel
    have p905 : page 905 = true := by decide +kernel
    have p906 : page 906 = true := by decide +kernel
    have p907 : page 907 = true := by decide +kernel
    have p908 : page 908 = true := by decide +kernel
    have p909 : page 909 = true := by decide +kernel
    have p910 : page 910 = true := by decide +kernel
    have p911 : page 911 = true := by decide +kernel
    have p912 : page 912 = true := by decide +kernel
    have p913 : page 913 = true := by decide +kernel
    have p914 : page 914 = true := by decide +kernel
    have p915 : page 915 = true := by decide +kernel
    have p916 : page 916 = true := by decide +kernel
    have p917 : page 917 = true := by decide +kernel
    have p918 : page 918 = true := by decide +kernel
    have p919 : page 919 = true := by decide +kernel
    have p920 : page 920 = true := by decide +kernel
    have p921 : page 921 = true := by decide +kernel
    have p922 : page 922 = true := by decide +kernel
    have p923 : page 923 = true := by decide +kernel
    have p924 : page 924 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 900 p900) (glue (leaf 901 p901) (leaf 902 p902))) (glue (leaf 903 p903) (glue (leaf 904 p904) (leaf 905 p905)))) (glue (glue (leaf 906 p906) (glue (leaf 907 p907) (leaf 908 p908))) (glue (leaf 909 p909) (glue (leaf 910 p910) (leaf 911 p911))))) (glue (glue (glue (leaf 912 p912) (glue (leaf 913 p913) (leaf 914 p914))) (glue (leaf 915 p915) (glue (leaf 916 p916) (leaf 917 p917)))) (glue (glue (leaf 918 p918) (glue (leaf 919 p919) (leaf 920 p920))) (glue (glue (leaf 921 p921) (leaf 922 p922)) (glue (leaf 923 p923) (leaf 924 p924))))))
  -- Half-base residues 92500 through 94999.
  have g925 : Span 925 950 := by
    have p925 : page 925 = true := by decide +kernel
    have p926 : page 926 = true := by decide +kernel
    have p927 : page 927 = true := by decide +kernel
    have p928 : page 928 = true := by decide +kernel
    have p929 : page 929 = true := by decide +kernel
    have p930 : page 930 = true := by decide +kernel
    have p931 : page 931 = true := by decide +kernel
    have p932 : page 932 = true := by decide +kernel
    have p933 : page 933 = true := by decide +kernel
    have p934 : page 934 = true := by decide +kernel
    have p935 : page 935 = true := by decide +kernel
    have p936 : page 936 = true := by decide +kernel
    have p937 : page 937 = true := by decide +kernel
    have p938 : page 938 = true := by decide +kernel
    have p939 : page 939 = true := by decide +kernel
    have p940 : page 940 = true := by decide +kernel
    have p941 : page 941 = true := by decide +kernel
    have p942 : page 942 = true := by decide +kernel
    have p943 : page 943 = true := by decide +kernel
    have p944 : page 944 = true := by decide +kernel
    have p945 : page 945 = true := by decide +kernel
    have p946 : page 946 = true := by decide +kernel
    have p947 : page 947 = true := by decide +kernel
    have p948 : page 948 = true := by decide +kernel
    have p949 : page 949 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 925 p925) (glue (leaf 926 p926) (leaf 927 p927))) (glue (leaf 928 p928) (glue (leaf 929 p929) (leaf 930 p930)))) (glue (glue (leaf 931 p931) (glue (leaf 932 p932) (leaf 933 p933))) (glue (leaf 934 p934) (glue (leaf 935 p935) (leaf 936 p936))))) (glue (glue (glue (leaf 937 p937) (glue (leaf 938 p938) (leaf 939 p939))) (glue (leaf 940 p940) (glue (leaf 941 p941) (leaf 942 p942)))) (glue (glue (leaf 943 p943) (glue (leaf 944 p944) (leaf 945 p945))) (glue (glue (leaf 946 p946) (leaf 947 p947)) (glue (leaf 948 p948) (leaf 949 p949))))))
  -- Half-base residues 95000 through 97499.
  have g950 : Span 950 975 := by
    have p950 : page 950 = true := by decide +kernel
    have p951 : page 951 = true := by decide +kernel
    have p952 : page 952 = true := by decide +kernel
    have p953 : page 953 = true := by decide +kernel
    have p954 : page 954 = true := by decide +kernel
    have p955 : page 955 = true := by decide +kernel
    have p956 : page 956 = true := by decide +kernel
    have p957 : page 957 = true := by decide +kernel
    have p958 : page 958 = true := by decide +kernel
    have p959 : page 959 = true := by decide +kernel
    have p960 : page 960 = true := by decide +kernel
    have p961 : page 961 = true := by decide +kernel
    have p962 : page 962 = true := by decide +kernel
    have p963 : page 963 = true := by decide +kernel
    have p964 : page 964 = true := by decide +kernel
    have p965 : page 965 = true := by decide +kernel
    have p966 : page 966 = true := by decide +kernel
    have p967 : page 967 = true := by decide +kernel
    have p968 : page 968 = true := by decide +kernel
    have p969 : page 969 = true := by decide +kernel
    have p970 : page 970 = true := by decide +kernel
    have p971 : page 971 = true := by decide +kernel
    have p972 : page 972 = true := by decide +kernel
    have p973 : page 973 = true := by decide +kernel
    have p974 : page 974 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 950 p950) (glue (leaf 951 p951) (leaf 952 p952))) (glue (leaf 953 p953) (glue (leaf 954 p954) (leaf 955 p955)))) (glue (glue (leaf 956 p956) (glue (leaf 957 p957) (leaf 958 p958))) (glue (leaf 959 p959) (glue (leaf 960 p960) (leaf 961 p961))))) (glue (glue (glue (leaf 962 p962) (glue (leaf 963 p963) (leaf 964 p964))) (glue (leaf 965 p965) (glue (leaf 966 p966) (leaf 967 p967)))) (glue (glue (leaf 968 p968) (glue (leaf 969 p969) (leaf 970 p970))) (glue (glue (leaf 971 p971) (leaf 972 p972)) (glue (leaf 973 p973) (leaf 974 p974))))))
  -- Half-base residues 97500 through 99999.
  have g975 : Span 975 1000 := by
    have p975 : page 975 = true := by decide +kernel
    have p976 : page 976 = true := by decide +kernel
    have p977 : page 977 = true := by decide +kernel
    have p978 : page 978 = true := by decide +kernel
    have p979 : page 979 = true := by decide +kernel
    have p980 : page 980 = true := by decide +kernel
    have p981 : page 981 = true := by decide +kernel
    have p982 : page 982 = true := by decide +kernel
    have p983 : page 983 = true := by decide +kernel
    have p984 : page 984 = true := by decide +kernel
    have p985 : page 985 = true := by decide +kernel
    have p986 : page 986 = true := by decide +kernel
    have p987 : page 987 = true := by decide +kernel
    have p988 : page 988 = true := by decide +kernel
    have p989 : page 989 = true := by decide +kernel
    have p990 : page 990 = true := by decide +kernel
    have p991 : page 991 = true := by decide +kernel
    have p992 : page 992 = true := by decide +kernel
    have p993 : page 993 = true := by decide +kernel
    have p994 : page 994 = true := by decide +kernel
    have p995 : page 995 = true := by decide +kernel
    have p996 : page 996 = true := by decide +kernel
    have p997 : page 997 = true := by decide +kernel
    have p998 : page 998 = true := by decide +kernel
    have p999 : page 999 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 975 p975) (glue (leaf 976 p976) (leaf 977 p977))) (glue (leaf 978 p978) (glue (leaf 979 p979) (leaf 980 p980)))) (glue (glue (leaf 981 p981) (glue (leaf 982 p982) (leaf 983 p983))) (glue (leaf 984 p984) (glue (leaf 985 p985) (leaf 986 p986))))) (glue (glue (glue (leaf 987 p987) (glue (leaf 988 p988) (leaf 989 p989))) (glue (leaf 990 p990) (glue (leaf 991 p991) (leaf 992 p992)))) (glue (glue (leaf 993 p993) (glue (leaf 994 p994) (leaf 995 p995))) (glue (glue (leaf 996 p996) (leaf 997 p997)) (glue (leaf 998 p998) (leaf 999 p999))))))
  -- Half-base residues 100000 through 102499.
  have g1000 : Span 1000 1025 := by
    have p1000 : page 1000 = true := by decide +kernel
    have p1001 : page 1001 = true := by decide +kernel
    have p1002 : page 1002 = true := by decide +kernel
    have p1003 : page 1003 = true := by decide +kernel
    have p1004 : page 1004 = true := by decide +kernel
    have p1005 : page 1005 = true := by decide +kernel
    have p1006 : page 1006 = true := by decide +kernel
    have p1007 : page 1007 = true := by decide +kernel
    have p1008 : page 1008 = true := by decide +kernel
    have p1009 : page 1009 = true := by decide +kernel
    have p1010 : page 1010 = true := by decide +kernel
    have p1011 : page 1011 = true := by decide +kernel
    have p1012 : page 1012 = true := by decide +kernel
    have p1013 : page 1013 = true := by decide +kernel
    have p1014 : page 1014 = true := by decide +kernel
    have p1015 : page 1015 = true := by decide +kernel
    have p1016 : page 1016 = true := by decide +kernel
    have p1017 : page 1017 = true := by decide +kernel
    have p1018 : page 1018 = true := by decide +kernel
    have p1019 : page 1019 = true := by decide +kernel
    have p1020 : page 1020 = true := by decide +kernel
    have p1021 : page 1021 = true := by decide +kernel
    have p1022 : page 1022 = true := by decide +kernel
    have p1023 : page 1023 = true := by decide +kernel
    have p1024 : page 1024 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 1000 p1000) (glue (leaf 1001 p1001) (leaf 1002 p1002))) (glue (leaf 1003 p1003) (glue (leaf 1004 p1004) (leaf 1005 p1005)))) (glue (glue (leaf 1006 p1006) (glue (leaf 1007 p1007) (leaf 1008 p1008))) (glue (leaf 1009 p1009) (glue (leaf 1010 p1010) (leaf 1011 p1011))))) (glue (glue (glue (leaf 1012 p1012) (glue (leaf 1013 p1013) (leaf 1014 p1014))) (glue (leaf 1015 p1015) (glue (leaf 1016 p1016) (leaf 1017 p1017)))) (glue (glue (leaf 1018 p1018) (glue (leaf 1019 p1019) (leaf 1020 p1020))) (glue (glue (leaf 1021 p1021) (leaf 1022 p1022)) (glue (leaf 1023 p1023) (leaf 1024 p1024))))))
  -- Half-base residues 102500 through 104999.
  have g1025 : Span 1025 1050 := by
    have p1025 : page 1025 = true := by decide +kernel
    have p1026 : page 1026 = true := by decide +kernel
    have p1027 : page 1027 = true := by decide +kernel
    have p1028 : page 1028 = true := by decide +kernel
    have p1029 : page 1029 = true := by decide +kernel
    have p1030 : page 1030 = true := by decide +kernel
    have p1031 : page 1031 = true := by decide +kernel
    have p1032 : page 1032 = true := by decide +kernel
    have p1033 : page 1033 = true := by decide +kernel
    have p1034 : page 1034 = true := by decide +kernel
    have p1035 : page 1035 = true := by decide +kernel
    have p1036 : page 1036 = true := by decide +kernel
    have p1037 : page 1037 = true := by decide +kernel
    have p1038 : page 1038 = true := by decide +kernel
    have p1039 : page 1039 = true := by decide +kernel
    have p1040 : page 1040 = true := by decide +kernel
    have p1041 : page 1041 = true := by decide +kernel
    have p1042 : page 1042 = true := by decide +kernel
    have p1043 : page 1043 = true := by decide +kernel
    have p1044 : page 1044 = true := by decide +kernel
    have p1045 : page 1045 = true := by decide +kernel
    have p1046 : page 1046 = true := by decide +kernel
    have p1047 : page 1047 = true := by decide +kernel
    have p1048 : page 1048 = true := by decide +kernel
    have p1049 : page 1049 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 1025 p1025) (glue (leaf 1026 p1026) (leaf 1027 p1027))) (glue (leaf 1028 p1028) (glue (leaf 1029 p1029) (leaf 1030 p1030)))) (glue (glue (leaf 1031 p1031) (glue (leaf 1032 p1032) (leaf 1033 p1033))) (glue (leaf 1034 p1034) (glue (leaf 1035 p1035) (leaf 1036 p1036))))) (glue (glue (glue (leaf 1037 p1037) (glue (leaf 1038 p1038) (leaf 1039 p1039))) (glue (leaf 1040 p1040) (glue (leaf 1041 p1041) (leaf 1042 p1042)))) (glue (glue (leaf 1043 p1043) (glue (leaf 1044 p1044) (leaf 1045 p1045))) (glue (glue (leaf 1046 p1046) (leaf 1047 p1047)) (glue (leaf 1048 p1048) (leaf 1049 p1049))))))
  -- Half-base residues 105000 through 107499.
  have g1050 : Span 1050 1075 := by
    have p1050 : page 1050 = true := by decide +kernel
    have p1051 : page 1051 = true := by decide +kernel
    have p1052 : page 1052 = true := by decide +kernel
    have p1053 : page 1053 = true := by decide +kernel
    have p1054 : page 1054 = true := by decide +kernel
    have p1055 : page 1055 = true := by decide +kernel
    have p1056 : page 1056 = true := by decide +kernel
    have p1057 : page 1057 = true := by decide +kernel
    have p1058 : page 1058 = true := by decide +kernel
    have p1059 : page 1059 = true := by decide +kernel
    have p1060 : page 1060 = true := by decide +kernel
    have p1061 : page 1061 = true := by decide +kernel
    have p1062 : page 1062 = true := by decide +kernel
    have p1063 : page 1063 = true := by decide +kernel
    have p1064 : page 1064 = true := by decide +kernel
    have p1065 : page 1065 = true := by decide +kernel
    have p1066 : page 1066 = true := by decide +kernel
    have p1067 : page 1067 = true := by decide +kernel
    have p1068 : page 1068 = true := by decide +kernel
    have p1069 : page 1069 = true := by decide +kernel
    have p1070 : page 1070 = true := by decide +kernel
    have p1071 : page 1071 = true := by decide +kernel
    have p1072 : page 1072 = true := by decide +kernel
    have p1073 : page 1073 = true := by decide +kernel
    have p1074 : page 1074 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 1050 p1050) (glue (leaf 1051 p1051) (leaf 1052 p1052))) (glue (leaf 1053 p1053) (glue (leaf 1054 p1054) (leaf 1055 p1055)))) (glue (glue (leaf 1056 p1056) (glue (leaf 1057 p1057) (leaf 1058 p1058))) (glue (leaf 1059 p1059) (glue (leaf 1060 p1060) (leaf 1061 p1061))))) (glue (glue (glue (leaf 1062 p1062) (glue (leaf 1063 p1063) (leaf 1064 p1064))) (glue (leaf 1065 p1065) (glue (leaf 1066 p1066) (leaf 1067 p1067)))) (glue (glue (leaf 1068 p1068) (glue (leaf 1069 p1069) (leaf 1070 p1070))) (glue (glue (leaf 1071 p1071) (leaf 1072 p1072)) (glue (leaf 1073 p1073) (leaf 1074 p1074))))))
  -- Half-base residues 107500 through 109999.
  have g1075 : Span 1075 1100 := by
    have p1075 : page 1075 = true := by decide +kernel
    have p1076 : page 1076 = true := by decide +kernel
    have p1077 : page 1077 = true := by decide +kernel
    have p1078 : page 1078 = true := by decide +kernel
    have p1079 : page 1079 = true := by decide +kernel
    have p1080 : page 1080 = true := by decide +kernel
    have p1081 : page 1081 = true := by decide +kernel
    have p1082 : page 1082 = true := by decide +kernel
    have p1083 : page 1083 = true := by decide +kernel
    have p1084 : page 1084 = true := by decide +kernel
    have p1085 : page 1085 = true := by decide +kernel
    have p1086 : page 1086 = true := by decide +kernel
    have p1087 : page 1087 = true := by decide +kernel
    have p1088 : page 1088 = true := by decide +kernel
    have p1089 : page 1089 = true := by decide +kernel
    have p1090 : page 1090 = true := by decide +kernel
    have p1091 : page 1091 = true := by decide +kernel
    have p1092 : page 1092 = true := by decide +kernel
    have p1093 : page 1093 = true := by decide +kernel
    have p1094 : page 1094 = true := by decide +kernel
    have p1095 : page 1095 = true := by decide +kernel
    have p1096 : page 1096 = true := by decide +kernel
    have p1097 : page 1097 = true := by decide +kernel
    have p1098 : page 1098 = true := by decide +kernel
    have p1099 : page 1099 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 1075 p1075) (glue (leaf 1076 p1076) (leaf 1077 p1077))) (glue (leaf 1078 p1078) (glue (leaf 1079 p1079) (leaf 1080 p1080)))) (glue (glue (leaf 1081 p1081) (glue (leaf 1082 p1082) (leaf 1083 p1083))) (glue (leaf 1084 p1084) (glue (leaf 1085 p1085) (leaf 1086 p1086))))) (glue (glue (glue (leaf 1087 p1087) (glue (leaf 1088 p1088) (leaf 1089 p1089))) (glue (leaf 1090 p1090) (glue (leaf 1091 p1091) (leaf 1092 p1092)))) (glue (glue (leaf 1093 p1093) (glue (leaf 1094 p1094) (leaf 1095 p1095))) (glue (glue (leaf 1096 p1096) (leaf 1097 p1097)) (glue (leaf 1098 p1098) (leaf 1099 p1099))))))
  -- Half-base residues 110000 through 112499.
  have g1100 : Span 1100 1125 := by
    have p1100 : page 1100 = true := by decide +kernel
    have p1101 : page 1101 = true := by decide +kernel
    have p1102 : page 1102 = true := by decide +kernel
    have p1103 : page 1103 = true := by decide +kernel
    have p1104 : page 1104 = true := by decide +kernel
    have p1105 : page 1105 = true := by decide +kernel
    have p1106 : page 1106 = true := by decide +kernel
    have p1107 : page 1107 = true := by decide +kernel
    have p1108 : page 1108 = true := by decide +kernel
    have p1109 : page 1109 = true := by decide +kernel
    have p1110 : page 1110 = true := by decide +kernel
    have p1111 : page 1111 = true := by decide +kernel
    have p1112 : page 1112 = true := by decide +kernel
    have p1113 : page 1113 = true := by decide +kernel
    have p1114 : page 1114 = true := by decide +kernel
    have p1115 : page 1115 = true := by decide +kernel
    have p1116 : page 1116 = true := by decide +kernel
    have p1117 : page 1117 = true := by decide +kernel
    have p1118 : page 1118 = true := by decide +kernel
    have p1119 : page 1119 = true := by decide +kernel
    have p1120 : page 1120 = true := by decide +kernel
    have p1121 : page 1121 = true := by decide +kernel
    have p1122 : page 1122 = true := by decide +kernel
    have p1123 : page 1123 = true := by decide +kernel
    have p1124 : page 1124 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 1100 p1100) (glue (leaf 1101 p1101) (leaf 1102 p1102))) (glue (leaf 1103 p1103) (glue (leaf 1104 p1104) (leaf 1105 p1105)))) (glue (glue (leaf 1106 p1106) (glue (leaf 1107 p1107) (leaf 1108 p1108))) (glue (leaf 1109 p1109) (glue (leaf 1110 p1110) (leaf 1111 p1111))))) (glue (glue (glue (leaf 1112 p1112) (glue (leaf 1113 p1113) (leaf 1114 p1114))) (glue (leaf 1115 p1115) (glue (leaf 1116 p1116) (leaf 1117 p1117)))) (glue (glue (leaf 1118 p1118) (glue (leaf 1119 p1119) (leaf 1120 p1120))) (glue (glue (leaf 1121 p1121) (leaf 1122 p1122)) (glue (leaf 1123 p1123) (leaf 1124 p1124))))))
  -- Half-base residues 112500 through 114999.
  have g1125 : Span 1125 1150 := by
    have p1125 : page 1125 = true := by decide +kernel
    have p1126 : page 1126 = true := by decide +kernel
    have p1127 : page 1127 = true := by decide +kernel
    have p1128 : page 1128 = true := by decide +kernel
    have p1129 : page 1129 = true := by decide +kernel
    have p1130 : page 1130 = true := by decide +kernel
    have p1131 : page 1131 = true := by decide +kernel
    have p1132 : page 1132 = true := by decide +kernel
    have p1133 : page 1133 = true := by decide +kernel
    have p1134 : page 1134 = true := by decide +kernel
    have p1135 : page 1135 = true := by decide +kernel
    have p1136 : page 1136 = true := by decide +kernel
    have p1137 : page 1137 = true := by decide +kernel
    have p1138 : page 1138 = true := by decide +kernel
    have p1139 : page 1139 = true := by decide +kernel
    have p1140 : page 1140 = true := by decide +kernel
    have p1141 : page 1141 = true := by decide +kernel
    have p1142 : page 1142 = true := by decide +kernel
    have p1143 : page 1143 = true := by decide +kernel
    have p1144 : page 1144 = true := by decide +kernel
    have p1145 : page 1145 = true := by decide +kernel
    have p1146 : page 1146 = true := by decide +kernel
    have p1147 : page 1147 = true := by decide +kernel
    have p1148 : page 1148 = true := by decide +kernel
    have p1149 : page 1149 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 1125 p1125) (glue (leaf 1126 p1126) (leaf 1127 p1127))) (glue (leaf 1128 p1128) (glue (leaf 1129 p1129) (leaf 1130 p1130)))) (glue (glue (leaf 1131 p1131) (glue (leaf 1132 p1132) (leaf 1133 p1133))) (glue (leaf 1134 p1134) (glue (leaf 1135 p1135) (leaf 1136 p1136))))) (glue (glue (glue (leaf 1137 p1137) (glue (leaf 1138 p1138) (leaf 1139 p1139))) (glue (leaf 1140 p1140) (glue (leaf 1141 p1141) (leaf 1142 p1142)))) (glue (glue (leaf 1143 p1143) (glue (leaf 1144 p1144) (leaf 1145 p1145))) (glue (glue (leaf 1146 p1146) (leaf 1147 p1147)) (glue (leaf 1148 p1148) (leaf 1149 p1149))))))
  -- Half-base residues 115000 through 117499.
  have g1150 : Span 1150 1175 := by
    have p1150 : page 1150 = true := by decide +kernel
    have p1151 : page 1151 = true := by decide +kernel
    have p1152 : page 1152 = true := by decide +kernel
    have p1153 : page 1153 = true := by decide +kernel
    have p1154 : page 1154 = true := by decide +kernel
    have p1155 : page 1155 = true := by decide +kernel
    have p1156 : page 1156 = true := by decide +kernel
    have p1157 : page 1157 = true := by decide +kernel
    have p1158 : page 1158 = true := by decide +kernel
    have p1159 : page 1159 = true := by decide +kernel
    have p1160 : page 1160 = true := by decide +kernel
    have p1161 : page 1161 = true := by decide +kernel
    have p1162 : page 1162 = true := by decide +kernel
    have p1163 : page 1163 = true := by decide +kernel
    have p1164 : page 1164 = true := by decide +kernel
    have p1165 : page 1165 = true := by decide +kernel
    have p1166 : page 1166 = true := by decide +kernel
    have p1167 : page 1167 = true := by decide +kernel
    have p1168 : page 1168 = true := by decide +kernel
    have p1169 : page 1169 = true := by decide +kernel
    have p1170 : page 1170 = true := by decide +kernel
    have p1171 : page 1171 = true := by decide +kernel
    have p1172 : page 1172 = true := by decide +kernel
    have p1173 : page 1173 = true := by decide +kernel
    have p1174 : page 1174 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 1150 p1150) (glue (leaf 1151 p1151) (leaf 1152 p1152))) (glue (leaf 1153 p1153) (glue (leaf 1154 p1154) (leaf 1155 p1155)))) (glue (glue (leaf 1156 p1156) (glue (leaf 1157 p1157) (leaf 1158 p1158))) (glue (leaf 1159 p1159) (glue (leaf 1160 p1160) (leaf 1161 p1161))))) (glue (glue (glue (leaf 1162 p1162) (glue (leaf 1163 p1163) (leaf 1164 p1164))) (glue (leaf 1165 p1165) (glue (leaf 1166 p1166) (leaf 1167 p1167)))) (glue (glue (leaf 1168 p1168) (glue (leaf 1169 p1169) (leaf 1170 p1170))) (glue (glue (leaf 1171 p1171) (leaf 1172 p1172)) (glue (leaf 1173 p1173) (leaf 1174 p1174))))))
  -- Half-base residues 117500 through 119999.
  have g1175 : Span 1175 1200 := by
    have p1175 : page 1175 = true := by decide +kernel
    have p1176 : page 1176 = true := by decide +kernel
    have p1177 : page 1177 = true := by decide +kernel
    have p1178 : page 1178 = true := by decide +kernel
    have p1179 : page 1179 = true := by decide +kernel
    have p1180 : page 1180 = true := by decide +kernel
    have p1181 : page 1181 = true := by decide +kernel
    have p1182 : page 1182 = true := by decide +kernel
    have p1183 : page 1183 = true := by decide +kernel
    have p1184 : page 1184 = true := by decide +kernel
    have p1185 : page 1185 = true := by decide +kernel
    have p1186 : page 1186 = true := by decide +kernel
    have p1187 : page 1187 = true := by decide +kernel
    have p1188 : page 1188 = true := by decide +kernel
    have p1189 : page 1189 = true := by decide +kernel
    have p1190 : page 1190 = true := by decide +kernel
    have p1191 : page 1191 = true := by decide +kernel
    have p1192 : page 1192 = true := by decide +kernel
    have p1193 : page 1193 = true := by decide +kernel
    have p1194 : page 1194 = true := by decide +kernel
    have p1195 : page 1195 = true := by decide +kernel
    have p1196 : page 1196 = true := by decide +kernel
    have p1197 : page 1197 = true := by decide +kernel
    have p1198 : page 1198 = true := by decide +kernel
    have p1199 : page 1199 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 1175 p1175) (glue (leaf 1176 p1176) (leaf 1177 p1177))) (glue (leaf 1178 p1178) (glue (leaf 1179 p1179) (leaf 1180 p1180)))) (glue (glue (leaf 1181 p1181) (glue (leaf 1182 p1182) (leaf 1183 p1183))) (glue (leaf 1184 p1184) (glue (leaf 1185 p1185) (leaf 1186 p1186))))) (glue (glue (glue (leaf 1187 p1187) (glue (leaf 1188 p1188) (leaf 1189 p1189))) (glue (leaf 1190 p1190) (glue (leaf 1191 p1191) (leaf 1192 p1192)))) (glue (glue (leaf 1193 p1193) (glue (leaf 1194 p1194) (leaf 1195 p1195))) (glue (glue (leaf 1196 p1196) (leaf 1197 p1197)) (glue (leaf 1198 p1198) (leaf 1199 p1199))))))
  -- Half-base residues 120000 through 122499.
  have g1200 : Span 1200 1225 := by
    have p1200 : page 1200 = true := by decide +kernel
    have p1201 : page 1201 = true := by decide +kernel
    have p1202 : page 1202 = true := by decide +kernel
    have p1203 : page 1203 = true := by decide +kernel
    have p1204 : page 1204 = true := by decide +kernel
    have p1205 : page 1205 = true := by decide +kernel
    have p1206 : page 1206 = true := by decide +kernel
    have p1207 : page 1207 = true := by decide +kernel
    have p1208 : page 1208 = true := by decide +kernel
    have p1209 : page 1209 = true := by decide +kernel
    have p1210 : page 1210 = true := by decide +kernel
    have p1211 : page 1211 = true := by decide +kernel
    have p1212 : page 1212 = true := by decide +kernel
    have p1213 : page 1213 = true := by decide +kernel
    have p1214 : page 1214 = true := by decide +kernel
    have p1215 : page 1215 = true := by decide +kernel
    have p1216 : page 1216 = true := by decide +kernel
    have p1217 : page 1217 = true := by decide +kernel
    have p1218 : page 1218 = true := by decide +kernel
    have p1219 : page 1219 = true := by decide +kernel
    have p1220 : page 1220 = true := by decide +kernel
    have p1221 : page 1221 = true := by decide +kernel
    have p1222 : page 1222 = true := by decide +kernel
    have p1223 : page 1223 = true := by decide +kernel
    have p1224 : page 1224 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 1200 p1200) (glue (leaf 1201 p1201) (leaf 1202 p1202))) (glue (leaf 1203 p1203) (glue (leaf 1204 p1204) (leaf 1205 p1205)))) (glue (glue (leaf 1206 p1206) (glue (leaf 1207 p1207) (leaf 1208 p1208))) (glue (leaf 1209 p1209) (glue (leaf 1210 p1210) (leaf 1211 p1211))))) (glue (glue (glue (leaf 1212 p1212) (glue (leaf 1213 p1213) (leaf 1214 p1214))) (glue (leaf 1215 p1215) (glue (leaf 1216 p1216) (leaf 1217 p1217)))) (glue (glue (leaf 1218 p1218) (glue (leaf 1219 p1219) (leaf 1220 p1220))) (glue (glue (leaf 1221 p1221) (leaf 1222 p1222)) (glue (leaf 1223 p1223) (leaf 1224 p1224))))))
  -- Half-base residues 122500 through 124999.
  have g1225 : Span 1225 1250 := by
    have p1225 : page 1225 = true := by decide +kernel
    have p1226 : page 1226 = true := by decide +kernel
    have p1227 : page 1227 = true := by decide +kernel
    have p1228 : page 1228 = true := by decide +kernel
    have p1229 : page 1229 = true := by decide +kernel
    have p1230 : page 1230 = true := by decide +kernel
    have p1231 : page 1231 = true := by decide +kernel
    have p1232 : page 1232 = true := by decide +kernel
    have p1233 : page 1233 = true := by decide +kernel
    have p1234 : page 1234 = true := by decide +kernel
    have p1235 : page 1235 = true := by decide +kernel
    have p1236 : page 1236 = true := by decide +kernel
    have p1237 : page 1237 = true := by decide +kernel
    have p1238 : page 1238 = true := by decide +kernel
    have p1239 : page 1239 = true := by decide +kernel
    have p1240 : page 1240 = true := by decide +kernel
    have p1241 : page 1241 = true := by decide +kernel
    have p1242 : page 1242 = true := by decide +kernel
    have p1243 : page 1243 = true := by decide +kernel
    have p1244 : page 1244 = true := by decide +kernel
    have p1245 : page 1245 = true := by decide +kernel
    have p1246 : page 1246 = true := by decide +kernel
    have p1247 : page 1247 = true := by decide +kernel
    have p1248 : page 1248 = true := by decide +kernel
    have p1249 : page 1249 = true := by decide +kernel
    exact (glue (glue (glue (glue (leaf 1225 p1225) (glue (leaf 1226 p1226) (leaf 1227 p1227))) (glue (leaf 1228 p1228) (glue (leaf 1229 p1229) (leaf 1230 p1230)))) (glue (glue (leaf 1231 p1231) (glue (leaf 1232 p1232) (leaf 1233 p1233))) (glue (leaf 1234 p1234) (glue (leaf 1235 p1235) (leaf 1236 p1236))))) (glue (glue (glue (leaf 1237 p1237) (glue (leaf 1238 p1238) (leaf 1239 p1239))) (glue (leaf 1240 p1240) (glue (leaf 1241 p1241) (leaf 1242 p1242)))) (glue (glue (leaf 1243 p1243) (glue (leaf 1244 p1244) (leaf 1245 p1245))) (glue (glue (leaf 1246 p1246) (leaf 1247 p1247)) (glue (leaf 1248 p1248) (leaf 1249 p1249))))))
  exact (glue (glue (glue (glue g625 (glue g650 g675)) (glue g700 (glue g725 g750))) (glue (glue g775 (glue g800 g825)) (glue g850 (glue g875 g900)))) (glue (glue (glue g925 (glue g950 g975)) (glue g1000 (glue g1025 g1050))) (glue (glue g1075 (glue g1100 g1125)) (glue (glue g1150 g1175) (glue g1200 g1225)))))

theorem covered : Span 0 1250 :=
  (glue part0 part625)
-- End generated page proofs.

theorem sharp_bound (b : ℕ) (hb : 1 < b) (hu : b ≤ 10^9) :
    ∃ i < 191, 0 < b^40 / 10^i ∧ b^40 / 10^i % 10 = 0 :=
  actual_zero covered b hb hu

end FortyBlocks

theorem OMA.solution : OMA.R_OeisA103662_conjecture_variants_a_40_R1_H2_R2_H2_R1.H1 :=
  FortyBlocks.finish FortyBlocks.covered
