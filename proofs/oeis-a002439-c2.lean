import OMAStatements.S_oeis_a002439_c2

open OMA.S_oeis_a002439_c2 Finset

namespace GlaisherCounterexample

abbrev R := ZMod 15625

/- 对任意多项式，用有限几何和消去相邻两项之间的差分。 -/
def partialSum (k : ℕ) (f : ℤ → ℤ) (x : ℤ) : ℤ :=
  ∑ j ∈ range (k + 1), (-1 : ℤ)^j * 2^(k-j) * ((fwdDiff (1 : ℤ))^[j] f) x

lemma extendSum (k : ℕ) (f : ℤ → ℤ) (x : ℤ) :
    partialSum (k+1) f x = 2 * partialSum k f x +
      (-1 : ℤ)^(k+1) * ((fwdDiff (1 : ℤ))^[k+1] f) x := by
  unfold partialSum
  rw [sum_range_succ, mul_sum, Nat.sub_self, pow_zero, mul_one]
  congr 1
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  rw [show k+1-j = k-j+1 by omega, pow_succ]
  ring

lemma shiftSum (k : ℕ) (f : ℤ → ℤ) (x : ℤ) :
    partialSum k f x + partialSum k f (x+1) =
      2^(k+1) * f x + (-1 : ℤ)^k * ((fwdDiff (1 : ℤ))^[k+1] f) x := by
  induction k with
  | zero => simp [partialSum, fwdDiff]; ring
  | succ k ih =>
    rw [extendSum, extendSum, Function.iterate_succ_apply' _ (k+1), fwdDiff,
      pow_succ 2 (k+1), pow_succ (-1 : ℤ) k]
    linear_combination 2 * ih

open Polynomial in
lemma shiftScaled (d : ℕ) (x : ℤ) :
    scaled d x + scaled d (x+1) = 2^(d+1) * (6*x+1)^d := by
  let P : ℤ[X] := (C 6 * X + 1)^d
  have hP : P.natDegree < d+1 := by
    have h : (C 6 * X + 1 : ℤ[X]).natDegree ≤ 1 := by
      apply (natDegree_add_le _ _).trans
      exact max_le (natDegree_mul_le.trans (by simp)) (by simp)
    exact Nat.lt_succ_of_le (natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left d h))
  have e : P.eval = fun t : ℤ => (6*t+1)^d := by funext t; simp [P]
  have hz := Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hP
  rw [e] at hz
  simpa only [scaled, partialSum, hz, Pi.zero_apply, mul_zero, add_zero] using
    shiftSum d (fun t : ℤ => (6*t+1)^d) x

lemma diffPeriod (d j : ℕ) (x : ℤ) :
    (((fwdDiff (1 : ℤ))^[j] (fun t : ℤ => (6*t+1)^d)) (x+15625) : R) =
    (((fwdDiff (1 : ℤ))^[j] (fun t : ℤ => (6*t+1)^d)) x : R) := by
  induction j generalizing x with
  | zero =>
    simp only [Function.iterate_zero_apply]
    push_cast
    rw [show (15625 : R) = 0 by decide, add_zero]
  | succ j ih =>
    rw [Function.iterate_succ_apply', fwdDiff]
    simp only [fwdDiff, Int.cast_sub, show x+15625+1 = x+1+15625 by ring, ih]

lemma scaledPeriod (d x : ℕ) : (scaled d ↑(x + 15625) : R) = (scaled d x : R) := by
  unfold scaled
  rw [Int.cast_sum, Int.cast_sum]
  apply sum_congr rfl
  intro j hj
  simp only [Int.cast_mul, Nat.cast_add, Nat.cast_ofNat, diffPeriod]

lemma phi : Nat.totient 15625 = 12500 := by
  rw [show (15625 : ℕ) = 5^(5+1 : ℕ) by decide, Nat.totient_prime_pow_succ (by decide)]
  decide

lemma unitPow (x : ℕ) (h : ¬ 5 ∣ x) : (x : R)^12500 = 1 := by
  have hc : Nat.Coprime x (5^6) :=
    (Nat.coprime_pow_right_iff (by decide : 0 < 6) x 5).2
      (((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h).symm)
  have hm : x ^ Nat.totient 15625 ≡ 1 [MOD 15625] := Nat.ModEq.pow_totient hc
  rw [phi] at hm
  simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm

lemma twoPow : (2 : R)^12506 = 64 := by
  have h : (2 : R)^12500 = 1 := by simpa only [Nat.cast_ofNat] using unitPow 2 (by decide)
  rw [show 12506 = 12500 + 6 by rfl, pow_add, h, one_mul]
  decide

/- 对单位，两个幂相等。对 5 的倍数，只需保留五次幂。 -/
def residue (x : ℕ) : R := if 5 ∣ x then -(x : R)^5 else 0

lemma residueEq (x : ℕ) : (x : R)^12505 - (x : R)^5 = residue x := by
  unfold residue
  split
  next h =>
    obtain ⟨y, rfl⟩ := h
    rw [show 12505 = 6 + 12499 by rfl, pow_add, Nat.cast_mul, Nat.cast_ofNat,
      mul_pow _ _ 6, show (5 : R)^6 = 0 by decide, zero_mul, zero_mul, zero_sub]
  next h =>
    rw [show 12505 = 12500 + 5 by rfl, pow_add, unitPow x h, one_mul, sub_self]

lemma stepFifth {A : Type} [CommRing A] (y : A) (h0 : (15625 : A) = 0) :
    (5*y+150)^5 = (5*y)^5 := by
  linear_combination (y^4 + 60*y^3 + 1800*y^2 + 27000*y + 162000) * 30 * h0

lemma residuePeriod (x : ℕ) : residue (x+150) = residue x := by
  unfold residue
  simp only [show (5 ∣ x+150) ↔ (5 ∣ x) by omega]
  split
  next h =>
    obtain ⟨y, rfl⟩ := h
    push_cast
    exact congrArg Neg.neg (stepFifth (y : R) (by decide))
  next => rfl

def delta (j : ℕ) : R := (scaled 12505 j : R) - (scaled 5 j : R)

lemma shiftMod (d j : ℕ) :
    (scaled d j : R) + (scaled d ↑(j+1) : R) = 2^(d+1) * (↑(6*j+1 : ℕ) : R)^d := by
  have h := congrArg (fun t : ℤ => (t : R)) (shiftScaled d j)
  push_cast at h ⊢
  exact h

lemma shiftDelta (j : ℕ) : delta j + delta (j+1) = 64 * residue (6*j+1) := by
  unfold delta
  rw [sub_add_sub_comm, shiftMod, shiftMod, ← residueEq, mul_sub]
  rw [show 12505 + 1 = 12506 by rfl, twoPow, show (2 : R)^(5+1) = 64 by decide]

lemma periodDelta (j : ℕ) : delta (j+15625) = delta j := by
  unfold delta
  rw [scaledPeriod, scaledPeriod]

/- 相隔 25 步的差每步变号，又有奇周期 15625，故为零。 -/
lemma shortPeriod (f : ℕ → R)
    (stepSum : ∀ j, f j + f (j+1) = 64 * residue (6*j+1))
    (period : ∀ j, f (j+15625) = f j) : f 25 = f 0 := by
  let e (j : ℕ) := f (j+25) - f j
  have step (j : ℕ) : e (j+1) = -e j := by
    have h := stepSum (j+25)
    rw [show 6*(j+25)+1 = 6*j+1+150 by omega, residuePeriod] at h
    dsimp [e]
    rw [show j+1+25 = j+25+1 by omega]
    linear_combination h - stepSum j
  have even (k : ℕ) : e (2*k) = e 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show 2*(k+1) = 2*k+1+1 by omega, step, step, neg_neg, ih]
  have h : e 15625 = -e 0 := (step (2*7812)).trans (congrArg Neg.neg (even 7812))
  change f (25 + 15625) - f (0 + 15625) = -(f 25 - f 0) at h
  rw [period, period] at h
  have hn : (2 : R) * (f 25 - f 0) = 0 := by linear_combination h
  apply sub_eq_zero.mp
  calc
    _ = (7813 * 2 : R) * (f 25 - f 0) := by rw [show (7813 * 2 : R) = 1 by decide, one_mul]
    _ = 0 := by rw [mul_assoc, hn, mul_zero]

def alternating : ℕ → R
  | 0 => 0
  | k+1 => 64 * residue (6*k+1) - alternating k

lemma altEq (f : ℕ → R) (stepSum : ∀ j, f j + f (j+1) = 64 * residue (6*j+1))
    (k : ℕ) : alternating k = f k - (-1)^k * f 0 := by
  induction k with
  | zero => simp [alternating]
  | succ k ih =>
    rw [alternating, ih, ← stepSum, pow_succ]
    ring

lemma deltaValue : delta 0 + delta 0 = 6250 := by
  have h := altEq delta shiftDelta 25
  have delta25 := shortPeriod delta shiftDelta periodDelta
  rw [delta25, show (-1 : R)^25 = -1 by decide, neg_one_mul, sub_neg_eq_add] at h
  rw [← h]
  decide +kernel

lemma small : scaled 5 0 = -107584 := by
  norm_num [scaled, sum_range_succ, Function.iterate_succ_apply', fwdDiff]

lemma aTwo : a 2 = 1681 := by
  change (-1 : ℚ)^3 * (scaled 5 0 : ℚ) / 2^6 = 1681
  rw [small]
  norm_num

lemma rhsPower : (1681 : R)^3126 = 1681 := by
  decide +kernel

lemma clearDenom (s z : ℤ) (d m : ℕ)
    (h : -(s : ℚ) / 2^d - 1681^m = 15625 * (z : ℚ)) :
    -(s : R) = (15625 * (z : R) + 1681^m) * 2^d := by
  have hh := (div_eq_iff (by positivity : (2 : ℚ)^d ≠ 0)).mp (sub_eq_iff_eq_add.mp h)
  have he : -s = (15625 * z + 1681^m) * 2^d := by exact_mod_cast hh
  have hm := congrArg (fun t : ℤ => (t : R)) he
  push_cast at hm
  exact hm

lemma fromCongruence (n m : ℕ) (hn : Even n)
    (h : congruent 15625 (a n) (a 2 ^ m)) :
    -(scaled (2*n+1) 0 : R) = 1681^m * 2^(2*n+2) := by
  obtain ⟨z, hz⟩ := h
  rw [aTwo, a, pow_succ (-1 : ℚ), hn.neg_one_pow, one_mul, neg_one_mul,
    Nat.cast_ofNat] at hz
  have he := clearDenom _ _ _ _ hz
  rw [show (15625 : R) = 0 by decide, zero_mul, zero_add] at he
  exact he

lemma readDelta (s t : ℤ) (ht : t = -107584)
    (h : ((s : R) - (t : R)) + ((s : R) - (t : R)) = 6250) :
    -(s : R) = 4806 * 64 := by
  subst t
  have inv : (7813 : R) * 2 = 1 := by decide
  have he : (s : R) - ↑(-107584 : ℤ) = 7813 * 6250 := by
    rw [← h, ← two_mul, ← mul_assoc, inv, one_mul]
  rw [sub_eq_iff_eq_add.mp he]
  decide

lemma incompatible (s u v : R) (hu : u = 1681) (hv : v = 64)
    (h : -s = 4806 * 64) (h' : -s = u * v) : False := by
  rw [hu, hv, h] at h'
  exact (by decide : (4806 : R) * 64 ≠ 1681 * 64) h'

lemma counterexample : ¬ congruent 15625 (a 6252) (a 2 ^ 3126) := by
  intro hc
  have h := readDelta (scaled 12505 0) (scaled 5 0) small deltaValue
  have he := fromCongruence 6252 3126 ⟨3126, rfl⟩ hc
  rw [show (2 * 6252 + 1 : ℕ) = 12505 by decide,
      show (2 * 6252 + 2 : ℕ) = 12506 by decide] at he
  exact incompatible (scaled 12505 0) _ _ rhsPower twoPow h he

end GlaisherCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a002439_c2.main) := by
  intro h
  have h6 := h.2.2.2.2.2.2 5 3126 1 (by decide) (by decide) (by decide) (by decide)
  have hv : padicValNat 5 (3126 - 1) = 5 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact padicValNat.prime_pow 5
  rw [hv] at h6
  exact GlaisherCounterexample.counterexample h6
