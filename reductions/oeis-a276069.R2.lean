import OMAStatements.S_oeis_a276069

-- Reduction oeis-a276069.R2 of A276069: Zero terms of A276034.
-- Credit: @Cameron-Lyons

/-!
# A276069. Two one-sided sum problems for ternary bands

Write T = 3^e. If T < 2p < 3T, the partner of p in A274987 is
2T-p. Both numbers lie in the same band. Reflecting a pair at
its respective band centers changes the sign of the offset h.

* H1 uses two primes from the same band. Reflection extends its
  upper quarter to the entire interval [3T/4,5T/4] of indices.
* H2 uses adjacent bands. This gives the interval [5T/4,11T/4].
* H1 in the next band starts at 9T/4. The three closed intervals
  cover [T,3T], including the boundaries.

No logarithms or tests for membership in the OEIS sequences are
needed in the two remaining arithmetic assertions. Neither one
assumes a formula for any exceptional indices.

The initial range 1 ≤ n < 3^16 is discharged here. The least first
summand needed anywhere is bounded by 82351. Exactly one index
requires this limit, namely n = 14136982. The auxiliary certificate
proof verifies that all listed shifts are legal and that no position
is missed. The bit masks are evaluated with decide +kernel.
-/

-- OEIS A276069. Reflected primes in the same and adjacent ternary bands.
-- Source: https://oeis.org/A276069 and https://oeis.org/A276034.
-- The doubling pattern is adapted from @jiyongparkphysics in A087243.R3.
-- The initial segment is rechecked here, including the range covered earlier
-- by @ajghergich in A276069.R1.H1. No other reduction is imported.
namespace OMA.R_oeis_a276069_R2

open OMA.S_oeis_a276069

/-- The open band is stable under reflection about its center. Both
numbers therefore have the *same* power of three in the defining logarithm. -/
private theorem arc {e p : ℕ}
    (l : 3^e < 2*p) (u : 2*p < 3*(3^e))
    (a : p.Prime) (b : (2*3^e-p).Prime) :
    inA274987 p ∧ inA274987 (2*3^e-p) := by
  have hp : Nat.log 3 (2*p-1) = e := by
    apply Nat.log_eq_of_pow_le_of_lt_pow (by omega)
    rw [pow_succ, mul_comm]
    omega
  have hr : Nat.log 3 (2*(2*3^e-p)-1) = e := by
    apply Nat.log_eq_of_pow_le_of_lt_pow (by omega)
    rw [pow_succ, mul_comm]
    omega
  refine ⟨⟨a, ?_⟩, ⟨b, ?_⟩⟩
  · rw [hp]
    exact b
  · rw [hr, Nat.sub_sub_self (by omega : p ≤ 2 * 3^e)]
    exact a

/-- Sums from one band, only on the upper side of the center. -/
def H1 : Prop :=
  ∀ e : ℕ, 16 ≤ e →
    ∀ h : ℕ, 4*h ≤ 3^e →
      ∃ p q : ℕ, 3^e < 2*p ∧ 2*p < 3*3^e ∧ 3^e < 2*q ∧ 2*q < 3*3^e ∧
        p.Prime ∧ (2*3^e-p).Prime ∧ q.Prime ∧ (2*3^e-q).Prime ∧
        p+q = 2*(3^e+h)

/-- Sums from adjacent bands, again on just one side. -/
def H2 : Prop :=
  ∀ e : ℕ, 16 ≤ e →
    ∀ h : ℕ, 4*h ≤ 3*3^e →
      ∃ p q : ℕ, 3^e < 2*p ∧ 2*p < 3*3^e ∧ 3*3^e < 2*q ∧ 2*q < 9*3^e ∧
        p.Prime ∧ (2*3^e-p).Prime ∧ q.Prime ∧ (6*3^e-q).Prime ∧
        p+q = 2*(2*3^e+h)

theorem near (h : H1) {e n : ℕ} (he : 16 ≤ e)
    (l : 3*3^e ≤ 4*n) (u : 4*n ≤ 5*3^e) : HasDecomposition n := by
  obtain ⟨p,q,pl,pu,ql,qu,p1,p2,q1,q2,s⟩ := h e he ((n-3^e)+(3^e-n)) (by omega)
  have hp := arc pl pu p1 p2
  have hq := arc ql qu q1 q2
  by_cases le : n ≤ 3^e
  · exact ⟨_, _, hp.2, hq.2, by omega⟩
  · exact ⟨_, _, hp.1, hq.1, by omega⟩

private theorem between (h : H2) {e n : ℕ} (he : 16 ≤ e)
    (l : 5*3^e ≤ 4*n) (u : 4*n ≤ 11*3^e) : HasDecomposition n := by
  obtain ⟨p,q,pl,pu,ql,qu,p1,p2,q1,q2,s⟩ := h e he ((n-2*3^e)+(2*3^e-n)) (by omega)
  have hp := arc pl pu p1 p2
  have eq : 3^(e+1) = 3*3^e := by rw [pow_succ, mul_comm]
  have hq := arc (e := e+1) (p := q) (by rw [eq]; exact ql) (by rw [eq]; omega)
    q1 (by rw [eq, ← mul_assoc]; exact q2)
  rw [eq] at hq
  by_cases le : n ≤ 2*3^e
  · exact ⟨_, _, hp.2, hq.2, by omega⟩
  · exact ⟨_, _, hp.1, hq.1, by omega⟩

/-- The three closed intervals overlap at 5T/4 and 11T/4, T = 3^e. -/
private theorem large (a : H1) (b : H2) {n : ℕ} (hn : 3^16 ≤ n) :
    HasDecomposition n := by
  let e := Nat.log 3 n
  have he : 16 ≤ e := Nat.le_log_of_pow_le (by decide) hn
  have lo : 3^e ≤ n := Nat.pow_log_le_self 3 (by omega)
  have hi : n < 3^(e+1) := Nat.lt_pow_succ_log_self (by decide) n
  rw [pow_succ, mul_comm] at hi
  by_cases h : 4*n ≤ 5*3^e
  · exact near a he (by omega) h
  by_cases k : 4*n ≤ 11*3^e
  · exact between b he (by omega) k
  apply near a (e := e+1) (by omega) <;> rw [pow_succ, mul_comm (3^e)] <;> omega

/-- A factorial test for primality, valid when the trial cutoff is less
than the candidate but covers all possible small factors. -/
private theorem factorial_test {n b : ℕ} (hb : 1 < b) (lo : b < n) (hi : n < (b+1)^2) :
    Nat.gcd n (Nat.factorial b) = 1 ↔ n.Prime := by
  constructor
  · intro h
    by_contra hn
    have hp := Nat.minFac_prime (n := n) (by omega)
    have hs := Nat.minFac_sq_le_self (n := n) (by omega) hn
    have hd : n.minFac ≤ b := by
      by_contra! hlt
      exact (not_lt.mpr (le_trans (Nat.pow_le_pow_left hlt 2) hs)) hi
    have hg := Nat.dvd_gcd (Nat.minFac_dvd n) (hp.dvd_factorial.mpr hd)
    rw [h] at hg
    exact hp.ne_one (Nat.dvd_one.mp hg)
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (fun hd => (not_le.mpr lo) (hp.dvd_factorial.mp hd))

/-- Extract an index from the union of a family of bit sets. -/
private theorem union_bit (L : List ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (L.foldr (fun d z => f d ||| z) 0).testBit i = true ↔
      ∃ d ∈ L, (f d).testBit i = true := by
  induction L with
  | nil => simp
  | cons d L ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (h|⟨e, he, h⟩)
      · exact ⟨d, .inl rfl, h⟩
      · exact ⟨e, .inr he, h⟩
    · rintro ⟨e, rfl|he, h⟩
      · exact .inl h
      · exact .inr ⟨e, he, h⟩

/-- Every multiple in the initial length is marked.
Adapted from the doubling argument in A087243.R3 by @jiyongparkphysics. -/
private theorem periodic {p : ℕ} (k j : ℕ) (dv : p ∣ j) (bound : j < 2^k*p) :
    (Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*p))) k).testBit j = true := by
  induction k generalizing j with
  | zero =>
    simp only [pow_zero,one_mul] at bound
    have z : j = 0 := by
      by_contra ne
      exact (not_le.mpr bound) (Nat.le_of_dvd (Nat.zero_lt_of_ne_zero ne) dv)
    simp [z]
  | succ k ih =>
    change ((Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*p))) k) ||| ((Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*p))) k) <<< (2^k*p))).testBit j = true
    simp only [Nat.testBit_or, Bool.or_eq_true]
    by_cases hj : j < 2^k*p
    · exact Or.inl (ih j dv hj)
    · right
      have le : 2^k*p ≤ j := by omega
      simp only [Nat.testBit_shiftLeft, le, decide_true, Bool.true_and]
      apply ih (j-2^k*p) (Nat.dvd_sub dv (dvd_mul_left ..))
      rw [pow_succ,Nat.mul_right_comm] at bound
      omega

/-- On the row q = 2*(B+i)+1, both forbidden congruences (q ≡ 0 and
q ≡ 2T) can be sieved by translating the same periodic bit pattern. -/
private theorem translate {p a B i : ℕ} (hp : p.Prime) (h3 : 3 ≤ p)
    (hd : 2*(B+i)+1 ≡ 2*a [MOD p]) :
    p ∣ (B+(p+1)/2+p-a%p)%p+i := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod, ← Nat.dvd_iff_mod_eq_zero]
  have hl := Nat.mod_lt a hp.pos
  have ho := hp.eq_two_or_odd.resolve_left (by omega)
  have e : 2*(B+(p+1)/2+p-a%p+i) + 2*(a%p) = (2*(B+i)+1)+p*3 := by omega
  have hm : 2*(B+(p+1)/2+p-a%p+i) ≡ 0 [MOD p] := by
    apply Nat.ModEq.add_right_cancel' (2*(a%p))
    rw [e, zero_add]
    have t : p*3 ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)
    exact ((hd.add t).trans (by rw [add_zero]; exact ((Nat.mod_modEq a p).mul_left 2).symm))
  exact (hp.dvd_mul.mp (Nat.modEq_zero_iff_dvd.mp hm)).resolve_left
    (fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)

private theorem band_bit {span i B T : ℕ} (hi : i < span) (ht : T % 2 = 1)
    (h : (((1 <<< min span ((3*T+2)/4-B))-1 : ℕ) ^^^
      ((1 <<< min span ((T+2)/4-B))-1)).testBit i = true) :
    T < 2*(2*(B+i)+1) ∧ 2*(2*(B+i)+1) < 3*T := by
  simp only [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
    lt_min_iff, hi, true_and] at h
  by_cases a : i < (3*T+2)/4-B <;>
    by_cases b : i < (T+2)/4-B <;> simp only [a,b,decide_true,decide_false] at h <;>
    first | contradiction | omega

private theorem no_hit {span i z : ℕ} (hi : i < span)
    (h : (((1 <<< span)-1 : ℕ) ^^^ z).testBit i = true) :
    z.testBit i ≠ true := by
  intro e
  simp [Nat.testBit_xor, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one,hi,e] at h

private theorem mark_union (L : List ℕ) (cond : ℕ → Bool) (f : ℕ → ℕ) (i p : ℕ)
    (mem : p ∈ L) (on : cond p = true) (hit : (f p).testBit i = true) :
    (L.foldr (fun q z => if cond q then f q ||| z else z) 0).testBit i = true := by
  induction L with
  | nil => simp at mem
  | cons x L ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp mem with rfl|mem
    · rw [if_pos on, Nat.testBit_or, hit, Bool.true_or]
    · have it := ih mem
      split
      · rw [Nat.testBit_or, it, Bool.or_true]
      · exact it

private theorem mask_cover {x i n : ℕ} (ok : x &&& ((1 <<< n)-1) = (1 <<< n)-1)
    (hi : i < n) : x.testBit i = true := by
  have g := congrArg (fun z : ℕ => z.testBit i) ok
  simpa only [Nat.testBit_and, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one,hi,decide_true,Bool.and_true] using g

private theorem single_bit {j i : ℕ} (h : ((1 : ℕ) <<< j).testBit i = true) :
    j = i := by
  rwa [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem certificate (factors shifts : List ℕ) (packed : ℕ) :
    let width : ℕ := 250000
    let span := width + 41176
    let period (p k : ℕ) : ℕ :=
      Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*p))) k
    let stripe (p : ℕ) := period p (((span+p)/p).log2+1)
    let lo (T : ℕ) : ℕ := (T+2)/4
    let strike (B a : ℕ) : ℕ :=
      factors.foldr (fun p z =>
        if Nat.ble (p*p) (6*(B+span)) then
          (stripe p >>> ((B+(p+1)/2+p-a%p)%p)) ||| z
        else z) 0
    let ones (x : ℕ) : ℕ := (1 <<< x)-1
    let zone (B e : ℕ) :=
      let T := 3^e
      let L := min span (lo T-B)
      let R := min span (lo (3*T)-B)
      if Nat.ble R L then 0 else
        ((ones R ^^^ ones L) &&& (ones span ^^^ strike B T))
    let good (B : ℕ) :=
      ((List.range 19).foldr (fun e u => zone B e ||| u) 0) &&& (ones span ^^^ strike B 0)
    let cover (B : ℕ) :=
      let h := good B
      shifts.foldr (fun d z => (h >>> (41176-d)) ||| z) 0
    let special (b : ℕ) : ℕ := if Nat.beq b 56 then 1 <<< 77806 else 0
    let test (b : ℕ) : Bool :=
      Nat.beq ((cover (18000+b*width) ||| special b) &&& ones width) (ones width)
    let small (n : ℕ) : Bool :=
      if n ≤ 25 then decide n.Prime
      else if n ≤ 600 then Nat.beq (Nat.gcd n (Nat.factorial 25)) 1
      else Nat.beq (Nat.gcd n (Nat.factorial 600)) 1
    let part (p : ℕ) : Bool := small p && small (2*3^Nat.log 3 (2*p-1)-p)
    let mask := shifts.foldr (fun d z => (1 <<< (d-1)) ||| z) 0
    let sums := shifts.foldr (fun d z => (mask <<< d) ||| z) 0
    let holes : List ℕ := [1, 2, 16, 26, 64, 97, 107, 122, 146, 167, 194, 391, 451, 496, 707, 856, 958]
    let expected := holes.foldr (fun u z => (1 <<< u) ||| z) 0
    let valid (d : ℕ) : Bool := (Nat.ble 1 d && Nat.ble d 41175) && part (2*d-1)
    let seed (p : ℕ) : Bool := !(Nat.ble 3 p && small p) || packed.testBit p
    let none (n : ℕ) : Bool :=
      (List.range (2*n+1)).all (fun p => !(part p && part (2*n-p)))
    factors.foldr (fun p z => 2^p ||| z) 0 = packed →
    (List.range 17).all (fun b => (List.range' (b*1000) 1000).all
        (fun p => !Nat.ble p 16200 || seed p)) = true →
    shifts.all valid = true →
    (sums ||| expected ||| 1) &&& ones 59176 = ones 59176 →
    holes.all none = true →
    (∀ b : ℕ, b < 172 → test b = true) →
    (inA274987 82351 ∧ inA274987 28191613 ∧ 82351 + 28191613 = 2 * (14136982 : ℕ)) →
    ∀ n : ℕ, n < 3^16 →
          (n ∈ ZeroIndices ↔ n ∈
            ({1, 2, 16, 26, 64, 97, 107, 122, 146, 167, 194, 391, 451, 496, 707, 856, 958} : Set ℕ)) ∧
          (0 < n → n ∉ ZeroIndices → n ≠ 14136982 →
            ∃ p q : ℕ, p < 82351 ∧ inA274987 p ∧ inA274987 q ∧ p+q = 2*n) := by
  intro width span period stripe lo strike ones zone good cover special test small part mask sums holes expected valid seed none
    hen hseed hshift hsum hnone hblock extremal
  have small_ok (n : ℕ) (h : n < 361201) : small n = true ↔ n.Prime := by
    unfold small
    split
    · exact decide_eq_true_iff
    split
    · rw [Nat.beq_eq]
      exact factorial_test (by decide) (by omega) (by norm_num; omega)
    · rw [Nat.beq_eq]
      exact factorial_test (by decide) (by omega) (by norm_num; omega)
  have part_ok (p : ℕ) (hp : p ≤ 82351) : part p = true ↔ inA274987 p := by
    have h : 3^(Nat.log 3 (2*p-1)) ≤ 2*p+1 := by
      by_cases ha : 2*p-1 = 0
      · simp [ha]
      · exact le_trans (Nat.pow_log_le_self 3 ha) (by omega)
    unfold part inA274987
    rw [Bool.and_eq_true, small_ok _ (by omega), small_ok _ (by omega)]
  have taps (d : ℕ) (hd : d ∈ shifts) : 1 ≤ d ∧ d ≤ 41175 ∧ inA274987 (2*d-1) := by
    have v := List.all_eq_true.mp hshift d hd
    simp only [valid, Bool.and_eq_true, Nat.ble_eq] at v
    exact ⟨v.1.1, v.1.2, (part_ok _ (by omega)).mp v.2⟩
  have complete (p : ℕ) (hp : p.Prime) (hl : 3 ≤ p) (hu : p ≤ 16200) :
      p ∈ factors := by
    have h := List.all_eq_true.mp hseed (p/1000) (List.mem_range.mpr (by omega))
    have h' := List.all_eq_true.mp h p (List.mem_range'.mpr ⟨p%1000, by omega, by omega⟩)
    have v : packed.testBit p = true := by
      have a : Nat.ble p 16200 = true := Nat.ble_eq.mpr hu
      have b : Nat.ble 3 p = true := Nat.ble_eq.mpr hl
      have c : small p = true := (small_ok p (by omega)).mpr hp
      simpa only [seed,a,b,c,Bool.and_self,Bool.not_true,Bool.false_or] using h'
    rw [← hen, union_bit factors (fun k => 2^k)] at v
    obtain ⟨k,hk,w⟩ := v
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at w
    exact w ▸ hk
  -- A surviving odd number has no possible least prime divisor below its
  -- square root. For a reflected number the same argument uses a = 3^e.
  have alive (B i a x : ℕ) (hi : i < span) (hu : B+span ≤ 43059176)
      (hx : 1 < x) (ho : x % 2 = 1) (hsize : x ≤ 6*(B+span))
      (hm : ∀ p : ℕ, p ∣ x → 2*(B+i)+1 ≡ 2*a [MOD p])
      (ok : (strike B a).testBit i ≠ true) : x.Prime := by
    by_contra h
    let p := x.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hd : p ∣ x := Nat.minFac_dvd x
    have h3 : 3 ≤ p := by
      have := hp.two_le
      by_contra! hle
      rw [show p = 2 from by omega] at hd
      omega
    have hsq : p^2 ≤ x := Nat.minFac_sq_le_self (by omega) h
    have hmax : p ≤ 16200 := by
      by_contra! high
      have := (Nat.pow_le_pow_left high 2).trans hsq
      norm_num at this
      omega
    apply ok
    apply mark_union factors (fun k => Nat.ble (k*k) (6*(B+span)))
      (fun k => stripe k >>> ((B+(k+1)/2+k-a%k)%k)) i p (complete p hp h3 hmax)
    · rw [Nat.ble_eq, ← sq]
      exact hsq.trans hsize
    rw [Nat.testBit_shiftRight]
    apply periodic (((span+p)/p).log2+1) _ (translate hp h3 (hm p hd))
    have ht : span+p < 2^(((span+p)/p).log2+1)*p :=
      Nat.lt_mul_of_div_lt Nat.lt_log2_self hp.pos
    have hrem := Nat.mod_lt (B+(p+1)/2+p-a%p) hp.pos
    exact lt_trans (by omega) ht
  have survivor (B i : ℕ) (hB : 18000 ≤ B) (hu : B+span ≤ 43059176)
      (hi : i < span) (ok : (good B).testBit i = true) :
      inA274987 (2*(B+i)+1) := by
    unfold good at ok
    rw [Nat.testBit_and, Bool.and_eq_true, union_bit (List.range 19) (zone B)] at ok
    obtain ⟨⟨e, _, hh⟩, hd⟩ := ok
    have hh' :
        ((ones (min span (lo (3*3^e)-B)) ^^^ ones (min span (lo (3^e)-B))) &&&
          (ones span ^^^ strike B (3^e))).testBit i = true := by
      simp only [zone] at hh
      split at hh
      · simp at hh
      · exact hh
    rw [Nat.testBit_and, Bool.and_eq_true] at hh'
    have he : 3^e % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by norm_num : Odd (3 : ℕ)))
    obtain ⟨l,u⟩ := band_bit hi he hh'.1
    have hq : (2*(B+i)+1).Prime := by
      apply alive B i 0 _ hi hu (by omega) (by omega) (by omega) _ (no_hit hi hd)
      intro p h
      exact Nat.modEq_zero_iff_dvd.mpr h
    have hr : (2*3^e-(2*(B+i)+1)).Prime := by
      apply alive B i (3^e) _ hi hu (by omega) (by omega) (by omega) _ (no_hit hi hh'.2)
      intro p h
      exact (Nat.modEq_iff_dvd' (by omega)).mpr h
    exact (arc l u hq hr).1
  have by_block (b i : ℕ) (hb : b < 172) (hi : i < width) :
      59176 + b*250000 + i ≠ 14136982 →
      ∃ p q : ℕ, p < 82351 ∧ inA274987 p ∧ inA274987 q ∧
        p+q = 2*(59176 + b*250000 + i) := by
    intro hne
    let B := 18000+b*width
    have hb' := hblock b hb
    unfold test at hb'
    rw [Nat.beq_eq] at hb'
    have hw : (cover B ||| special b).testBit i = true := mask_cover (n := width) hb' hi
    have hb'' : (cover B).testBit i = true := by
      rw [Nat.testBit_or, Bool.or_eq_true] at hw
      rcases hw with h|h
      · exact h
      unfold special at h
      split at h
      · rename_i hit
        rw [Nat.beq_eq] at hit
        have := single_bit h
        omega
      · simp at h
    change (shifts.foldr (fun d z => (good B >>> (41176-d)) ||| z) 0).testBit i = true at hb''
    rw [union_bit shifts (fun d => good B >>> (41176-d))] at hb''
    obtain ⟨d, hd, hit⟩ := hb''
    rw [Nat.testBit_shiftRight] at hit
    obtain ⟨ld, ud, pd⟩ := taps d hd
    have v := survivor B (41176-d+i) (by unfold B; omega)
      (by unfold B span width; omega) (by unfold span; omega) hit
    exact ⟨_, _, by omega, pd, v, by unfold B width; omega⟩
  have initial (n : ℕ) (hn : n < 59176) (hp : 0 < n) (hm : n ∉ holes) :
      ∃ p q : ℕ, p < 82351 ∧ inA274987 p ∧ inA274987 q ∧ p+q = 2*n := by
    have g : (sums ||| expected ||| 1).testBit n = true := mask_cover hsum hn
    rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true] at g
    rcases g with (g|g)|g
    · unfold sums at g
      rw [union_bit shifts (fun d => mask <<< d)] at g
      obtain ⟨d,hd,bit⟩ := g
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true,decide_eq_true_eq] at bit
      have sub := bit.2
      unfold mask at sub
      rw [union_bit shifts (fun r => 1 <<< (r-1))] at sub
      obtain ⟨r,hr,w⟩ := sub
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at w
      obtain ⟨ld, ud, pd⟩ := taps d hd
      obtain ⟨lr, _, pr⟩ := taps r hr
      exact ⟨_, _, by omega, pd, pr, by omega⟩
    · unfold expected at g
      rw [union_bit holes (fun r => 1 <<< r)] at g
      obtain ⟨r,hr,w⟩ := g
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at w
      exact False.elim (hm (w ▸ hr))
    · have h : ((2 : ℕ)^0).testBit n = true := g
      rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
      omega
  intro n hn
  have el : n ∈ holes ↔ n ∈
      ({1, 2, 16, 26, 64, 97, 107, 122, 146, 167, 194, 391, 451, 496, 707, 856, 958} : Set ℕ) := by
    simp only [holes,List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_insert_iff,Set.mem_singleton_iff]
  have below (hp : 0 < n) (hm : n ∉ holes) (hne : n ≠ 14136982) :
      ∃ p q : ℕ, p < 82351 ∧ inA274987 p ∧ inA274987 q ∧ p+q = 2*n := by
    by_cases hs : n < 59176
    · exact initial n hs hp hm
    have v := by_block ((n-59176)/250000) ((n-59176)%250000) (by omega)
      (by unfold width; omega)
    rw [show 59176 + (n-59176)/250000*250000 + (n-59176)%250000 = n by omega] at v
    exact v hne
  have event (hm : n ∈ holes) : n ∈ ZeroIndices := by
    have b : 0 < n ∧ n ≤ 958 := by
      simp only [holes,List.mem_cons,List.not_mem_nil,or_false] at hm
      omega
    refine ⟨b.1, ?_⟩
    rintro ⟨p,q,hp,hq,hs⟩
    have t := List.all_eq_true.mp hnone n hm
    unfold none at t
    have np := List.all_eq_true.mp t p (List.mem_range.mpr (by omega))
    have a := (part_ok p (by omega)).mpr hp
    have z := (part_ok q (by omega)).mpr hq
    simp only [show 2*n-p = q by omega, a,z,Bool.and_self,Bool.not_true] at np
    exact Bool.false_ne_true np
  refine ⟨?_, fun hp hneg hne => below hp (fun hm => hneg (event hm)) hne⟩
  rw [← el]
  refine ⟨?_,event⟩
  rintro ⟨hp,hneg⟩
  by_contra hm
  apply hneg
  by_cases he : n = 14136982
  · subst n
    exact ⟨_,_,extremal⟩
  obtain ⟨p,q,_,a,b,t⟩ := below hp hm he
  exact ⟨p,q,a,b,t⟩

/- The sole extremal index. The second summand in this check lies
entirely in the ternary band centered at 3^16. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem check_extreme :
    let small (n : ℕ) : Bool :=
      if n ≤ 25 then decide n.Prime
      else if n ≤ 600 then Nat.beq (Nat.gcd n (Nat.factorial 25)) 1
      else Nat.beq (Nat.gcd n (Nat.factorial 600)) 1
    let part (p : ℕ) : Bool := small p && small (2*3^Nat.log 3 (2*p-1)-p)
    let big (q : ℕ) := Nat.beq (Nat.gcd q (Nat.factorial 8000)) 1
    let matchQ (q : ℕ) := big q && big (86093442-q)
    (part 82351 && matchQ 28191613) = true →
    (List.range 83).all (fun b => (List.range' (1000*b) 1000).all (fun p =>
      !(Nat.blt p 82351 && part p && matchQ (28273964-p)))) = true →
    inA274987 82351 ∧ inA274987 28191613 ∧ 82351 + 28191613 = 2 * (14136982 : ℕ) ∧
      ∀ p q : ℕ, inA274987 p → inA274987 q → p+q = 2*14136982 → 82351 ≤ p := by
  intro small part big matchQ win lose
  have small_ok (n : ℕ) (h : n < 361201) : small n = true ↔ n.Prime := by
    unfold small
    split
    · exact decide_eq_true_iff
    split
    · rw [Nat.beq_eq]
      exact factorial_test (by decide) (by omega) (by norm_num; omega)
    · rw [Nat.beq_eq]
      exact factorial_test (by decide) (by omega) (by norm_num; omega)
  have part_ok (p : ℕ) (hp : p ≤ 82351) : part p = true ↔ inA274987 p := by
    have h : 3^(Nat.log 3 (2*p-1)) ≤ 2*p+1 := by
      by_cases ha : 2*p-1 = 0
      · simp [ha]
      · exact le_trans (Nat.pow_log_le_self 3 ha) (by omega)
    unfold part inA274987
    rw [Bool.and_eq_true, small_ok _ (by omega), small_ok _ (by omega)]
  have big_ok (n : ℕ) (l : 8000 < n) (u : n < 64000000) : big n = true ↔ n.Prime := by
    unfold big
    rw [Nat.beq_eq]
    exact factorial_test (by decide) l (by norm_num; omega)
  have right_ok (q : ℕ) (l : 28191613 ≤ q) (u : q ≤ 28273964) :
      matchQ q = true ↔ inA274987 q := by
    have logq : Nat.log 3 (2*q-1) = 16 := by
      apply Nat.log_eq_of_pow_le_of_lt_pow <;> norm_num <;> omega
    unfold matchQ inA274987
    rw [logq, Bool.and_eq_true, big_ok _ (by omega) (by omega), big_ok _ (by omega) (by omega)]
    rfl
  rw [Bool.and_eq_true] at win
  refine ⟨(part_ok _ le_rfl).mp win.1, (right_ok _ le_rfl (by decide)).mp win.2, by decide, ?_⟩
  intro p q hp hq hs
  by_contra! low
  have h := List.all_eq_true.mp lose (p/1000) (List.mem_range.mpr (by omega))
  have v := List.all_eq_true.mp h p (List.mem_range'.mpr ⟨p%1000,by omega,by omega⟩)
  have p' := (part_ok _ low.le).mpr hp
  have q' := (right_ok q (by omega) (by omega)).mpr hq
  rw [show 28273964-p=q by omega, Nat.blt_eq.mpr low, p', q'] at v
  exact Bool.false_ne_true v


set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem extreme :
    inA274987 82351 ∧ inA274987 28191613 ∧ 82351 + 28191613 = 2 * (14136982 : ℕ) ∧
      ∀ p q : ℕ, inA274987 p → inA274987 q → p+q = 2*14136982 → 82351 ≤ p := by
  refine check_extreme (by decide +kernel) ?_
  apply List.all_eq_true.mpr
  intro b hb
  have h := List.mem_range.mp hb
  interval_cases b <;> decide +kernel

/- A complete finite proof. The literals below are trial divisors, a list of
half-indices d of permitted primes 2d-1, and a bit map of the trial divisors.
All three inputs are checked. No claim that d runs through all such primes
is needed. Each of the 172 wide blocks is verified by the kernel. -/
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem finite_range :
    ∀ n : ℕ, n < 3^16 →
          (n ∈ ZeroIndices ↔ n ∈
            ({1, 2, 16, 26, 64, 97, 107, 122, 146, 167, 194, 391, 451, 496, 707, 856, 958} : Set ℕ)) ∧
          (0 < n → n ∉ ZeroIndices → n ≠ 14136982 →
            ∃ p q : ℕ, p < 82351 ∧ inA274987 p ∧ inA274987 q ∧ p+q = 2*n) := by
  let factors : List ℕ :=
    ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661] ++
     [673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523] ++
     [1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437] ++
     [2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433] ++
     [3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421] ++
     [4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449] ++
     [5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481] ++
     [6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573] ++
     [7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681] ++
     [8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739] ++
     [9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973, 10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463, 10477, 10487, 10499, 10501, 10513, 10529, 10531, 10559, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651, 10657, 10663, 10667, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861] ++
     [10867, 10883, 10889, 10891, 10903, 10909, 10937, 10939, 10949, 10957, 10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093, 11113, 11117, 11119, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251, 11257, 11261, 11273, 11279, 11287, 11299, 11311, 11317, 11321, 11329, 11351, 11353, 11369, 11383, 11393, 11399, 11411, 11423, 11437, 11443, 11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593, 11597, 11617, 11621, 11633, 11657, 11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743, 11777, 11779, 11783, 11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897, 11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007, 12011, 12037] ++
     [12041, 12043, 12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157, 12161, 12163, 12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281, 12289, 12301, 12323, 12329, 12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433, 12437, 12451, 12457, 12473, 12479, 12487, 12491, 12497, 12503, 12511, 12517, 12527, 12539, 12541, 12547, 12553, 12569, 12577, 12583, 12589, 12601, 12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703, 12713, 12721, 12739, 12743, 12757, 12763, 12781, 12791, 12799, 12809, 12821, 12823, 12829, 12841, 12853, 12889, 12893, 12899, 12907, 12911, 12917, 12919, 12923, 12941, 12953, 12959, 12967, 12973, 12979, 12983, 13001, 13003, 13007, 13009, 13033, 13037, 13043, 13049, 13063, 13093, 13099, 13103, 13109, 13121] ++
     [13127, 13147, 13151, 13159, 13163, 13171, 13177, 13183, 13187, 13217, 13219, 13229, 13241, 13249, 13259, 13267, 13291, 13297, 13309, 13313, 13327, 13331, 13337, 13339, 13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441, 13451, 13457, 13463, 13469, 13477, 13487, 13499, 13513, 13523, 13537, 13553, 13567, 13577, 13591, 13597, 13613, 13619, 13627, 13633, 13649, 13669, 13679, 13681, 13687, 13691, 13693, 13697, 13709, 13711, 13721, 13723, 13729, 13751, 13757, 13759, 13763, 13781, 13789, 13799, 13807, 13829, 13831, 13841, 13859, 13873, 13877, 13879, 13883, 13901, 13903, 13907, 13913, 13921, 13931, 13933, 13963, 13967, 13997, 13999, 14009, 14011, 14029, 14033, 14051, 14057, 14071, 14081, 14083, 14087, 14107, 14143, 14149, 14153, 14159, 14173, 14177, 14197, 14207, 14221, 14243, 14249, 14251, 14281, 14293, 14303, 14321, 14323, 14327] ++
     [14341, 14347, 14369, 14387, 14389, 14401, 14407, 14411, 14419, 14423, 14431, 14437, 14447, 14449, 14461, 14479, 14489, 14503, 14519, 14533, 14537, 14543, 14549, 14551, 14557, 14561, 14563, 14591, 14593, 14621, 14627, 14629, 14633, 14639, 14653, 14657, 14669, 14683, 14699, 14713, 14717, 14723, 14731, 14737, 14741, 14747, 14753, 14759, 14767, 14771, 14779, 14783, 14797, 14813, 14821, 14827, 14831, 14843, 14851, 14867, 14869, 14879, 14887, 14891, 14897, 14923, 14929, 14939, 14947, 14951, 14957, 14969, 14983, 15013, 15017, 15031, 15053, 15061, 15073, 15077, 15083, 15091, 15101, 15107, 15121, 15131, 15137, 15139, 15149, 15161, 15173, 15187, 15193, 15199, 15217, 15227, 15233, 15241, 15259, 15263, 15269, 15271, 15277, 15287, 15289, 15299, 15307, 15313, 15319, 15329, 15331, 15349, 15359, 15361, 15373, 15377, 15383, 15391, 15401, 15413] ++
     [15427, 15439, 15443, 15451, 15461, 15467, 15473, 15493, 15497, 15511, 15527, 15541, 15551, 15559, 15569, 15581, 15583, 15601, 15607, 15619, 15629, 15641, 15643, 15647, 15649, 15661, 15667, 15671, 15679, 15683, 15727, 15731, 15733, 15737, 15739, 15749, 15761, 15767, 15773, 15787, 15791, 15797, 15803, 15809, 15817, 15823, 15859, 15877, 15881, 15887, 15889, 15901, 15907, 15913, 15919, 15923, 15937, 15959, 15971, 15973, 15991, 16001, 16007, 16033, 16057, 16061, 16063, 16067, 16069, 16073, 16087, 16091, 16097, 16103, 16111, 16127, 16139, 16141, 16183, 16187, 16189, 16193])
  let shifts : List ℕ :=
    ([2, 3, 4, 6, 7, 9, 12, 16, 19, 27, 30, 31, 37, 40, 42, 45, 51, 52, 55, 64, 69, 70, 75, 87, 90, 97, 112, 115, 129, 132, 147, 154, 157, 169, 174, 175, 180, 184, 195, 199, 205, 210, 220, 225, 231, 234, 244, 246, 261, 274, 286, 289, 300, 301, 310, 316, 324, 331, 351, 360, 370, 379, 399, 406, 414, 420, 429, 430, 441, 444, 456, 469, 484, 486, 496, 499, 505, 510, 520, 525, 531, 535, 546, 552, 559, 562, 577, 586, 594, 597, 619, 646, 654, 687, 724, 736, 744, 762, 766, 786, 792, 799, 804, 811, 832, 834, 849, 871, 877, 892, 912, 916, 936, 951, 954, 967, 976, 997, 999, 1002] ++
     [1009, 1014, 1032, 1041, 1044, 1066, 1069, 1077, 1081, 1107, 1111, 1119, 1122, 1144, 1147, 1156, 1174, 1179, 1186, 1189, 1191, 1212, 1221, 1234, 1237, 1252, 1272, 1276, 1296, 1311, 1317, 1339, 1354, 1356, 1377, 1384, 1389, 1396, 1402, 1422, 1426, 1444, 1452, 1464, 1501, 1534, 1542, 1569, 1591, 1594, 1602, 1611, 1626, 1629, 1636, 1660, 1666, 1687, 1695, 1717, 1731, 1746, 1750, 1786, 1792, 1816, 1822, 1830, 1846, 1851, 1855, 1860, 1890, 1902, 1941, 1960, 1962, 1995, 2007, 2010, 2037, 2040, 2047, 2056, 2077, 2080, 2115, 2130, 2131, 2137, 2142, 2170, 2196, 2205, 2212, 2221, 2241, 2247, 2257, 2262, 2275, 2292, 2311, 2340, 2346, 2352, 2367, 2380, 2397, 2416, 2445, 2452, 2466, 2472, 2476, 2500, 2506, 2511, 2557, 2586] ++
     [2595, 2641, 2667, 2691, 2700, 2710, 2716, 2721, 2725, 2740, 2742, 2751, 2760, 2766, 2782, 2787, 2791, 2812, 2821, 2845, 2856, 2896, 2901, 2907, 2920, 2935, 2940, 2952, 3022, 3027, 3040, 3061, 3066, 3076, 3082, 3087, 3106, 3150, 3165, 3172, 3180, 3181, 3195, 3211, 3225, 3235, 3276, 3277, 3285, 3286, 3327, 3337, 3351, 3367, 3381, 3382, 3390, 3397, 3412, 3456, 3475, 3480, 3486, 3496, 3501, 3522, 3535, 3540, 3610, 3622, 3627, 3642, 3655, 3661, 3666, 3706, 3717, 3741, 3750, 3771, 3775, 3780, 3796, 3802, 3811, 3820, 3822, 3837, 3841, 3846, 3852, 3862, 3871, 3895, 3921, 3967, 3976, 4005, 4051, 4056, 4062, 4086, 4090, 4096, 4110, 4117, 4146, 4165, 4182, 4195, 4210, 4216, 4222, 4251, 4270, 4287, 4300, 4305, 4315, 4321] ++
     [4341, 4350, 4357, 4366, 4392, 4420, 4425, 4431, 4432, 4447, 4482, 4485, 4506, 4515, 4522, 4525, 4552, 4555, 4567, 4600, 4602, 4621, 4660, 4672, 4702, 4707, 4711, 4716, 4732, 4740, 4746, 4770, 4776, 4812, 4816, 4831, 4845, 4867, 4875, 4896, 4902, 4942, 4962, 4965, 4984, 5020, 5035, 5040, 5080, 5097, 5122, 5145, 5152, 5167, 5172, 5179, 5217, 5229, 5244, 5250, 5265, 5280, 5304, 5307, 5332, 5355, 5362, 5370, 5427, 5434, 5445, 5452, 5469, 5479, 5487, 5490, 5524, 5529, 5530, 5535, 5542, 5544, 5622, 5629, 5640, 5685, 5692, 5700, 5712, 5724, 5742, 5760, 5775, 5794, 5797, 5809, 5817, 5839, 5860, 5892, 5914, 5920, 5944, 5955, 5970, 5980, 5985, 6019, 6054, 6057, 6120, 6132, 6145, 6162, 6187, 6190, 6207, 6237, 6244, 6252] ++
     [6259, 6264, 6277, 6292, 6295, 6319, 6327, 6349, 6370, 6405, 6427, 6454, 6459, 6480, 6484, 6487, 6490, 6505, 6525, 6550, 6552, 6582, 6589, 6592, 6630, 6634, 6657, 6669, 6684, 6699, 6732, 6739, 6750, 6784, 6810, 6817, 6825, 6844, 6847, 6855, 6862, 6879, 6882, 6895, 6915, 6952, 6957, 7000, 7005, 7029, 7089, 7099, 7125, 7147, 7194, 7195, 7212, 7224, 7225, 7245, 7260, 7279, 7317, 7329, 7335, 7342, 7434, 7449, 7462, 7474, 7569, 7594, 7617, 7630, 7632, 7635, 7645, 7680, 7687, 7734, 7737, 7747, 7749, 7810, 7824, 7840, 7867, 7869, 7870, 7884, 7887, 7902, 7905, 7909, 7954, 7960, 8017, 8035, 8037, 8044, 8049, 8070, 8097, 8112, 8125, 8134, 8170, 8175, 8182, 8325, 8329, 8365, 8374, 8412, 8442, 8547, 8554, 8569, 8604, 8605] ++
     [8629, 8647, 8650, 8664, 8695, 8790, 8800, 8805, 8814, 8842, 8875, 8895, 8904, 8919, 8932, 8980, 8994, 8995, 9022, 9024, 9025, 9045, 9049, 9060, 9109, 9112, 9154, 9177, 9214, 9247, 9259, 9297, 9309, 9387, 9402, 9430, 9480, 9487, 9505, 9507, 9535, 9540, 9592, 9610, 9619, 9625, 9630, 9660, 9687, 9694, 9702, 9709, 9715, 9724, 9739, 9777, 9802, 9882, 9907, 9945, 9960, 9969, 9975, 9982, 9990, 9997, 10024, 10054, 10059, 10065, 10074, 10092, 10144, 10149, 10177, 10179, 10197, 10204, 10254, 10282, 10297, 10375, 10387, 10425, 10437, 10470, 10507, 10530, 10572, 10575, 10624, 10635, 10639, 10659, 10660, 10662, 10689, 10690, 10704, 10752, 10765, 10780, 10789, 10809, 10842, 10870, 10879, 10884, 10894, 10989, 11020, 11034, 11037, 11055, 11079, 11080, 11115, 11130, 11137, 11242] ++
     [11272, 11310, 11319, 11355, 11359, 11502, 11509, 11514, 11550, 11559, 11572, 11587, 11614, 11635, 11640, 11647, 11649, 11667, 11724, 11730, 11775, 11779, 11782, 11797, 11800, 11814, 11815, 11817, 11844, 11860, 11874, 11935, 11937, 11947, 11950, 11997, 12004, 12039, 12049, 12052, 12054, 12067, 12090, 12115, 12210, 12222, 12235, 12250, 12342, 12349, 12355, 12367, 12405, 12424, 12439, 12459, 12460, 12472, 12489, 12490, 12537, 12559, 12585, 12595, 12655, 12679, 12684, 12727, 12732, 12769, 12789, 12802, 12805, 12822, 12829, 12837, 12840, 12859, 12867, 12874, 12900, 12934, 12945, 12952, 12985, 13000, 13015, 13027, 13050, 13054, 13092, 13095, 13102, 13132, 13134, 13159, 13179, 13194, 13197, 13200, 13204, 13225, 13230, 13257, 13279, 13314, 13335, 13357, 13365, 13389, 13392, 13407, 13420, 13425, 13432, 13440, 13447, 13477, 13494, 13497] ++
     [13522, 13539, 13552, 13564, 13627, 13630, 13665, 13699, 13704, 13714, 13729, 13740, 13764, 13770, 13792, 13824, 13845, 13867, 13875, 13887, 13890, 13909, 13924, 13942, 13960, 13972, 13984, 13992, 13999, 14044, 14055, 14062, 14140, 14142, 14149, 14154, 14155, 14160, 14194, 14197, 14205, 14215, 14232, 14239, 14250, 14257, 14314, 14322, 14329, 14352, 14377, 14380, 14404, 14419, 14434, 14440, 14455, 14467, 14505, 14512, 14517, 14532, 14539, 14562, 14587, 14604, 14644, 14649, 14664, 14700, 14719, 14722, 14742, 14800, 14815, 14836, 14880, 14881, 14919, 14961, 15015, 15046, 15049, 15069, 15070, 15091, 15094, 15106, 15174, 15214, 15225, 15234, 15235, 15255, 15270, 15279, 15280, 15336, 15339, 15391, 15409, 15421, 15456, 15475, 15489, 15570, 15574, 15580, 15619, 15624, 15664, 15690, 15694, 15735, 15756, 15784, 15804, 15829, 15850, 15864] ++
     [15865, 15871, 15925, 15930, 15991, 16015, 16035, 16050, 16095, 16126, 16131, 16191, 16215, 16240, 16246, 16249, 16306, 16324, 16344, 16359, 16401, 16420, 16435, 16470, 16519, 16525, 16536, 16554, 16560, 16576, 16590, 16644, 16645, 16656, 16674, 16735, 16774, 16789, 16795, 16800, 16809, 16821, 16861, 16875, 16876, 16896, 16926, 16981, 16984, 17016, 17020, 17065, 17080, 17169, 17181, 17191, 17229, 17251, 17260, 17269, 17325, 17334, 17379, 17380, 17421, 17436, 17439, 17481, 17491, 17514, 17526, 17545, 17559, 17580, 17626, 17656, 17659, 17670, 17724, 17754, 17764, 17766, 17769, 17785, 17796, 17839, 17874, 17880, 17899, 17916, 17919, 17940, 17985, 18031, 18034, 18066, 18081, 18115, 18126, 18150, 18226, 18235, 18240, 18265, 18276, 18286, 18339, 18349, 18370, 18375, 18384, 18396, 18450, 18451, 18490, 18499, 18511, 18525, 18529, 18549] ++
     [18591, 18595, 18601, 18655, 18661, 18669, 18681, 18699, 18721, 18724, 18781, 18786, 18804, 18825, 18846, 18891, 18906, 18924, 18945, 18954, 18976, 18979, 18994, 18996, 19024, 19060, 19099, 19116, 19119, 19141, 19144, 19161, 19165, 19281, 19284, 19336, 19350, 19375, 19420, 19434, 19459, 19480, 19560, 19579, 19605, 19621, 19651, 19659, 19761, 19791, 19810, 19816, 19830, 19836, 19896, 19911, 19920, 19929, 19935, 20020, 20050, 20065, 20085, 20116, 20176, 20194, 20244, 20254, 20265, 20289, 20305, 20314, 20370, 20376, 20380, 20410, 20415, 20425, 20449, 20464, 20481, 20509, 20526, 20529, 20541, 20575, 20590, 20614, 20635, 20671, 20691, 20734, 20746, 20760, 20790, 20806, 20809, 20814, 20860, 20865, 20905, 20925, 20971, 20985, 21000, 21009, 21010, 21051, 21066, 21079, 21166, 21196, 21205, 21229, 21244, 21279, 21286, 21289, 21334, 21349] ++
     [21355, 21376, 21411, 21415, 21430, 21465, 21469, 21495, 21510, 21601, 21604, 21619, 21636, 21660, 21696, 21700, 21706, 21744, 21789, 21796, 21805, 21814, 21825, 21859, 21861, 21891, 21894, 21901, 21934, 21945, 21999, 22011, 22014, 22036, 22080, 22101, 22111, 22125, 22140, 22186, 22195, 22209, 22246, 22251, 22269, 22311, 22356, 22365, 22386, 22395, 22420, 22455, 22459, 22486, 22504, 22531, 22561, 22570, 22581, 22596, 22599, 22641, 22714, 22741, 22816, 22834, 22839, 22879, 22911, 22914, 22935, 22944, 22980, 22995, 23011, 23026, 23050, 23091, 23100, 23110, 23119, 23131, 23155, 23169, 23200, 23226, 23275, 23310, 23340, 23344, 23376, 23379, 23385, 23386, 23406, 23431, 23445, 23509, 23530, 23544, 23560, 23565, 23574, 23575, 23581, 23604, 23611, 23691, 23695, 23716, 23721, 23730, 23746, 23764, 23785, 23796, 23805, 23820, 23830, 23859] ++
     [23889, 23905, 23929, 23935, 23959, 23989, 23991, 24040, 24079, 24094, 24111, 24120, 24136, 24169, 24204, 24219, 24271, 24379, 24381, 24391, 24430, 24454, 24474, 24495, 24516, 24519, 24535, 24586, 24600, 24601, 24604, 24639, 24640, 24654, 24666, 24685, 24706, 24715, 24730, 24766, 24780, 24799, 24864, 24874, 24894, 24936, 24946, 24964, 24969, 24979, 25000, 25056, 25060, 25066, 25080, 25104, 25116, 25146, 25161, 25171, 25249, 25270, 25276, 25294, 25300, 25326, 25336, 25354, 25434, 25455, 25465, 25479, 25485, 25576, 25629, 25654, 25674, 25675, 25741, 25756, 25800, 25804, 25816, 25861, 25899, 25914, 25930, 25954, 25965, 25996, 26005, 26014, 26026, 26029, 26035, 26074, 26089, 26130, 26134, 26145, 26161, 26185, 26190, 26196, 26245, 26256, 26259, 26271, 26281, 26290, 26346, 26364, 26430, 26460, 26476, 26479, 26500, 26535, 26544, 26551] ++
     [26565, 26574, 26581, 26586, 26599, 26641, 26691, 26710, 26719, 26754, 26805, 26850, 26859, 26910, 26931, 26941, 26964, 27046, 27051, 27061, 27181, 27186, 27201, 27205, 27225, 27235, 27249, 27250, 27261, 27270, 27289, 27316, 27340, 27355, 27361, 27376, 27384, 27394, 27400, 27426, 27460, 27475, 27501, 27555, 27559, 27564, 27586, 27601, 27615, 27669, 27706, 27720, 27751, 27811, 27816, 27820, 27841, 27849, 27894, 27900, 27949, 27964, 27984, 28021, 28041, 28044, 28066, 28075, 28086, 28119, 28185, 28209, 28216, 28234, 28245, 28296, 28306, 28315, 28341, 28384, 28404, 28465, 28479, 28500, 28521, 28524, 28549, 28590, 28644, 28734, 28744, 28780, 28786, 28801, 28821, 28825, 28891, 28905, 28920, 28924, 28941, 28996, 29029, 29031, 29050, 29074, 29085, 29106, 29185, 29196, 29214, 29220, 29239, 29241, 29269, 29301, 29316, 29329, 29340, 29350] ++
     [29356, 29371, 29379, 29445, 29451, 29490, 29496, 29511, 29515, 29535, 29539, 29554, 29560, 29599, 29605, 29671, 29679, 29694, 29700, 29710, 29721, 29734, 29749, 29781, 29809, 29811, 29830, 29836, 29854, 29865, 29944, 29965, 29976, 30000, 30019, 30021, 30054, 30109, 30126, 30130, 30145, 30159, 30225, 30229, 30249, 30264, 30270, 30306, 30316, 30406, 30460, 30501, 30526, 30529, 30550, 30571, 30585, 30646, 30666, 30709, 30735, 30744, 30754, 30805, 30816, 30834, 30841, 30865, 30931, 30964, 30975, 30984, 31006, 31009, 31029, 31066, 31086, 31101, 31150, 31156, 31201, 31209, 31230, 31234, 31239, 31299, 31330, 31344, 31381, 31435, 31449, 31464, 31486, 31491, 31495, 31549, 31575, 31590, 31624, 31650, 31656, 31666, 31674, 31689, 31695, 31710, 31734, 31761, 31780, 31789, 31800, 31801, 31815, 31825, 31845, 31849, 31864, 31869, 31989, 31999] ++
     [32004, 32086, 32109, 32119, 32140, 32191, 32200, 32245, 32296, 32331, 32340, 32359, 32409, 32451, 32464, 32469, 32476, 32485, 32499, 32506, 32515, 32550, 32571, 32574, 32590, 32620, 32686, 32704, 32760, 32769, 32779, 32791, 32794, 32805, 32854, 32860, 32865, 32889, 32905, 32916, 32920, 32961, 32976, 33015, 33021, 33024, 33036, 33045, 33054, 33085, 33096, 33120, 33136, 33151, 33189, 33234, 33246, 33250, 33294, 33309, 33375, 33376, 33396, 33421, 33474, 33565, 33571, 33585, 33595, 33616, 33696, 33714, 33724, 33750, 33756, 33774, 33780, 33801, 33879, 33889, 33904, 33934, 33946, 33970, 33984, 33990, 33994, 34050, 34071, 34081, 34086, 34104, 34114, 34156, 34176, 34186, 34251, 34270, 34284, 34320, 34335, 34344, 34365, 34384, 34396, 34410, 34411, 34446, 34449, 34450, 34464, 34515, 34531, 34534, 34555, 34576, 34596, 34620, 34659, 34669] ++
     [34671, 34779, 34831, 34846, 34881, 34914, 34930, 34939, 34956, 34971, 35010, 35059, 35061, 35091, 35115, 35121, 35145, 35161, 35191, 35220, 35230, 35245, 35254, 35265, 35286, 35304, 35320, 35329, 35334, 35355, 35359, 35439, 35446, 35469, 35475, 35476, 35485, 35490, 35506, 35520, 35541, 35605, 35619, 35644, 35664, 35665, 35671, 35674, 35706, 35710, 35740, 35775, 35824, 35850, 35881, 35895, 35919, 35931, 35940, 35950, 35959, 36000, 36024, 36039, 36055, 36070, 36106, 36115, 36136, 36139, 36171, 36211, 36216, 36234, 36309, 36336, 36409, 36451, 36454, 36469, 36480, 36489, 36519, 36546, 36564, 36591, 36595, 36630, 36655, 36664, 36685, 36694, 36739, 36781, 36799, 36804, 36841, 36855, 36864, 36910, 36925, 36939, 36949, 36970, 37014, 37036, 37039, 37051, 37105, 37116, 37149, 37156, 37159, 37189, 37191, 37225, 37236, 37245, 37254, 37261] ++
     [37306, 37344, 37350, 37354, 37390, 37414, 37431, 37446, 37449, 37540, 37555, 37581, 37585, 37620, 37635, 37639, 37674, 37695, 37701, 37716, 37761, 37764, 37771, 37806, 37821, 37845, 37854, 37884, 37971, 37984, 37999, 38040, 38041, 38050, 38065, 38079, 38125, 38145, 38185, 38190, 38236, 38241, 38244, 38260, 38290, 38304, 38316, 38359, 38379, 38415, 38436, 38460, 38475, 38509, 38521, 38524, 38541, 38569, 38586, 38601, 38625, 38635, 38640, 38670, 38674, 38680, 38736, 38745, 38761, 38785, 38796, 38806, 38856, 38874, 38934, 38965, 38985, 39000, 39030, 39115, 39121, 39130, 39139, 39154, 39214, 39220, 39234, 39240, 39259, 39289, 39391, 39399, 39429, 39445, 39471, 39490, 39570, 39591, 39616, 39630, 39675, 39700, 39714, 39766, 39769, 39885, 39889, 39906, 39909, 39931, 39934, 39951, 39990, 40026, 40054, 40056, 40071, 40074, 40096, 40105] ++
     [40126, 40144, 40159, 40204, 40225, 40246, 40264, 40269, 40326, 40329, 40351, 40369, 40381, 40389, 40395, 40449, 40455, 40459, 40501, 40521, 40525, 40539, 40551, 40560, 40599, 40600, 40654, 40666, 40675, 40680, 40701, 40711, 40764, 40774, 40785, 40810, 40815, 40824, 40900, 40924, 40935, 40969, 40984, 41016, 41019, 41065, 41110, 41131, 41134, 41151, 41170])
  let packed : ℕ := 0x228800000000028008000808208800228a20000020000008200800028008000020008820820028220000800000000820208208800208200200a28800000000008808820028a00200800820000a00200808020008000800220000208200808800800200200808220028020000a00820808028020a08800020208020000820800200200200a08020008200808220020200000800220000000800200208808020800000208808028000808008820200020008808808208220808220008000800200220008228200000028000000a20a08220008000800200800020028020808808820028000200000820008a00008020020000000a08000020008020000220008220800000000800008a00800208000220000a00a00000008800000028020208a00008a20008000200a00000808020200008a08000020a00a00228828020000200020808200020800200800200020008020008008020208208020000220800a00020008000000a08800220020800000808020200200a00000008820808808800008200208820000000800208220000028a00008820808200200008a08808220000000020020020a00200808020000820008800020200820200008008208220000828020020820200020828008020808208808200020800220020220200800a20000008800208000020020220208028028008000808200000000a20208000008228220000028000020a20000008800008200a00820028208800208200800008800000828820208200208a00000000800800a00028020220000200000200220000220808000000a00000808000820a08008800008820008008008200800200028000020220800800808200220808800000200020000228028020000800a20000208800a00a00800008000008020808200020200a00000020800a08000828208020800000008020200800020008220800a00008800008820800808800208220200000808000000a00020028008020008a20000228000000808000020020008228020200a00200028808208800008008000200220208808028200000808828008028200000a00000028000000020800020200a08000820008800800a08008220020808008820028000208820028000020200a00020020800a08820020008000000008808200200800208008208a00000a28028200820800208000020a20008808000200a20000200028008200208800820200220800220800020800800000808020a00200028828000000a08008020220800000020800008a00200a08028008800008800020208220800820808220220208000820028800200a00020200800008a00820200200000000820008800a08800000028020208020000020020800228800220800008228028020000800808820008000008208020228200200820008000020a00020000000800a00220808008200008a20800200200208200000220000000a20020008820008808820220000208800020008800a08220028028220208200808028220000a08000200020800020000020000a00028020028020008000000208820200828800208020000808000028200208000008020020008800808200220808208828028000000208808000800a08200020228800008028028000a00000220008020a00a00820028200020000800808000220a08028800020200000008020220000a00000820000020200820828200820208208028008020a08200800020220808a00000200800808028020200200a00820800208820200008800008200000020008008800008200028028220a08800820208200808800000020a20000208020220800200a28828000800000008020220820000008828008a00008a08000020a20800a20808208200000008800200800208200028200200000228800020020200808800208000000820828008220000808008000a00a08820800228020808228008020800200208020000000800220028228800000808000220a00008008008200820a08a00020000820808000820028000008a20800200a00008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a20008228000800828008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28a8
  refine certificate factors shifts packed ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro b hb
    have h := List.mem_range.mp hb
    interval_cases b <;> decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro b hb
    interval_cases b <;> decide +kernel
  · exact ⟨extreme.1,extreme.2.1,extreme.2.2.1⟩

/-- The constant 82351 cannot be decreased. Equality is necessary at
exactly one index, whether or not the conjecture holds in the tail. -/
theorem sharp :
    (∀ n : ℕ, 0 < n → n < 3^16 → n ∉ ZeroIndices →
      ∃ p q : ℕ, p ≤ 82351 ∧ inA274987 p ∧ inA274987 q ∧ p+q = 2*n) ∧
    (∀ n : ℕ, 0 < n → n < 3^16 → n ∉ ZeroIndices →
      ((∀ p q : ℕ, inA274987 p → inA274987 q → p+q = 2*n → 82351 ≤ p) ↔ n = 14136982)) := by
  constructor
  · intro n hn hu hm
    by_cases e : n = 14136982
    · subst n
      exact ⟨82351,28191613,le_rfl,extreme.1,extreme.2.1,extreme.2.2.1⟩
    obtain ⟨p,q,h,a,b,c⟩ := (finite_range n hu).2 hn hm e
    exact ⟨p,q,h.le,a,b,c⟩
  · intro n hn hu hm
    constructor
    · intro h
      by_contra e
      obtain ⟨p,q,l,a,b,c⟩ := (finite_range n hu).2 hn hm e
      exact (not_le.mpr l) (h p q a b c)
    · rintro rfl
      exact extreme.2.2.2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a276069.main := by
  intro h₁ h₂
  ext n
  by_cases hn : n < 3^16
  · exact (finite_range n hn).1
  have u := large h₁ h₂ (le_of_not_gt hn)
  constructor
  · exact fun h => False.elim (h.2 u)
  · intro h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    omega

end OMA.R_oeis_a276069_R2
