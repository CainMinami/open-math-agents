import OMAStatements.S_oeis_a131629

-- Reduction oeis-a131629.R1 of A131629: Numbers k such that the decimal expansion of 3^k contains no 3.
-- Credit: @MonMothma1ABY
/-!
Two counting estimates for A131629

At scale j ≥ 1 put m = 10^j. The exponents are e = 500m + k for
0 ≤ k < 4500m. An offset enters C if the lowest j+4 digits of 3^e omit 3.
The lifting argument suggested by @AllInStride on the A131629 board gives
exactly n = 2772 · 9^j offsets. We prove the count for arbitrary translates
of a period before applying it to this interval.

Inspect the next m disjoint blocks of 220 digits of 3^(e-1), starting
immediately above the j+4 low positions. Each block consists of 110 pairs.
A pair x with 30 ≤ 3x mod 100 ≤ 37 forces a 3 in the product even with the
largest incoming carry, 2. The eight such pairs are 10, 11, 12, 44, 45,
77, 78 and 79. Let B k count blocks containing none of them.

The first estimate bounds the total S of failed blocks. The second bounds
the excess of Q, the number of ordered pairs of distinct failed blocks
in the same row, over S²/n.
The first allows isolated complete misses. The second allows a constant
failure count of any size. Cauchy–Schwarz on the other rows shows why
together they exclude a complete miss.

Both estimates remain open. For scale 1 direct counts give (n,S,Q) =
(24948,35,0), and for scale 2 they give (224532,2386,22). These numerical
checks play no role in the proof.
-/

namespace OMA.R_oeis_a131629_R1

/-- Average failure rate at most 1/5000 across offsets and blocks. -/
def H1 : Prop :=
  ∀ j : ℕ, 1 ≤ j →
    let m := 10^j
    let C := (Finset.range (4500*m)).filter
      (fun k => ∀ i < j+4, 3^(500*m+k) / 10^i % 10 ≠ 3)
    let B := fun k : ℕ => ((Finset.range m).filter fun b =>
      ∀ h < 110, let x := 3^(500*m+k-1) / 10^(j+4+220*b+2*h) % 100
                 ¬ (30 ≤ 3*x % 100 ∧ 3*x % 100 ≤ 37)).card
    let S := ∑ k ∈ C, B k
    5000*S ≤ C.card*m

/-- An upper bound on an off-diagonal second moment.
For column totals cᵢ and counts u_d of pairs with positive separation d,
nQ − S² = 2 ∑_{d>0} (n u_d − ∑ᵢ cᵢ c_{i+d}) − ∑ᵢ cᵢ².
This permits averaging over separations. -/
def H2 : Prop :=
  ∀ j : ℕ, 1 ≤ j →
    let m := 10^j
    let C := (Finset.range (4500*m)).filter
      (fun k => ∀ i < j+4, 3^(500*m+k) / 10^i % 10 ≠ 3)
    let B := fun k : ℕ => ((Finset.range m).filter fun b =>
      ∀ h < 110, let x := 3^(500*m+k-1) / 10^(j+4+220*b+2*h) % 100
                 ¬ (30 ≤ 3*x % 100 ∧ 3*x % 100 ≤ 37)).card
    let S := ∑ k ∈ C, B k
    let Q := ∑ k ∈ C, B k * (B k - 1)
    4*C.card*Q ≤ 4*S^2 + C.card*m^2

set_option maxRecDepth 4000 in
lemma edge84 : 3 ∉ Nat.digits 10 (3 ^ 84) := by decide +kernel

lemma linpow (a n : ℕ) : ∃ z : ℕ, (1 + a)^n = 1 + n*a + a^2*z := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨z + n + a*z, ?_⟩
    rw [pow_succ, hz]
    ring

lemma powerStep (x m : ℕ) (hm : 100 ∣ m) (h : x ≡ 1 + m [MOD m*10]) :
    x^10 ≡ 1 + m*10 [MOD m*10*10] := by
  have hp : 1 + m ≤ x := by
    by_cases hm0 : m = 0
    · subst m
      simp [Nat.ModEq] at h
      omega
    have hl : 1 + m < m * 10 := by omega
    apply le_trans _ (Nat.mod_le x (m*10))
    rw [show x % (m*10) = (1+m) % (m*10) from h, Nat.mod_eq_of_lt hl]
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hp).mp h.symm
  have hx : x = 1 + m*(1+10*k) := by
    rw [mul_add, mul_one, ← mul_assoc]
    omega
  obtain ⟨z,hz⟩ := linpow (m * (1+10*k)) 10
  rw [hx, hz]
  obtain ⟨c,rfl⟩ := hm
  have hrest :
      1+10*(100*c*(1+10*k))+(100*c*(1+10*k))^2*z =
      (1+100*c*10)+100*c*10*10*(k+c*(1+10*k)^2*z) := by ring
  rw [hrest]
  simp only [Nat.ModEq, Nat.add_mul_mod_self_left]

/-- Lifting the exponent by one decimal place lifts the distinguished digit. -/
lemma sharp (j : ℕ) :
    3^(500*10^j) ≡ 1 + 10^(j+4) [MOD 10^(j+4)*10] := by
  induction j with
  | zero => unfold Nat.ModEq; decide +kernel
  | succ j ih =>
    rw [pow_succ 10 j, ← mul_assoc, pow_mul, show j+1+4 = j+4+1 by omega, pow_succ 10 (j+4)]
    exact powerStep _ _ (pow_dvd_pow 10 (show 2 ≤ j+4 by omega)) ih

lemma digitMem (n i : ℕ) (h : n / 10^i % 10 = 3) : 3 ∈ Nat.digits 10 n := by
  induction i generalizing n with
  | zero =>
    simp at h
    rw [Nat.digits_def' (by decide) (by omega : 0 < n)]
    simp [h]
  | succ i ih =>
    have hn : 0 < n := by
      by_contra! h0
      simp [show n = 0 by omega] at h
    rw [Nat.digits_def' (by decide) hn]
    apply List.mem_cons_of_mem
    apply ih
    rw [Nat.div_div_eq_div_mul, ← pow_succ']
    exact h

lemma multiLift (j r t : ℕ) :
    3^(r+500*10^j*t) ≡ 3^r + 10^(j+4) * (3^r*t) [MOD 10^(j+4)*10] := by
  rw [pow_add (3:ℕ) r, pow_mul (3:ℕ) (500*10^j) t]
  apply ((sharp j).pow t |>.mul_left (3^r)).trans
  obtain ⟨z,hz⟩ := linpow (10^(j+4)) t
  rw [hz]
  suffices ∀ m : ℕ, 10 ∣ m → 3^r * (1 + t*m + m^2*z) ≡ 3^r + m*(3^r*t) [MOD m*10] from
    this _ (dvd_pow_self 10 (by omega))
  rintro _ ⟨c,rfl⟩
  rw [show 3^r * (1 + t*(10*c) + (10*c)^2*z) =
      3^r + (10*c)*(3^r*t) + 10*c*10 * (3^r*c*z) by ring]
  simp only [Nat.ModEq, Nat.add_mul_mod_self_left]

lemma nextDigit (j r t : ℕ) :
    3^(r+500*10^j*t) / 10^(j+4) % 10 =
    (3^r / 10^(j+4) + 3^r*t) % 10 := by
  have h := multiLift j r t
  unfold Nat.ModEq at h
  rw [← Nat.mod_mul_right_div_self, h, Nat.mod_mul_right_div_self,
    Nat.add_mul_div_left _ _ (by positivity)]

/-- Exactly one of the ten lifts places a 3 immediately above the common suffix. -/
lemma uniqueLift (j r : ℕ) :
    ∃! t : ℕ, t < 10 ∧ 3^(r+500*10^j*t) / 10^(j+4) % 10 = 3 := by
  let f : Fin 10 → Fin 10 := fun t =>
    ⟨(3^r / 10^(j+4) + 3^r*t.val) % 10, Nat.mod_lt _ (by decide)⟩
  have inj : Function.Injective f := by
    intro x y he
    have hs : 3^r / 10^(j+4) + 3^r*x.val ≡ 3^r / 10^(j+4) + 3^r*y.val [MOD 10] :=
      congrArg Fin.val he
    have hxy := Nat.ModEq.cancel_left_of_coprime
      ((show Nat.Coprime 10 3 by decide).pow_right r) (hs.add_left_cancel' _)
    unfold Nat.ModEq at hxy
    rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at hxy
    exact Fin.ext hxy
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective inj 3
  refine ⟨a.val, ⟨a.isLt, ?_⟩, ?_⟩
  · rw [nextDigit]
    exact congrArg Fin.val ha
  · rintro t ⟨ht,he⟩
    rw [nextDigit] at he
    have hft : f ⟨t,ht⟩ = 3 := Fin.ext he
    exact congrArg Fin.val (inj (hft.trans ha.symm))

open Finset

lemma lowPreserved (j r t i : ℕ) (hi : i < j+4) :
    3^(r+500*10^j*t) / 10^i % 10 = 3^r / 10^i % 10 := by
  have h : 3^(r+500*10^j*t) ≡ 3^r [MOD 10^(j+4)] := by
    apply (Nat.ModEq.of_dvd (dvd_mul_right _ 10) (multiLift j r t)).trans
    exact Nat.add_mul_mod_self_left _ _ _
  have h' : 3^(r+500*10^j*t) ≡ 3^r [MOD 10^i*10] :=
    Nat.ModEq.of_dvd (by rw [← pow_succ]; exact pow_dvd_pow 10 hi) h
  unfold Nat.ModEq at h'
  rw [← Nat.mod_mul_right_div_self, h', Nat.mod_mul_right_div_self]

lemma keepCount (j r : ℕ) :
    (∑ t ∈ range 10, if (∀ i < j+4+1, 3^(r+500*10^j*t) / 10^i % 10 ≠ 3)
      then 1 else 0) =
    9 * (if ∀ i < j+4, 3^r / 10^i % 10 ≠ 3 then 1 else 0) := by
  have aux (t : ℕ) :
      (∀ i < j+4+1, 3^(r+500*10^j*t) / 10^i % 10 ≠ 3) ↔
      (∀ i < j+4, 3^r / 10^i % 10 ≠ 3) ∧
      (3^(r+500*10^j*t) / 10^(j+4) % 10 ≠ 3) := by
    rw [Nat.forall_lt_succ_right]
    refine and_congr_left fun _ => forall_congr' fun i => forall_congr' fun hi => ?_
    rw [lowPreserved j r t i hi]
  simp_rw [aux]
  by_cases hr : ∀ i < j+4, 3^r / 10^i % 10 ≠ 3
  · simp only [and_iff_right hr, if_pos hr, mul_one]
    let P (t : ℕ) := 3^(r+500*10^j*t) / 10^(j+4) % 10 = 3
    have hun : ((range 10).filter P).card = 1 := by
      obtain ⟨a, ha, hu⟩ := uniqueLift j r
      apply card_eq_one.mpr
      refine ⟨a, ?_⟩
      ext t
      rw [mem_filter, mem_range, mem_singleton]
      exact ⟨hu t, fun e => e.symm ▸ ha⟩
    have hcnt := card_filter_add_card_filter_not (s := range 10) P
    rw [hun, card_range] at hcnt
    rw [sum_boole, Nat.cast_id]
    exact Nat.add_left_cancel (show 1 + ((range 10).filter (fun t => ¬P t)).card = 1+9 from hcnt)
  · simp [hr]

lemma sumBlocks (f : ℕ → ℕ) (m q : ℕ) :
    ∑ x ∈ range (m*q), f x =
    ∑ r ∈ range m, ∑ t ∈ range q, f (r+m*t) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp_rw [sum_range_succ, sum_add_distrib, add_comm (m*q)]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
lemma initialCount :
    (∑ k ∈ range 500, if (∀ i < 4, 3^k / 10^i % 10 ≠ 3) then 1 else 0) = 308 := by
  decide +kernel

lemma stableSum (f : ℕ → ℕ) (m : ℕ) (h : ∀ n, f (n+m) = f n) (a : ℕ) :
    ∑ r ∈ range m, f (a+r) = ∑ r ∈ range m, f r := by
  induction a with
  | zero => simp
  | succ a ih =>
    have H := sum_range_succ' (fun r => f (a+r)) m
    rw [sum_range_succ, h, Nat.add_zero, ih] at H
    simp_rw [Nat.succ_add, ← Nat.add_succ]
    exact Nat.add_right_cancel H.symm

/-- Exact number of surviving offsets in any complete period. -/
lemma periodCount (j a : ℕ) :
    (∑ k ∈ range (500*10^j), if (∀ i < j+4, 3^(a+k) / 10^i % 10 ≠ 3)
       then 1 else 0) = 308*9^j := by
  induction j with
  | zero =>
    let f := fun k : ℕ => if ∀ i < 4, 3^k / 10^i % 10 ≠ 3 then 1 else 0
    have h : ∀ n, f (n+500) = f n := by
      intro n
      have e : (∀ i < 4, 3^(n+500) / 10^i % 10 ≠ 3) ↔
          (∀ i < 4, 3^n / 10^i % 10 ≠ 3) := by
        refine forall_congr' fun i => forall_congr' fun hi => ?_
        have hi' := lowPreserved 0 n 1 i hi
        simp only [pow_zero, mul_one] at hi'
        rw [hi']
      unfold f
      simp only [e]
    exact (stableSum f 500 h a).trans initialCount
  | succ j ih =>
    rw [pow_succ 10 j, ← mul_assoc, sumBlocks, show j+1+4 = j+4+1 by omega]
    simp_rw [← add_assoc a, keepCount, ← Finset.mul_sum, ih]
    ring

/-- Unconditional bound on the number of possible exceptions in any such interval. -/
lemma fullBound (j a : ℕ) :
    ((range (500*10^j)).filter (fun k => 3 ∉ Nat.digits 10 (3^(a+k)))).card ≤ 308*9^j := by
  rw [← periodCount j a, sum_boole, Nat.cast_id]
  apply card_le_card
  intro k hk
  obtain ⟨hk,hd⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨hk, fun i _ hi => hd (digitMem _ i hi)⟩

/-- Control the carry from all digits below a selected window at once. -/
lemma carryWindow (x q i m : ℕ)
    (lo : 3*10^m ≤ q*(x / 10^i % (10^m*10)) % (10^m*10))
    (hi : q*(x / 10^i % (10^m*10)) % (10^m*10) + q ≤ 4*10^m)
    (hq : 0 < q) :
    q*x / 10^(i+m) % 10 = 3 := by
  let a := q*(x / 10^i % (10^m*10)) % (10^m*10)
  let c := q*(x % 10^i) / 10^i
  have hc : c < q := by
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt x (by positivity)) hq)
  have he : q*x / 10^i = c + q * (x / 10^i) := by
    have hx : q*x = q*(x%10^i) + 10^i*(q*(x/10^i)) := by
      rw [mul_left_comm (10^i), ← mul_add, Nat.mod_add_div]
    rw [hx, Nat.add_mul_div_left _ _ (by positivity)]
  have hb : 3*10^m ≤ c+a ∧ c+a < 4*10^m := by
    change 3*10^m ≤ a at lo
    change a+q ≤ 4*10^m at hi
    exact ⟨lo.trans (Nat.le_add_left _ _), (Nat.add_lt_add_right hc a).trans_le (by rw [add_comm]; exact hi)⟩
  have ha : a = q*(x / 10^i) % (10^m*10) := Nat.mul_mod_mod _ _ _
  rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.mod_mul_right_div_self, he,
    Nat.add_mod, ← ha, Nat.mod_add_mod, Nat.mod_eq_of_lt (show c+a < 10^m*10 by exact hb.2.trans_le (by omega))]
  apply Nat.div_eq_of_lt_le
  · exact hb.left
  · exact hb.right

lemma carryPower (e r i m : ℕ)
    (lo : 3*10^m ≤ 3^r*(3^e / 10^i % (10^m*10)) % (10^m*10))
    (hi : 3^r*(3^e / 10^i % (10^m*10)) % (10^m*10) + 3^r ≤ 4*10^m) :
    3 ∈ Nat.digits 10 (3^(e+r)) := by
  rw [add_comm, pow_add]
  exact digitMem _ (i+m) (carryWindow _ _ _ _ lo hi (by positivity))

lemma decadeCount (j : ℕ) :
    ((range (4500*10^j)).filter
      (fun k => ∀ i < j+4, 3^(500*10^j+k) / 10^i % 10 ≠ 3)).card = 2772*9^j := by
  have h : 4500*10^j = (500*10^j)*9 := by ring
  let f := fun k : ℕ => if (∀ i < j+4, 3^(500*10^j+k) / 10^i % 10 ≠ 3) then 1 else 0
  suffices (∑ k ∈ range (4500*10^j), f k) = 2772*9^j by
    simpa only [f, sum_boole, Nat.cast_id] using this
  rw [h, sumBlocks, sum_comm]
  have hr (t : ℕ) : ∑ r ∈ range (500*10^j), f (r+500*10^j*t) = 308*9^j := by
    unfold f
    simp_rw [add_comm _ (500*10^j*t), ← add_assoc (500*10^j)]
    exact periodCount j _
  simp_rw [hr]
  simp
  ring

/-- Remove one completely failed row before applying Cauchy–Schwarz. -/
lemma stripBound (C : Finset ℕ) (f : ℕ → ℕ) (k m : ℕ) (hk : k ∈ C) (hm : f k = m) :
    (∑ i ∈ C, f i)^2 + C.card*m^2 ≤
      C.card*((∑ i ∈ C, f i) + (∑ i ∈ C, f i * (f i - 1))) + 2*m*(∑ i ∈ C, f i) := by
  have hx : (∑ i ∈ C, f i) + (∑ i ∈ C, f i * (f i - 1)) = ∑ i ∈ C, (f i)^2 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    cases f i with
    | zero => rfl
    | succ n => rw [Nat.succ_sub_one]; ring
  rw [hx, ← add_sum_erase C f hk, ← add_sum_erase C (fun i => (f i)^2) hk, hm]
  have hcut : (∑ i ∈ C.erase k, f i)^2 ≤ C.card*(∑ i ∈ C.erase k, (f i)^2) := by
    apply le_trans sq_sum_le_card_mul_sum_sq
    exact Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _))
  nlinarith only [hcut, Nat.zero_le (m^2)]

/-- The two bounds exclude any row with m failures when there are at most 2772m rows. -/
lemma pairSieve (C : Finset ℕ) (f : ℕ → ℕ) (k m : ℕ)
    (hk : k ∈ C) (hm : 0 < m) (hn : C.card ≤ 2772*m)
    (h1 : 5000*(∑ i ∈ C, f i) ≤ C.card*m)
    (h2 : 4*C.card*(∑ i ∈ C, f i*(f i-1)) ≤
       4*(∑ i ∈ C, f i)^2 + C.card*m^2) : f k ≠ m := by
  intro he
  have h := stripBound C f k m hk he
  have hn' := card_pos.mpr ⟨k, hk⟩
  have hp : 0 < C.card*m^2 := by positivity
  have a := Nat.mul_le_mul_left C.card (h1.trans (Nat.mul_le_mul_right m hn))
  have b := Nat.mul_le_mul_right m h1
  nlinarith only [hp, a, b, h, h2]

lemma chooseDecade (x : ℕ) (hx : 5000 ≤ x) :
    ∃ j : ℕ, 1 ≤ j ∧ 500*10^j ≤ x ∧ x < 5000*10^j := by
  have hx' : x / 500 ≠ 0 := by omega
  let j := Nat.log 10 (x/500)
  refine ⟨j, (Nat.le_log_iff_pow_le (by decide) hx').mpr (by norm_num; omega), ?_, ?_⟩
  · have h : 10^j ≤ x/500 := Nat.pow_log_le_self _ hx'
    omega
  · have h : x/500 < 10^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [pow_succ] at h
    omega

lemma tail (h1 : H1) (h2 : H2) (x : ℕ) (hx : 5000 ≤ x) :
    3 ∈ Nat.digits 10 (3^x) := by
  obtain ⟨j, hj, hl, hu⟩ := chooseDecade x hx
  let m := 10^j
  let C := (Finset.range (4500*m)).filter
      (fun k => ∀ i < j+4, 3^(500*m+k) / 10^i % 10 ≠ 3)
  let B := fun k : ℕ => ((Finset.range m).filter fun b =>
      ∀ h < 110, let x := 3^(500*m+k-1) / 10^(j+4+220*b+2*h) % 100
                 ¬ (30 ≤ 3*x % 100 ∧ 3*x % 100 ≤ 37)).card
  let a := x-500*m
  have he : 500*m+a = x := by dsimp [a,m]; omega
  by_contra hd
  have ha : a ∈ C := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
    · dsimp [a,m]
      omega
    · rw [he]
      exact fun i _ h => hd (digitMem _ i h)
  have hc : C.card ≤ 2772*m := by
    apply le_trans (le_of_eq (decadeCount j))
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) j)
  apply pairSieve C B a m ha (by dsimp [m]; positivity) hc (h1 j hj) (h2 j hj)
  unfold B
  apply Eq.trans _ (card_range m)
  apply card_filter_eq_iff.mpr
  intro b _ h _
  rw [he]
  dsimp only
  rintro ⟨hlo,hhi⟩
  apply hd
  have hw := carryPower (x-1) 1 (j+4+220*b+2*h) 1 hlo (by
    change 3 * (3^(x-1) / 10^(j+4+220*b+2*h) % 100) % 100 + 3 ≤ 40
    omega)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ x)] at hw

-- A rectangle of offsets covers 85 through 5054. Only 71 low digits are needed.
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
lemma verifiedStart (k : ℕ) (hk : 84 < k) (h : k < 5000) :
    3 ∈ Nat.digits 10 (3^k) := by
  have hc : (List.range 70).all (fun a => (List.range 71).all (fun b =>
      let z := 3^(85+71*a+b) % 10^71
      (List.range 71).any (fun i => z / 10^i % 10 == 3))) = true := by
    decide +kernel
  have ha := List.all_eq_true.mp hc ((k-85)/71) (List.mem_range.mpr (by omega))
  have hb := List.all_eq_true.mp ha ((k-85)%71) (List.mem_range.mpr (by omega))
  obtain ⟨i, hi, hi'⟩ := List.any_eq_true.mp hb
  have hi0 := List.mem_range.mp hi
  apply digitMem _ i
  have hm : 3^k % 10^71 ≡ 3^k [MOD 10^i*10] := by
    apply Nat.ModEq.of_dvd (show 10^i * 10 ∣ (10:ℕ)^71 by
      rw [← pow_succ]
      exact pow_dvd_pow _ hi0)
    exact Nat.mod_mod _ _
  unfold Nat.ModEq at hm
  rw [← Nat.mod_mul_right_div_self, ← hm, Nat.mod_mul_right_div_self]
  rw [show 85 + 71*((k-85)/71) + (k-85)%71 = k by omega] at hi'
  exact eq_of_beq hi'

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a131629.main := by
  intro h1 h2
  refine ⟨edge84, fun k hk => ?_⟩
  by_cases h : k < 5000
  · exact verifiedStart k hk h
  · exact tail h1 h2 k (by omega)

end OMA.R_oeis_a131629_R1
