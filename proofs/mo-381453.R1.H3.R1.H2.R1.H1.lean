import OMAReductions.R_mo_381453_R1_H3_R1_H2_R1

/-!
# The upper Mertens sum bound for 307 < x ≤ 614

Write S(x) for the sum of squared Mertens values at the floor quotients. The identity
∑ M(⌊x/i⌋) = 1 determines M, so its recurrence certifies a table of Mertens values; the kernel then
checks S(x) ≤ 1000 on the band, and 3^1000 < 308! ≤ x! with exp 1 < 3 gives the real inequality.

The lemmas `convolution` and `uniqueM` and the table format are adapted from the merged lower-band
proof mo-381453.R1.H3.R1.H1 (Credit: @MonMothma1ABY, reduction by @walterreade).
-/

namespace MBand
open OMA.S_mo_381453 Finset ArithmeticFunction

lemma convolution (x : ℕ) (hx : 0 < x) :
    ∑ i ∈ Icc 1 x, M (x / i) = (1:ℤ) := by
  -- Group pairs (i,j) with i*j ≤ x by their product and its divisor j.
  calc
    _ = ∑ n ∈ Icc 1 x, ∑ j ∈ n.divisors, moebius j := by
      unfold M
      rw [sum_sigma', sum_sigma']
      refine sum_bij' (fun p _ => ⟨p.2*p.1,p.2⟩) (fun p _ => ⟨p.1/p.2,p.2⟩)
        ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨i,j⟩ h
        obtain ⟨hi,hj⟩ := mem_sigma.mp h
        obtain ⟨ip,_⟩ := mem_Icc.mp hi
        obtain ⟨jp,le⟩ := mem_Icc.mp hj
        have pos : 0 < j*i := Nat.mul_pos jp ip
        exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨pos,(Nat.le_div_iff_mul_le ip).mp le⟩,
          Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,pos.ne'⟩⟩
      · rintro ⟨n,j⟩ h
        obtain ⟨hn,hj⟩ := mem_sigma.mp h
        have jp := Nat.pos_of_mem_divisors hj
        have dv := (Nat.mem_divisors.mp hj).1
        have nx := (mem_Icc.mp hn).2
        have ip := Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hn).1 dv) jp
        exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨ip,(Nat.div_le_self n j).trans nx⟩,
          mem_Icc.mpr ⟨jp,(Nat.le_div_iff_mul_le ip).mpr ((Nat.mul_div_cancel' dv).le.trans nx)⟩⟩
      · rintro ⟨i,j⟩ h
        have jp : 0 < j := (mem_Icc.mp (mem_sigma.mp h).2).1
        simp only [Nat.mul_div_cancel_left _ jp]
      · rintro ⟨n,j⟩ h
        have dv : j ∣ n := (Nat.mem_divisors.mp (mem_sigma.mp h).2).1
        simp only [Nat.mul_div_cancel' dv]
    _ = 1 := by
      simp_rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
      simp [hx.ne']

end MBand

namespace MBand
open OMA.S_mo_381453 Finset

/-- The convolution determines its summand one value at a time.
All terms after the first use strictly smaller arguments. -/
lemma uniqueM (f : ℕ → ℤ) (fz : f 0=0) (N : ℕ)
    (conv : ∀ x : ℕ, 0 < x → ∑ i ∈ Icc 1 x, M (x/i) = (1:ℤ))
    (hf : ∀ x : ℕ, 0 < x → x ≤ N → ∑ i ∈ Icc 1 x, f (x/i) = (1:ℤ)) :
    ∀ x : ℕ, x ≤ N → M x = f x := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    by_cases z : x = 0
    · simp [z, fz, M]
    have xp : 0 < x := Nat.pos_of_ne_zero z
    have eq : ∑ i ∈ Icc 1 x, (M (x/i) - f (x/i)) = 0 := by
      rw [sum_sub_distrib, conv x xp, hf x xp hx, sub_self]
    rw [sum_eq_single 1, Nat.div_one] at eq
    · exact sub_eq_zero.mp eq
    · intro i hi ne
      have li := (mem_Icc.mp hi).1
      have lt := Nat.div_lt_self xp (show 1 < i by omega)
      exact sub_eq_zero.mpr (ih _ lt (lt.le.trans hx))
    · exact fun no => (no (mem_Icc.mpr ⟨le_rfl,xp⟩)).elim

/-- The `x`-th five-bit field stores `M(x) + 16` for `x ≤ 614`. -/
def tblN : ℕ :=
  0x3dcf7b9f08465294a74a56d5adad7bdaf6b5ed6b56d5ad295ad6d5adab6b5ab4a5695ad295adab4a4e739d272946118c60f7b9ee739ef7b9ad6b9cf7b9ee7358c62d4b5ad8b5b16a52d8b5ad8b5b18b5b18b5b16a52d4a5296a525494a92a52d4b5ad4b5b16a5252a525073a1294a96a52d8d6b9f083e10841f0846518c20f7b9f083e1083e118ca329460f7b9ae739ae73dcd6b9cd6b5cf7b9ef7c230841ef7c1f083e118c63294e539ce7294632946108460f7b9ad6b1ac62d8d6b58d6b9ee73dee7358b5a9294a1094a1294a12a52d8d6b58d6b58d6b9cf7b9ee73dce735cf7c1ee73dee735ce739cf7c23083df0846539d2739d2b4a4e518c1ee73dcd6b58b5a9284252a52d4b5b1ad6b1ac62d8d6b9ac631ae739ef7c1f08463083dcf7b9ef7c2118c60f7b9ac635cf7bdcd6b9ee73def7b9ad6b16b5a96c62d8d6b9ae73e118c6329460f7b9cf7b9ac6358c635cd6b58d6b9ee73e0f7bdcf7c1ee735ae735ad6b9ad6b9f083dcf7b9ac635cf7bdce73dcd6b9cf7b9ae73dce73dcf7c230

def tbl (x : ℕ) : ℤ := ((Nat.shiftRight tblN (5 * x) % 32 : ℕ) : ℤ) - 16

def scanSum (g : ℕ → ℤ) (n : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℤ) 0 (fun i a => a + g (i + 1)) n

lemma scan_eq (g : ℕ → ℤ) (n : ℕ) : scanSum g n = ∑ i ∈ Icc 1 n, g i := by
  induction n with
  | zero => simp [scanSum]
  | succ n ih =>
    change scanSum g n + g (n + 1) = _
    rw [ih, Finset.sum_Icc_succ_top (by omega)]

def testAt (x : ℕ) : Bool :=
  decide (scanSum (fun i => tbl (x / i)) x = 1) &&
    decide (scanSum (fun i => tbl (x / i) ^ 2) x ≤ 1000)

/-- Test `lo + 1, ..., lo + n`. -/
def checks (lo n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i b => b && testAt (lo + i + 1)) n

lemma extract (lo : ℕ) : ∀ n : ℕ, checks lo n = true → ∀ x : ℕ, lo < x → x ≤ lo + n →
    testAt x = true := by
  intro n
  induction n with
  | zero => intro _ x h1 h2; omega
  | succ n ih =>
    intro h x h1 h2
    change (checks lo n && testAt (lo + n + 1)) = true at h
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
    by_cases e : x = lo + n + 1
    · rw [e]; exact b
    · exact ih a x h1 (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c0 : PLift (checks 0 217 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c1 : PLift (checks 217 90 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c2 : PLift (checks 307 69 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c3 : PLift (checks 376 58 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c4 : PLift (checks 434 51 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c5 : PLift (checks 485 47 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c6 : PLift (checks 532 42 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c7 : PLift (checks 574 40 = true) := ⟨by decide +kernel⟩

lemma tested (x : ℕ) (h0 : 0 < x) (h1 : x ≤ 614) : testAt x = true := by
  by_cases h2 : x ≤ 217
  · exact extract 0 217 c0.down x (by omega) (by omega)
  by_cases h3 : x ≤ 307
  · exact extract 217 90 c1.down x (by omega) (by omega)
  by_cases h4 : x ≤ 376
  · exact extract 307 69 c2.down x (by omega) (by omega)
  by_cases h5 : x ≤ 434
  · exact extract 376 58 c3.down x (by omega) (by omega)
  by_cases h6 : x ≤ 485
  · exact extract 434 51 c4.down x (by omega) (by omega)
  by_cases h7 : x ≤ 532
  · exact extract 485 47 c5.down x (by omega) (by omega)
  by_cases h8 : x ≤ 574
  · exact extract 532 42 c6.down x (by omega) (by omega)
  exact extract 574 40 c7.down x (by omega) (by omega)

lemma facts (x : ℕ) (h0 : 0 < x) (h1 : x ≤ 614) :
    (∑ i ∈ Icc 1 x, tbl (x / i)) = 1 ∧ (∑ i ∈ Icc 1 x, tbl (x / i) ^ 2) ≤ 1000 := by
  have h := tested x h0 h1
  rw [testAt, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, scan_eq, scan_eq] at h
  exact h

lemma big : 3 ^ 1000 < Nat.factorial 308 := by decide +kernel

lemma log_big {x : ℕ} (hx : 307 < x) : ((1000 : ℕ) : ℝ) < Real.log x.factorial := by
  apply (Real.lt_log_iff_exp_lt (by exact_mod_cast Nat.factorial_pos x)).mpr
  have e : Real.exp ((1000 : ℕ) : ℝ) = Real.exp 1 ^ 1000 := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [e]
  refine lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _) ?_
  have h : 3 ^ 1000 < x.factorial := lt_of_lt_of_le big (Nat.factorial_le (by omega))
  exact_mod_cast h

end MBand

open OMA.S_mo_381453 Finset MBand in
theorem OMA.solution : OMA.R_mo_381453_R1_H3_R1_H2_R1.H1 := by
  intro x hlo hhi
  have tab : ∀ y : ℕ, y ≤ 614 → M y = tbl y :=
    uniqueM tbl (by decide +kernel) 614 convolution (fun y h0 h1 => (facts y h0 h1).1)
  have hs : (∑ i ∈ Icc 1 x, M (x / i) ^ 2) ≤ (1000 : ℤ) := by
    rw [sum_congr rfl (fun i _ => by rw [tab _ ((Nat.div_le_self x i).trans hhi)])]
    exact (facts x (by omega) hhi).2
  refine lt_of_le_of_lt ?_ (log_big hlo)
  exact_mod_cast hs
