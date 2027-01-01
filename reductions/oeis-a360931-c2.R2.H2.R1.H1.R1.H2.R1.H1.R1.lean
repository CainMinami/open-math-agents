import OMAReductions.R_oeis_a360931_c2_R2_H2_R1_H1_R1_H2_R1

-- Credit: @al5ar8
-- Source: https://oeis.org/A360931
-- The orbit facts in #424524 credit @PythonProgrammer77 and @samyycX.

/-!
A supply bound and two input tests for early prime links.

For all n at least 2 to the power 256, the number of primes between
n + floor(n/16) (excluded) and 2n (included), multiplied by the natural
logarithm of 2n+1, is at least n/5. To see this, remove the narrow
initial strip from a central binomial estimate by bounding the product
of its primes with a second, asymmetric binomial coefficient.

The two remaining estimates concern adjacent inputs to the greedy rule.
Neither inspects the output at lag two. Together the bounds leave
1/5 - 1/7 - 1/20 = 1/140 of n after logarithmic weighting.
-/

namespace OMA.R_oeis_a360931_c2_R2_H2_R1_H1_R1_H2_R1_H1_R1

-- Source: https://oeis.org/A360931
-- The following dyadic estimates adapt the checked H1 proof by
-- @PythonProgrammer77 at https://github.com/lefttosolve2/open-math-agents/pull/423879
-- That proof adapts centralBinom_le_of_no_bertrand_prime from Mathlib.
-- Copyright (c) 2020 Patrick Stevens and Bolton Bailey. Apache 2.0.
-- We change the numerical error term and subtract a short interval below.

namespace Supply60
open Nat Finset

lemma upper {n : ℕ} (hn : 2 < n) :
    n.centralBinom ≤ ((2 * n) ^ (2 * n).sqrt * 4 ^ (2 * n / 3)) *
      (2 * n) ^ ((Ioc n (2*n)).filter Nat.Prime).card := by
  let S := (range (2 * n / 3 + 1)).filter Nat.Prime
  let f (p : ℕ) := p ^ n.centralBinom.factorization p
  have hpos : 1 ≤ 2 * n := by omega
  have bound (p : ℕ) : f p ≤ 2 * n := pow_factorization_choose_le hpos
  have hdis : Disjoint S ((Ioc n (2*n)).filter Nat.Prime) := by
    apply disjoint_left.mpr
    intro p hp hq
    have hs := mem_range.mp (mem_filter.mp hp).1
    have ht := mem_Ioc.mp (mem_filter.mp hq).1
    omega
  have decomp : n.centralBinom = (∏ p ∈ S, f p) * ∏ p ∈ (Ioc n (2*n)).filter Nat.Prime, f p := by
    rw [← prod_union hdis]
    refine (Eq.trans ?_ n.prod_pow_factorization_centralBinom).symm
    apply prod_subset
    · intro p hp
      simp only [S, mem_union, mem_filter, mem_range, mem_Ioc] at hp ⊢
      omega
    intro p hp hnot
    simp only [S, mem_union, mem_filter, mem_range, mem_Ioc] at hp hnot
    by_cases hprime : p.Prime
    · have hm : p ≤ n := by grind
      have hl : 2 * n < 3 * p := by grind
      unfold f
      rw [factorization_centralBinom_of_two_mul_self_lt_three_mul hn hm hl, pow_zero]
    · unfold f
      rw [factorization_eq_zero_of_not_prime _ hprime, pow_zero]
  rw [decomp, ← prod_filter_mul_prod_filter_not S (· ≤ sqrt (2 * n))]
  refine Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_
  · refine (prod_le_prod' fun p _ => bound p).trans ?_
    rw [prod_const]
    apply pow_right_mono₀ hpos
    have hc : (Icc 1 (sqrt (2 * n))).card = sqrt (2 * n) := by simp
    refine (card_le_card ?_).trans hc.le
    intro p hp
    obtain ⟨hpS, hle⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(mem_filter.mp hpS).2.one_lt.le, hle⟩
  · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
    refine (prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨hpS, hgt⟩ := mem_filter.mp hp
      refine (pow_right_mono₀ (mem_filter.mp hpS).2.one_lt.le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (sqrt_lt'.mp (not_le.mp hgt))
    · exact prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
        (fun _ hp _ => (mem_filter.mp hp).2.one_lt.le)
  · exact (prod_le_prod' (s := ((Ioc n (2*n)).filter Nat.Prime)) (fun p _ => bound p)).trans (prod_const _).le

lemma bit_count {n : ℕ} (hn : 4 ≤ n) :
    2 * n < (Nat.log 2 n + 2) * (sqrt (2 * n) + ((Ioc n (2*n)).filter Nat.Prime).card + 1) +
      2 * (2 * n / 3) := by
  let L := Nat.log 2 n + 2
  have hx : 2 * n ≤ 2 ^ L := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) n
    unfold L
    rw [pow_succ]
    omega
  have hy : n ≤ 2 ^ L := by omega
  have htop : (2 : ℕ) ^ (2 * n) <
      2 ^ (L * (sqrt (2 * n) + ((Ioc n (2*n)).filter Nat.Prime).card + 1) + 2 * (2 * n / 3)) := by
    calc
      _ = 4 ^ n := by norm_num [pow_mul]
      _ < n * n.centralBinom := four_pow_lt_mul_centralBinom n (by omega)
      _ ≤ 2 ^ L * (((2 ^ L) ^ sqrt (2 * n) * 4 ^ (2 * n / 3)) *
          (2 ^ L) ^ ((Ioc n (2*n)).filter Nat.Prime).card) := by
            refine Nat.mul_le_mul hy ((upper (show 2 < n by omega)).trans ?_)
            gcongr
      _ = _ := by
            conv_rhs => rw [pow_add, pow_mul, pow_mul, pow_add _ _ 1, pow_one,
              pow_add _ (sqrt (2 * n)) ((Ioc n (2*n)).filter Nat.Prime).card]
            ring
  exact (pow_lt_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp htop

lemma exponential_gap (m : ℕ) (hm : 64 ≤ m) :
    (1600 * (m + 2)) ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ 2 m]
    nlinarith [Nat.mul_le_mul_right m hm]

/-- The small primes and any prescribed additive margin use at most n/400
of the binary exponent budget. -/
lemma small_cost {n b : ℕ} (hn : 2 ^ 64 ≤ n) (hb : (b + 1) ^ 2 ≤ n) :
    400 * ((Nat.log 2 n + 2) * (sqrt (2 * n) + b + 1)) ≤ n := by
  have hn0 : n ≠ 0 := by omega
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < (2 : ℕ)) hn
  have h : 1600 * (Nat.log 2 n + 2) ≤ sqrt (2 * n) := by
    apply Nat.le_sqrt'.mpr
    exact (exponential_gap _ hlog).trans ((Nat.pow_log_le_self 2 hn0).trans (by omega))
  have h' : b + 1 ≤ sqrt (2 * n) := Nat.le_sqrt'.mpr (by omega)
  have ha := Nat.mul_le_mul h
    (show sqrt (2 * n) + b + 1 ≤ 2 * sqrt (2 * n) by omega)
  nlinarith only [ha, Nat.sqrt_le' (2 * n)]

/- A binomial upper bound for the product of primes removed from the
dyadic interval. Integer exponents keep the estimate exact. -/
theorem binom_strip (n : ℕ) :
    (Nat.choose (n+n/16) n)^2 ≤ 2^(11*(n/16)+30) := by
  let r := n/16
  let s := n-16*r
  have hn : n = 16*r+s := by unfold s r; omega
  have hs : s ≤ 15 := by unfold s r; omega
  have h : (16:ℕ)^n * Nat.choose (n+r) n ≤ 17^(n+r) := by
    have hc : 16^n*1^(n+r-n)*Nat.choose (n+r) n ≤
        ∑ m ∈ range (n+r+1), 16^m*1^(n+r-m)*Nat.choose (n+r) m :=
      single_le_sum (f := fun m => 16^m*1^(n+r-m)*Nat.choose (n+r) m)
        (fun m _ => Nat.zero_le _) (mem_range.mpr (by omega))
    have hadd := add_pow (16:ℕ) 1 (n+r)
    simp only [Nat.cast_id] at hadd
    rw [← hadd,one_pow,mul_one] at hc
    exact hc
  have hmain : 17^((n+r)*2) ≤ (2:ℕ)^(8*n+(11*r+30)) := by
    rw [show (n+r)*2 = 34*r+2*s by omega,pow_add,pow_mul,pow_mul 17 2]
    calc
      _ ≤ (2^139)^r * (2^10)^s :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num : (17:ℕ)^34 ≤ 2^139) _)
          (Nat.pow_le_pow_left (by norm_num : (17:ℕ)^2 ≤ 2^10) _)
      _ ≤ _ := by rw [← pow_mul,← pow_mul,← pow_add]; exact pow_right_mono₀ (by decide) (by omega)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^(8*n) by positivity)
  change 2^(8*n)*(Nat.choose (n+r) n)^2 ≤ 2^(8*n)*2^(11*r+30)
  rw [← pow_add]
  apply le_trans _ hmain
  have hu := Nat.pow_le_pow_left h 2
  rw [mul_pow,← pow_mul,← pow_mul] at hu
  have he : (16:ℕ)^(n*2) = 2^(8*n) := by
    rw [show (16:ℕ) = 2^4 by decide, ← pow_mul, show 4*(n*2) = 8*n by omega]
  rwa [he] at hu

theorem strip_count {n : ℕ} (hn : 0 < n) :
    2 * (Nat.log 2 n * ((Ioc n (n+n/16)).filter Nat.Prime).card) ≤ 11*(n/16)+30 := by
  let P := (Ioc n (n+n/16)).filter Nat.Prime
  let L := Nat.log 2 n
  have hprod : (∏ p ∈ P, p) ∣ Nat.choose (n+n/16) n := by
    refine prod_primes_dvd _ (fun p h => (mem_filter.mp h).2.prime) ?_
    intro p hp
    obtain ⟨he,pp⟩ := mem_filter.mp hp
    obtain ⟨hu,hv⟩ := mem_Ioc.mp he
    exact pp.dvd_choose_add hu (by omega) hv
  have hb : 2^(L*P.card) ≤ Nat.choose (n+n/16) n := by
    apply le_trans _ (Nat.le_of_dvd (Nat.choose_pos (by omega)) hprod)
    rw [pow_mul,← prod_const]
    exact prod_le_prod' (fun p hp => (Nat.pow_log_le_self 2 hn.ne').trans
      (mem_Ioc.mp (mem_filter.mp hp).1).1.le)
  have hh := (Nat.pow_le_pow_left hb 2).trans (binom_strip n)
  rw [← pow_mul, mul_comm (L*P.card)] at hh
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp hh

set_option maxHeartbeats 1000000 in
theorem supply {n : ℕ} (hn : 2^256 ≤ n) :
    (n:ℝ) ≤ 5*((Ioc (n+n/16) (2*n)).filter Nat.Prime).card * Real.log (2*n+1:ℕ) := by
  let L := Nat.log 2 n
  let P := (Ioc (n+n/16) (2*n)).filter Nat.Prime
  let Q := (Ioc n (n+n/16)).filter Nat.Prime
  have he : ((Ioc n (2*n)).filter Nat.Prime).card = Q.card + P.card := by
    have h : (Ioc n (2*n)).filter Nat.Prime = Q ∪ P := by
      ext p
      simp only [Q,P,mem_union,mem_filter,mem_Ioc]
      constructor
      · rintro ⟨⟨h₁,h₂⟩,hp⟩
        rcases le_or_gt p (n+n/16) with h|h
        · exact Or.inl ⟨⟨h₁,h⟩,hp⟩
        · exact Or.inr ⟨⟨h,h₂⟩,hp⟩
      · rintro (⟨⟨h₁,h₂⟩,hp⟩|⟨⟨h₁,h₂⟩,hp⟩)
        · exact ⟨⟨h₁,by omega⟩,hp⟩
        · exact ⟨⟨by omega,h₂⟩,hp⟩
    rw [h, card_union_of_disjoint]
    apply disjoint_left.mpr
    intro p hp hp'
    have hv := (mem_Ioc.mp (mem_filter.mp hp).1).2
    exact (not_le.mpr (mem_Ioc.mp (mem_filter.mp hp').1).1) hv
  have hl : 256 ≤ L := Nat.le_log_of_pow_le (by decide) hn
  have hd := bit_count (by omega : 4 ≤ n)
  rw [he] at hd
  have hb := small_cost (by omega : 2^64 ≤ n) (by omega : (0+1)^2 ≤ n)
  have hs := strip_count (by omega : 0 < n)
  change 2*(L*Q.card) ≤ _ at hs
  have hi : 3*n ≤ 10*(L*P.card) := by
    change 2*n < (L+2)*(Nat.sqrt (2*n)+(Q.card+P.card)+1) + _ at hd
    change 400*((L+2)*(Nat.sqrt (2*n)+0+1)) ≤ n at hb
    have h₁ := Nat.mul_le_mul_right (Q.card+P.card) hl
    have h₂ : 16*(n/16) ≤ n := Nat.mul_div_le _ _
    have h₃ : 3*(2*n/3) ≤ 2*n := Nat.mul_div_le _ _
    have h₄ : 10000 ≤ n := by omega
    linarith only [h₁,h₂,h₃,h₄,hs,hd,hb]
  have hlog : (L:ℝ)*(2/3) ≤ Real.log (2*n+1:ℕ) := by
    have hle : (2:ℝ)^L ≤ ((2*n+1:ℕ):ℝ) := by
      exact_mod_cast (Nat.pow_log_le_self 2 (by omega : n ≠ 0)).trans (by omega : n ≤ 2*n+1)
    have h := Real.log_le_log (by positivity) hle
    rw [Real.log_pow] at h
    exact (mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9] : (2:ℝ)/3 ≤ Real.log 2)
      (by positivity : (0:ℝ) ≤ L)).trans h
  have hi' : 3*(n:ℝ) ≤ 10*((L:ℝ)*P.card) := by exact_mod_cast hi
  change (n:ℝ) ≤ 5*P.card*_
  linarith [mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α:=ℝ) P.card)]

end Supply60

open Finset OMA.S_oeis_a360931_c2
open OMA.R_oeis_a360931_c2_R2_H2_R1 (orbit_facts)

/-- Count adjacent input pairs only. No order test or primality test on
the sum or on the next output is involved. -/
def H1 : Prop :=
  ∃ b : ℕ, ∀ n ≥ b,
    let f := fun i => a (i+1)
    let A := (range (3*n/4+1)).filter fun i =>
      (f i).Prime ∧ Odd (f i+f (i+1)) ∧
      n+n/16 < f i+f (i+1) ∧ f i+f (i+1) ≤ 2*n
    7*(A.card:ℝ)*Real.log (2*n+1:ℕ) ≤ n

/-- Count obstructions to the first positive jump. The position and
its successor suffice to test this against the prefix already seen. -/
def H2 : Prop :=
  ∃ b : ℕ, ∀ n ≥ b,
    let f := fun i => a (i+1)
    let B := (range (3*n/4+1)).filter fun i =>
      (f i).Prime ∧
        (f i+f (i+1) ∈ (range (i+2)).image f ∨ n+n/16+f i < f (i+1))
    20*(B.card:ℝ)*Real.log (2*n+1:ℕ) ≤ n

/- Refinement of the prime-source argument from our reduction #424524.
A previously unused sum at a rising step forces equality, so both ends
of the target interval carry over to the sum. -/
theorem input_test {f : ℕ → ℕ} (inj : Function.Injective f) (pos : ∀ i, 2 ≤ f i)
    (choose : ∀ i z, 2 ≤ z → (∀ j ≤ i+1, f j ≠ z) →
      (∃ p : ℕ, p.Prime ∧ p ∣ f i ∧ f (i+1) ≡ z [MOD p]) → f (i+2) ≤ z)
    (valid : ∀ i, ∃ p : ℕ, p.Prime ∧ p ∣ f i ∧ f (i+1) ≡ f (i+2) [MOD p])
    {T U i : ℕ} (hp : (f i).Prime) (hi : T < f (i+2)) (hu : f (i+2) ≤ U)
    (ho : Odd (f (i+2))) :
    (Odd (f i+f (i+1)) ∧ T < f i+f (i+1) ∧ f i+f (i+1) ≤ U) ∨
      (f i+f (i+1) ∈ (range (i+2)).image f ∨ T+f i < f (i+1)) := by
  by_cases hb : f i+f (i+1) ∈ (range (i+2)).image f
  · exact Or.inr (Or.inl hb)
  obtain ⟨q,hq,hd,h⟩ := valid i
  obtain rfl := ((Nat.dvd_prime hp).mp hd).resolve_left hq.ne_one
  have ne : f (i+1) ≠ f (i+2) := fun he => (by have := inj he; omega)
  rcases lt_or_gt_of_ne ne with up|down
  · have hle : f (i+2) ≤ f i+f (i+1) := by
      apply choose i _ ((pos i).trans (Nat.le_add_right _ _))
      · intro j hj he
        exact hb (mem_image.mpr ⟨j,mem_range.mpr (by omega),he⟩)
      · refine ⟨f i,hp,dvd_rfl,?_⟩
        exact Nat.modEq_iff_dvd.mpr (by push_cast; rw [add_sub_cancel_right])
    have hdiv : f i ∣ f (i+2)-f (i+1) := by
      apply Int.natCast_dvd_natCast.mp
      rw [Int.ofNat_sub up.le]
      exact Nat.modEq_iff_dvd.mp h
    have := Nat.le_of_dvd (by omega) hdiv
    left
    rw [show f i+f (i+1) = f (i+2) by omega]
    exact ⟨ho,hi,hu⟩
  · have hdiv : f i ∣ f (i+1)-f (i+2) := by
      apply Int.natCast_dvd_natCast.mp
      rw [Int.ofNat_sub down.le]
      exact Nat.modEq_iff_dvd.mp h.symm
    have := Nat.le_of_dvd (by omega) hdiv
    exact Or.inr (Or.inr (by omega))

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_oeis_a360931_c2_R2_H2_R1_H1_R1_H2_R1.H1 := by
  rintro ⟨b₁,h₁⟩ ⟨b₂,h₂⟩
  refine ⟨140,b₁+b₂+2^256,by decide,?_⟩
  intro n hn f s D P L
  let A := (range (3*n/4+1)).filter fun i =>
    (f i).Prime ∧ Odd (f i+f (i+1)) ∧
    n+n/16 < f i+f (i+1) ∧ f i+f (i+1) ≤ 2*n
  let B := (range (3*n/4+1)).filter fun i =>
    (f i).Prime ∧
      (f i+f (i+1) ∈ (range (i+2)).image f ∨ n+n/16+f i < f (i+1))
  obtain ⟨inj,pos,choose,valid,_⟩ := orbit_facts
  have hcov : L ⊆ A ∪ B := by
    intro i hi
    obtain ⟨_,hs,hp,_,hz,_⟩ := mem_filter.mp hi
    have htime : i ∈ range (3*n/4+1) := mem_range.mpr (Nat.lt_succ_of_le hs)
    obtain ⟨hw,hprime⟩ := mem_filter.mp hz
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hw
    have ho := hprime.odd_of_ne_two (by omega)
    rcases input_test (f:=f) inj pos choose valid hp hl hu ho with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨htime,hp,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨htime,hp,h⟩)
  have hc : (L.card:ℝ) ≤ A.card+(B.card:ℝ) := by
    exact_mod_cast (card_le_card hcov).trans (card_union_le A B)
  let t := Real.log (2*n+1:ℕ)
  have ht : 0 ≤ t := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*n+1 by omega))
  have ha : 7*(A.card:ℝ)*t ≤ n := h₁ n (by omega)
  have hb : 20*(B.card:ℝ)*t ≤ n := h₂ n (by omega)
  have hpr : (n:ℝ) ≤ 5*(P.card:ℝ)*t := Supply60.supply (by omega : 2^256 ≤ n)
  change (n:ℝ)+((140:ℕ):ℝ)*L.card*t ≤ ((140:ℕ):ℝ)*P.card*t
  rw [Nat.cast_ofNat]
  linarith only [ha,hb,hpr,mul_le_mul_of_nonneg_right hc ht]

end OMA.R_oeis_a360931_c2_R2_H2_R1_H1_R1_H2_R1_H1_R1
