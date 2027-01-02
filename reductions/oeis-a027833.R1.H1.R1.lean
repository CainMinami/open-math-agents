import OMAReductions.R_oeis_a027833_R1

-- Reduction oeis-a027833.R1.H1.R1 of step oeis-a027833.R1.H1
-- Credit: @Rahpaka

namespace OMA.R_oeis_a027833_R1_H1_R1

open OMA.S_oeis_a027833

private theorem nat_twins (p : ℕ) (hp : p.Prime) (h2 : (p+2).Prime) :
    Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) = p+2 := by
  have hs := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have h0 := hs (Nat.lt_succ_self (Nat.count Nat.Prime p))
  rw [Nat.nth_count hp] at h0
  change p < Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) at h0
  have h1 : Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) ≤ p+2 := by
    by_contra! h
    have := Nat.le_nth_of_lt_nth_succ h h2
    rw [Nat.nth_count hp] at this
    omega
  have ht := hp.two_le
  have h3 := hp.eq_two_or_odd
  have h4 := h2.eq_two_or_odd
  by_contra hh
  have h5 : (p+1).Prime := by
    rw [show p+1 = Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) by omega]
    exact Nat.prime_nth_prime _
  have h6 := h5.eq_two_or_odd
  omega

private theorem interval_of_twins {i j : ℕ} (hij : i < j)
    (hi : Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i = 2)
    (hj : Nat.nth Nat.Prime (j+1) - Nat.nth Nat.Prime j = 2)
    (hn : ∀ k < j, Nat.nth Nat.Prime (k+1) - Nat.nth Nat.Prime k = 2 → k ≤ i) :
    let p := Nat.nth Nat.Prime i
    let q := Nat.nth Nat.Prime j
    3 ≤ p ∧ p < q ∧ p.Prime ∧ (p+2).Prime ∧ q.Prime ∧ (q+2).Prime ∧
      ∀ r, p < r → r < q → r.Prime → ¬ (r+2).Prime := by
  intro p q
  have hp := Nat.prime_nth_prime i
  have hq := Nat.prime_nth_prime j
  have hs := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hp2 : (p+2).Prime := by
    rw [show p+2 = Nat.nth Nat.Prime (i+1) by unfold p; omega]
    exact Nat.prime_nth_prime _
  have hq2 : (q+2).Prime := by
    rw [show q+2 = Nat.nth Nat.Prime (j+1) by unfold q; omega]
    exact Nat.prime_nth_prime _
  have hl : 3 ≤ p := by
    have ht : 2 ≤ p := hp.two_le
    have he := hp2.eq_two_or_odd
    omega
  refine ⟨hl, hs hij, hp, hp2, hq, hq2, ?_⟩
  intro r hpr hrq hr hr2
  have h := Nat.nth_count hr
  have hi' : i < Nat.count Nat.Prime r := hs.lt_iff_lt.mp (by rw [h]; exact hpr)
  have hj' : Nat.count Nat.Prime r < j := hs.lt_iff_lt.mp (by rw [h]; exact hrq)
  apply hi'.not_ge
  apply hn _ hj'
  rw [nat_twins r hr hr2, Nat.nth_count hr]
  omega

private theorem log_budget (x m : ℕ)
    (hm : 160000 * m < (69 * ((x+1)^4).log2)^2) :
    (m : ℝ) < (Real.log ((x+1 : ℕ) : ℝ))^2 := by
  let r := ((x+1)^4).log2
  have he : (2:ℝ)^r ≤ ((x+1 : ℕ) : ℝ)^4 := by
    exact_mod_cast (Nat.log2_self_le (n := (x+1)^4) (by positivity))
  have hl := Real.log_le_log (by positivity) he
  rw [Real.log_pow, Real.log_pow] at hl
  norm_num at hl
  have he' : 69 * (r : ℝ) ≤ 400 * Real.log ((x+1 : ℕ) : ℝ) := by
    have h2 : 0 ≤ (r : ℝ) := by positivity
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le h2]
  have hm' : (160000:ℝ)*m < (69*(r:ℝ))^2 := by exact_mod_cast hm
  nlinarith [pow_le_pow_left₀ (by positivity) he' 2]

private theorem sieve {B : ℕ} (x : ℕ) (hB : 2 ≤ B) (hx : x ≤ B^2) :
    (if x ≤ B then decide (Nat.Prime x) else decide (Nat.gcd x (Nat.factorial B) = 1))
      = true ↔ x.Prime := by
  split
  · simp
  · rename_i h
    rw [decide_eq_true_eq]
    constructor
    · intro hg
      by_contra hp
      have hm := Nat.minFac_sq_le_self (show 0 < x by omega) hp
      have he : x.minFac ≤ B := by nlinarith
      have hd := Nat.dvd_gcd (Nat.minFac_dvd x) (Nat.dvd_factorial
        (Nat.minFac_pos x) he)
      rw [hg] at hd
      exact (Nat.minFac_prime (by omega : x ≠ 1)).not_dvd_one hd
    · intro hp
      exact (hp.coprime_iff_not_dvd.mpr (fun hd => h (hp.dvd_factorial.mp hd))).gcd_eq_one

-- The anchors need not list all twins. Between consecutive anchors a,b
-- we check the total prime count on [a,b) against a lower bound for
-- log(a+1)^2 from floor(log₂((a+1)^4)) and log 2 > 69/100.
-- For each p in [a,b), the next twin start q cannot exceed b.
-- For x above the trial limit, the factorial gcd detects every possible
-- least prime factor up to that limit. All tests run inside the kernel.
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem finite_gaps (p q : ℕ) (h3 : 3 ≤ p) (hl : p < 262144)
    (hfree : ∀ r, p < r → r < q → r.Prime → ¬ (r+2).Prime) :
    ((Nat.count Nat.Prime q - Nat.count Nat.Prime p : ℕ) : ℝ) <
      (Real.log ((p+1 : ℕ) : ℝ))^2 := by
  let prime : ℕ → Bool := fun x =>
    if x ≤ 520 then decide (Nat.Prime x) else decide (Nat.gcd x (Nat.factorial 520) = 1)
  let tally := fun x : ℕ => (Nat.rec (motive := fun _ => ℕ) 0
    (fun i s => s + if prime (x+i) then 1 else 0) : ℕ → ℕ)
  let walk : List ℕ → ℕ → Bool := List.rec (motive := fun _ => ℕ → Bool)
    (fun a => decide (262144 ≤ a))
    (fun b _ next a =>
      decide (a < b ∧ b+2 ≤ 520^2) && prime b && prime (b+2) &&
      decide (160000 * tally a (b-a) < (69*((a+1)^4).log2)^2) && next b)
  have cnt (a k : ℕ) (hk : a+k ≤ 520^2) :
      Nat.count Nat.Prime (a+k) = Nat.count Nat.Prime a + tally a k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc, Nat.count_succ, ih (by omega)]
      change Nat.count Nat.Prime a + tally a k + (if Nat.Prime (a+k) then 1 else 0) =
        Nat.count Nat.Prime a + (tally a k + if prime (a+k) then 1 else 0)
      simp only [Nat.add_assoc, show prime (a+k) = true ↔ Nat.Prime (a+k) from sieve (B := 520) _ (by decide) (by omega)]
  have cover (l : List ℕ) (a : ℕ) (ha : a ≤ p) (hw : walk l a = true) :
      ∃ b, p < b ∧ b.Prime ∧ (b+2).Prime ∧
        ((Nat.count Nat.Prime b - Nat.count Nat.Prime p : ℕ) : ℝ) <
          (Real.log ((p+1 : ℕ) : ℝ))^2 := by
    induction l generalizing a with
    | nil =>
      change decide (262144 ≤ a) = true at hw
      rw [decide_eq_true_eq] at hw
      omega
    | cons b l ih =>
      change (decide (a < b ∧ b+2 ≤ 520^2) && prime b && prime (b+2) &&
        decide (160000 * tally a (b-a) < (69*((a+1)^4).log2)^2) && walk l b) = true at hw
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      obtain ⟨⟨⟨⟨⟨hab,hb⟩,hb₁⟩,hb₂⟩,hsmall⟩,hrest⟩ := hw
      by_cases he : b ≤ p
      · exact ih b he hrest
      refine ⟨b, by omega, (sieve (B := 520) _ (by decide) (by omega)).mp hb₁, (sieve (B := 520) _ (by decide) hb).mp hb₂, ?_⟩
      have hc := cnt a (b-a) (by omega)
      rw [Nat.add_sub_of_le hab.le] at hc
      have hm := Nat.count_monotone Nat.Prime ha
      have hu : Nat.count Nat.Prime b - Nat.count Nat.Prime p ≤ tally a (b-a) := by omega
      have hlog := Real.log_le_log (show 0 < ((a+1 : ℕ) : ℝ) by positivity)
        (show ((a+1 : ℕ) : ℝ) ≤ ((p+1 : ℕ) : ℝ) by exact_mod_cast Nat.add_le_add_right ha 1)
      exact lt_of_le_of_lt (Nat.cast_le.mpr hu) ((log_budget _ _ hsmall).trans_le
        (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hlog 2))
  let ends : List ℕ := [5,11,29,71,149,269,431,641,881,1151,1487,1877,2309,2729,3251,
    3671,4217,4787,5279,5849,6449,6959,7589,8291,9011,9719,10427,11171,11969,12611,
    13397,14249,14867,15647,16451,17387,18251,19211,20021,20981,21839,22739,23687,24419,25469,
    26261,27239,28277,29207,30269,31319,32411,33347,34367,35507,36527,37571,38747,39839,40847,
    41957,42899,44129,45317,46439,47417,48647,49787,50969,52067,53279,54539,55661,56807,57899,
    59051,60257,61559,62297,63599,64919,66107,67427,68711,70139,71387,72671,73847,75167,76421,
    77711,79151,80489,81701,82889,84389,85817,87251,88661,89897,91151,92567,93911,95231,96587,
    98009,99347,100799,102101,103421,104849,106319,107837,109199,110729,112247,113777,115319,116789,118247,
    119771,121169,122651,124181,125639,127247,128747,130259,131837,133349,135017,136481,138077,139661,141221,
    142787,144539,146057,147671,149249,150767,152081,153521,155201,156899,158357,160031,161741,163409,165047,
    166781,168449,170099,171671,173291,174989,176609,178439,179951,181787,183437,185069,186647,187907,189617,
    191459,192977,194681,196277,197969,199751,201497,203207,204857,206411,208139,209819,211499,213359,215141,
    217001,218717,220019,221717,223439,225341,227189,228911,230561,232457,234461,236207,238157,239849,241601,
    243431,245171,246929,248639,250499,251969,253787,255587,257501,259379,261167,262781]
  have cert : walk ends 3 = true := by
    unfold ends walk tally prime
    decide +kernel
  obtain ⟨b,hb,hb₁,hb₂,hm⟩ := cover ends 3 h3 cert
  have hqb : q ≤ b := le_of_not_gt fun h => hfree b hb h hb₁ hb₂
  exact lt_of_le_of_lt (Nat.cast_le.mpr (Nat.sub_le_sub_right
    (Nat.count_monotone Nat.Prime hqb) _)) hm

-- Work only with pairs that actually exist. In particular these inputs
-- make no assertion that there are infinitely many twin primes.
def H1 : Prop := ∀ p q : ℕ, 262144 ≤ p → p < q →
    p.Prime → (p+2).Prime → q.Prime → (q+2).Prime →
    (∀ r, p < r → r < q → r.Prime → ¬ (r+2).Prime) →
    ((q-p : ℕ) : ℝ) ≤ (Real.log ((p+1 : ℕ) : ℝ))^3

-- A local bound for the squared number of primes per unit length.
def H2 : Prop := ∀ p q : ℕ, 262144 ≤ p → p < q →
    p.Prime → (p+2).Prime → q.Prime → (q+2).Prime →
    (∀ r, p < r → r < q → r.Prime → ¬ (r+2).Prime) →
    ((Nat.count Nat.Prime q - Nat.count Nat.Prime p : ℕ) : ℝ)^2 <
      ((q-p : ℕ) : ℝ) * Real.log ((p+1 : ℕ) : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a027833_R1.H1 := by
  intro space density n
  let i := twinIdx n
  let j := twinIdx (n+1)
  let p := Nat.nth Nat.Prime i
  let q := Nat.nth Nat.Prime j
  let L := Real.log ((p+1 : ℕ) : ℝ)
  have hp : 2 ≤ p := (Nat.prime_nth_prime _).two_le
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < p+1 by omega))
  change ((j-i : ℕ) : ℝ) < L^2
  by_cases h : i < j
  · let T := fun k => Nat.nth Nat.Prime (k+1) - Nat.nth Nat.Prime k = 2
    have hj : T (Nat.nth T (n+1)) :=
      Nat.nth_mem_of_ne_zero (show Nat.nth T (n+1) ≠ 0 by change j ≠ 0; omega)
    have hi : T (Nat.nth T n) := Nat.nth_mem_anti (Nat.le_succ _) hj
    have hn : ∀ k < j, T k → k ≤ i :=
      fun _ hk ht => Nat.le_nth_of_lt_nth_succ (p := T) (k := n) hk ht
    obtain ⟨h3,hpq,hp₁,hp₂,hq₁,hq₂,hnone⟩ := interval_of_twins h hi hj hn
    have he : j-i = Nat.count Nat.Prime q - Nat.count Nat.Prime p := by
      unfold p q
      rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime,
        Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
    rw [he]
    by_cases hl : p < 262144
    · exact finite_gaps p q h3 hl hnone
    have hd : ((q-p : ℕ) : ℝ) ≤ L^3 := space p q (le_of_not_gt hl) hpq hp₁ hp₂ hq₁ hq₂ hnone
    have hu := density p q (le_of_not_gt hl) hpq hp₁ hp₂ hq₁ hq₂ hnone
    have hv : ((Nat.count Nat.Prime q - Nat.count Nat.Prime p : ℕ) : ℝ)^2 < (L^2)^2 := by
      refine lt_of_lt_of_le hu ?_
      exact (mul_le_mul_of_nonneg_right hd hL.le).trans_eq (by ring)
    exact lt_of_pow_lt_pow_left₀ 2 (sq_nonneg _) hv
  · rw [Nat.sub_eq_zero_of_le (le_of_not_gt h), Nat.cast_zero]
    exact pow_pos hL 2

end OMA.R_oeis_a027833_R1_H1_R1
