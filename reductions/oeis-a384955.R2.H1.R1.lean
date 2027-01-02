import OMAReductions.R_oeis_a384955_R2

/-
Source: https://oeis.org/A384955
Credit: @djinyus. The crossing at 54 also appears in @MBimrose's
oeis-a384955.R1.H1.R1.H1.R1 (via LTS Wiki). The factorial identity
uses the parent reduction's binomial recurrence.

The entire digit-factorial denominator has the form 10^h 2^i 3^j 7^k.
Stripping the trailing zeros of a putative fixed point therefore leaves
a three-dimensional exponent search, without digit lists. Even the
exponent of 3 is fixed unless the digit sum is a multiple of nine.
-/

namespace OMA.R_oeis_a384955_R2_H1_R1

open OMA.S_oeis_a384955

private theorem divides (ds : List ℕ) : (ds.map Nat.factorial).prod ∣ ds.sum.factorial := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨(ds.sum+d).choose d * c,?_⟩
    simp only [List.sum_cons,List.map_cons,List.prod_cons]
    rw [add_comm d, ← Nat.add_choose_mul_factorial_mul_factorial ds.sum d, hc]
    ring

theorem box (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    ∃ h i j k : ℕ, (ds.map Nat.factorial).prod = 10^h*2^i*3^j*7^k ∧
      4*i ≤ 3*ds.sum ∧ j ≤ ds.sum/3+ds.sum/9 ∧ 7*k ≤ ds.sum := by
  induction ds with
  | nil => exact ⟨0,0,0,0,by decide⟩
  | cons d ds ih =>
    obtain ⟨h,i,j,k,eq,hi,hj,hk⟩ := ih (fun a ha => hd a (by simp [ha]))
    have hsmall : ∀ x : Fin 10, ∃ a b c e : ℕ,
        x.val.factorial = 10^a*2^b*3^c*7^e ∧ 4*b ≤ 3*x.val ∧
        c ≤ x.val/3+x.val/9 ∧ 7*e ≤ x.val := by
      intro x
      fin_cases x
      · exact ⟨0,0,0,0,by decide⟩
      · exact ⟨0,0,0,0,by decide⟩
      · exact ⟨0,1,0,0,by decide⟩
      · exact ⟨0,1,1,0,by decide⟩
      · exact ⟨0,3,1,0,by decide⟩
      · exact ⟨1,2,1,0,by decide⟩
      · exact ⟨1,3,2,0,by decide⟩
      · exact ⟨1,3,2,1,by decide⟩
      · exact ⟨1,6,2,1,by decide⟩
      · exact ⟨1,6,4,1,by decide⟩
    obtain ⟨a,b,c,e,ed,ib,jc,ke⟩ := hsmall ⟨d,hd d (by simp)⟩
    dsimp only at ib jc ke
    refine ⟨a+h,b+i,c+j,e+k,?_,?_,?_,?_⟩
    · simp only [List.map_cons,List.prod_cons,eq,pow_add]
      change d.factorial = _ at ed
      rw [ed]
      ring
    all_goals simp only [List.sum_cons]; omega

private theorem lower (s : ℕ) :
    s/3+s/9+s/27 ≤ s.factorial.factorization 3 := by
  have step (x : ℕ) :
      (x/3).factorial.factorization 3 + x/3 ≤ x.factorial.factorization 3 := by
    rw [← Nat.factorization_factorial_mul (by decide : Nat.Prime 3)]
    exact (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
      (Nat.factorial_ne_zero _)).mpr (Nat.factorial_dvd_factorial (by omega)) 3
  have h := step s
  have hh := step (s/3)
  have hhh := step (s/3/3)
  omega

/-- The five possible sums off the 9-progression. Only two exponents vary. -/
def H1 : Prop :=
  ∀ s ∈ ([33,39,42,48,51] : List ℕ), ∀ i k : ℕ, 4*i ≤ 3*s → 7*k ≤ s →
    let D := 10^(s.factorial.factorization 5)*2^i*3^(s/3+s/9)*7^k
    D ∣ s.factorial → (Nat.digits 10 (s.factorial / D)).sum ≠ s

/-- A polynomial-size family for each remaining digit sum. -/
def H2 : Prop :=
  ∀ s : ℕ, 36 ≤ s → 9 ∣ s → ∀ i j k : ℕ,
    4*i ≤ 3*s → j ≤ s/3+s/9 → 7*k ≤ s →
    let D := 10^(s.factorial.factorization 5)*2^i*3^j*7^k
    D ∣ s.factorial → (Nat.digits 10 (s.factorial / D)).sum ≠ s

theorem main : H1 → H2 → OMA.R_oeis_a384955_R2.H1 := by
  intro small large m hm _ h5 hs _ hfix
  let ds := Nat.digits 10 m
  let s := ds.sum
  change 31 ≤ s at hs
  obtain ⟨h,i,j,k,eq,hi,hj,hk⟩ := box ds (fun _ hd => Nat.digits_lt_base (by decide) hd)
  let t := (a m).factorization 5
  have fac : s.factorial = (10^(t+h)*2^i*3^j*7^k)*m := by
    have e : s.factorial = a m * (ds.map Nat.factorial).prod :=
      (Nat.div_mul_cancel (divides ds)).symm
    rw [e, hfix, eq, pow_add]
    unfold t
    ring
  have ten : (10 : ℕ).factorization 5 = 1 := by
    rw [show 10=2*5 by decide, Nat.factorization_mul (by decide) (by decide)]
    simp [Nat.prime_two.factorization, (by decide : Nat.Prime 5).factorization]
  have unit : s.factorial.factorization 5 = t+h := by
    rw [fac, Nat.factorization_mul (by positivity) hm.ne',
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity)]
    simp only [Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      ten, show Nat.factorization 2 5 = 0 from Nat.factorization_eq_zero_of_not_dvd (by decide),
      show Nat.factorization 3 5 = 0 from Nat.factorization_eq_zero_of_not_dvd (by decide), show Nat.factorization 7 5 = 0 from Nat.factorization_eq_zero_of_not_dvd (by decide),
      Nat.factorization_eq_zero_of_not_dvd h5, mul_one, mul_zero, add_zero]
  have three : s.factorial.factorization 3 = j+m.factorization 3 := by
    rw [fac, Nat.factorization_mul (by positivity) hm.ne',
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity)]
    simp only [Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      show Nat.factorization 10 3 = 0 from Nat.factorization_eq_zero_of_not_dvd (by decide), show Nat.factorization 2 3 = 0 from Nat.factorization_eq_zero_of_not_dvd (by decide),
      Nat.prime_three.factorization_self, show Nat.factorization 7 3 = 0 from Nat.factorization_eq_zero_of_not_dvd (by decide),
      mul_one, mul_zero, add_zero, zero_add]
  rw [← unit] at fac
  let D := 10^(s.factorial.factorization 5)*2^i*3^j*7^k
  have dvd : D ∣ s.factorial := ⟨m,fac⟩
  have sum : (Nat.digits 10 (s.factorial/D)).sum = s := by
    have e : s.factorial/D = m := by
      exact (congrArg (· / D) fac).trans (Nat.mul_div_cancel_left m (by positivity))
    rw [e]
  by_cases hn : 9 ∣ s
  · exact large s (by omega) hn i j k hi hj hk dvd sum
  have hlow := lower s
  change j ≤ s/3+s/9 at hj
  have threeP : Nat.Prime 3 := by decide
  have d3 : 3 ∣ s := (Nat.three_dvd_iff m).mp
    ((threeP.dvd_iff_one_le_factorization hm.ne').mpr (by omega))
  have low : m.factorization 3 < 2 := by
    by_contra! h
    exact hn ((Nat.nine_dvd_iff m).mp ((threeP.pow_dvd_iff_le_factorization hm.ne').mpr h))
  have mem : s ∈ ([33,39,42,48,51] : List ℕ) := by simp; omega
  have jeq : j = s/3+s/9 := by omega
  subst j
  exact small s mem i k hi hk dvd sum

end OMA.R_oeis_a384955_R2_H1_R1
