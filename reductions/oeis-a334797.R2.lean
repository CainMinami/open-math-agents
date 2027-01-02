import OMAStatements.S_oeis_a334797
import Mathlib

/-!
# A334797, reduction by the first nonempty divisor layer

Both possible exponent shapes lead to the same comparison on an odd U.
In the first nonempty layer d, at least two incomparable indices occur,
and 4 has exact order d at each of their primes. A congruence at d forces
a squarefree composite satisfying Korselt's divisibility conditions on
one side of the factorization. Failure of the congruence forces d to be
prime and proper indices on both sides.

This is a reduction. Neither of the final exclusion hypotheses is proved here.
The first section adapts the merged reduction oeis-a334797.R1 by @Aranduil
to an implication, since only the original statement can be imported.
Credit for the earlier identity and prime-set arguments goes to @i-kacba
and @perturbedmuffin. The prior reduction also credits note #697796.
-/
namespace OMA.R_oeis_a334797_R2
namespace Prior
open OMA.S_oeis_a334797 Finset

section
open PowerSeries

/-- Derive the odd-index poly-Bernoulli identity from the literal Stirling sum.
The substitution X ↦ exp X−1 gives its exponential generating function.
The derivative identifies the Bernoulli convolution; just two terms survive
when the index is odd. -/
private theorem odd_formula (n : ℕ) (ho : Odd n) (hn : 1 < n) :
    polyBernoulli2 n = (2-(n:ℚ))*bernoulli (n-1)/4 := by
  classical
  let D : PowerSeries ℚ := exp ℚ - 1
  let A : PowerSeries ℚ := PowerSeries.mk fun j => (-1:ℚ)^j / (j+1 : ℚ)^2
  let P : PowerSeries ℚ := subst D A
  let L : PowerSeries ℚ := X * derivative ℚ (X*A)
  let Q : PowerSeries ℚ := subst D (X*A)

  have hA : A = PowerSeries.mk (fun j => (-1:ℚ)^j / (j+1 : ℚ)^2) := rfl
  have hP : P = subst D A := rfl
  have hL : L = X * derivative ℚ (X*A) := rfl
  have hQ : Q = subst D (X*A) := rfl

  have dD : derivative ℚ D = exp ℚ := by simp [D, derivative_exp]
  have substD : HasSubst D := by
    apply HasSubst.of_constantCoeff_zero
    change constantCoeff (exp ℚ - 1) = 0
    simp
  have dDpow (j : ℕ) :
      derivative ℚ (D^(j+1)) = (j+1 : ℕ) • (D^(j+1) + D^j) := by
    rw [Derivation.leibniz_pow, dD, Nat.add_sub_cancel]
    congr 1
    simp only [smul_eq_mul, pow_succ]
    dsimp [D]; ring

  have stirling_coeff (n j : ℕ) :
      (n.factorial:ℚ) * coeff n (D^j) = j.factorial * (stirling2 n j : ℚ) := by
    induction n generalizing j with
    | zero =>
      cases j with
      | zero => simp [stirling2]
      | succ j => simp [D, stirling2, coeff_zero_eq_constantCoeff]
    | succ n ih =>
      cases j with
      | zero => simp [stirling2]
      | succ j =>
        have h := congrArg (coeff n) (dDpow j)
        rw [coeff_derivative, map_nsmul, map_add] at h
        simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
        have ih₁ := ih (j+1)
        rw [Nat.factorial_succ] at ih₁
        push_cast at ih₁
        rw [stirling2, Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        linear_combination (n.factorial:ℚ) * h + (j+1 : ℚ) * ih₁ + (j+1 : ℚ) * (ih j)

  have stirling_above {n j : ℕ} (h : n < j) : stirling2 n j = 0 := by
    induction n generalizing j with
    | zero => cases j <;> simp_all [stirling2]
    | succ n ih =>
      cases j with
      | zero => omega
      | succ j => simp [stirling2, ih (show n < j+1 by omega), ih (show n < j by omega)]

  have egf (n : ℕ) :
      (n.factorial:ℚ) * coeff n P = (-1:ℚ)^n * polyBernoulli2 n := by
    rw [hP, coeff_subst' substD]
    rw [finsum_eq_sum_of_support_subset _ (s := range (n+1)) (by
      intro j hj
      by_contra hn
      have hlt : n < j := by simpa [Nat.lt_succ_iff] using hn
      have hs := stirling_coeff n j
      rw [stirling_above hlt] at hs
      have hc : coeff n (D^j) = 0 := by
        have hf : (n.factorial:ℚ) ≠ 0 := by positivity
        exact (mul_eq_zero.mp (by simpa using hs)).resolve_left hf
      exact hj (by simp [hc]))]
    rw [polyBernoulli2, mul_sum, mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [hA, coeff_mk, smul_eq_mul, pow_add]
    have hsign : (-1:ℚ)^n * (-1)^n = 1 := by rw [← mul_pow]; norm_num
    have hs := stirling_coeff n j
    calc
      _ = (-1:ℚ)^j * ((n.factorial:ℚ) * coeff n (D^j)) / (j+1 : ℚ)^2 := by ring
      _ = ((-1:ℚ)^n * (-1)^n) * (-1)^j * (j.factorial:ℚ) * (stirling2 n j:ℚ) / (j+1 : ℚ)^2 := by rw [hs,hsign]; ring
      _ = _ := by ring

  have coeff_dXA (n : ℕ) :
      coeff n (derivative ℚ (X*A)) = (-1:ℚ)^n / (n+1 : ℚ) := by
    rw [coeff_derivative, coeff_succ_X_mul, hA, coeff_mk]
    field_simp

  have coeff_dL (n : ℕ) : coeff n (derivative ℚ L) = (-1:ℚ)^n := by
    rw [coeff_derivative, hL, coeff_succ_X_mul, coeff_dXA]
    field_simp

  have dLprod : (1+X)*derivative ℚ L = 1 := by
    ext n
    rw [add_mul, one_mul, map_add, coeff_dL]
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff]
    | succ n => rw [coeff_succ_X_mul,coeff_dL,pow_succ]; simp

  have substL : subst D L = X := by
    have one_sub : subst D (1:PowerSeries ℚ) = 1 := by rw [← coe_substAlgHom substD, map_one]
    have h := congrArg (subst D) dLprod
    rw [subst_mul substD, subst_add substD, subst_X substD, one_sub] at h
    have hd : derivative ℚ (subst D L) = derivative ℚ X := by
      rw [derivative_subst substD, dD, derivative_X, ← h]
      dsimp [D]; ring
    ext n
    cases n with
    | zero => rw [hL, subst_mul substD, subst_X substD]; simp [D, coeff_zero_eq_constantCoeff]
    | succ n =>
      have h' := congrArg (coeff n) hd
      rw [coeff_derivative, coeff_derivative] at h'
      exact mul_right_cancel₀ (by positivity) h'

  have dQ : derivative ℚ Q = bernoulli'PowerSeries ℚ := by
    have hn : D ≠ 0 := by
      intro h
      have hh := congrArg (coeff 1) h
      norm_num [D, coeff_exp] at hh
    apply mul_left_cancel₀ hn
    rw [hQ, derivative_subst substD, dD, ← mul_assoc]
    have h := substL
    rw [hL, subst_mul substD, subst_X substD] at h
    rw [h, mul_comm D (bernoulli'PowerSeries ℚ)]
    exact (bernoulli'PowerSeries_mul_exp_sub_one ℚ).symm

  have coeff_Q (j : ℕ) :
      coeff (j+1) Q = bernoulli' j / ((j+1).factorial : ℚ) := by
    have h := congrArg (coeff j) dQ
    rw [coeff_derivative, bernoulli'PowerSeries, coeff_mk] at h
    change coeff (j+1) Q * (j+1 : ℚ) = bernoulli' j / j.factorial at h
    rw [Nat.factorial_succ]
    push_cast
    field_simp at h ⊢
    linear_combination h

  have coeff_Q0 : coeff 0 Q = 0 := by
    rw [hQ, subst_mul substD, subst_X substD]
    simp [D, coeff_zero_eq_constantCoeff]

  have X_P : X*P = bernoulliPowerSeries ℚ * Q := by
    rw [hQ, subst_mul substD, subst_X substD, ← mul_assoc, bernoulliPowerSeries_mul_exp_sub_one]

  have convolution (n : ℕ) :
      coeff n P = ∑ k ∈ range (n+1), (bernoulli k / (k.factorial:ℚ)) *
        (bernoulli' (n-k) / ((n-k+1).factorial:ℚ)) := by
    rw [← coeff_succ_X_mul n P, X_P, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (bernoulliPowerSeries ℚ) * coeff j Q) (n+1), sum_range_succ]
    simp only [Nat.sub_self, coeff_Q0, mul_zero, add_zero]
    apply sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    rw [show n+1-k = n-k+1 by omega, coeff_Q, bernoulliPowerSeries, coeff_mk]
    rfl

  have hn3 : 3 ≤ n := by obtain ⟨i,hi⟩ := ho; omega
  let f := fun k : ℕ => bernoulli k / (k.factorial:ℚ) *
    (bernoulli' (n-k) / ((n-k+1).factorial:ℚ))
  let S := range (n+1)
  have h1 : 1 ∈ S := mem_range.mpr (by omega)
  have h2 : n-1 ∈ S.erase 1 := mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
  have hz : ∑ k ∈ (S.erase 1).erase (n-1), f k = 0 := by
    apply sum_eq_zero
    intro k hk
    have ⟨hnb,hn1,hk'⟩ := (show k ≠ n-1 ∧ k ≠ 1 ∧ k < n+1 by simpa [S] using hk)
    rcases Nat.even_or_odd k with he | ho'
    · have hdo : Odd (n-k) := by
        rw [Nat.odd_iff] at ho ⊢
        obtain ⟨i,hi⟩ := he
        omega
      have hgt : 1 < n-k := by obtain ⟨i,hi⟩ := hdo; omega
      simp [f, bernoulli'_eq_zero_of_odd hdo hgt]
    · have hgt : 1 < k := by obtain ⟨i,hi⟩ := ho'; omega
      simp [f, bernoulli_eq_zero_of_odd ho' hgt]
  have h := convolution n
  change coeff n P = ∑ k ∈ S, f k at h
  rw [← sum_erase_add S f h1, ← sum_erase_add (S.erase 1) f h2, hz, zero_add] at h
  have eg := egf n
  rw [h, ho.neg_one_pow] at eg
  dsimp only [f] at eg
  rw [show n-(n-1) = 1 by omega, show n-1+1 = n by omega, bernoulli'_one, bernoulli_one,
    ← bernoulli_eq_bernoulli'_of_ne_one (show n-1 ≠ 1 by omega)] at eg
  norm_num at eg
  have hnfac : (n.factorial:ℚ) = (n:ℚ) * (n-1).factorial := by
    have hh := Nat.factorial_succ (n-1)
    rw [show n-1+1 = n by omega] at hh
    exact_mod_cast hh
  rw [hnfac] at eg
  have hn0 : (n:ℚ) ≠ 0 := by positivity
  have hf0 : ((n-1).factorial:ℚ) ≠ 0 := by positivity
  field_simp at eg ⊢
  linear_combination eg / 2

end

private theorem three_divides (q : ℕ) (hq : q.Prime) (ho : Odd q)
    (hs : Squarefree (2^(q-1)-1)) (h3 : q ≠ 3) : 3 ∣ q-2 := by
  have hq2 := hq.two_le
  have hnd : ¬3 ∣ q := fun h => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h).symm
  by_contra hv
  obtain ⟨j,hj⟩ := ho
  have he : 6 ∣ q-1 := by
    have hb := Nat.mod_add_div q 6
    have hlt := Nat.mod_lt q (by decide : 0 < 6)
    interval_cases hmod : q%6 <;> omega
  have hd : 2^6-1 ∣ 2^(q-1)-1 := Nat.pow_sub_one_dvd_pow_sub_one 2 he
  exact Nat.squarefree_iff_prime_squarefree.mp hs 3 Nat.prime_three ((by decide : 3*3 ∣ 2^6-1).trans hd)

private theorem cancel_fractions (q : ℕ) (S : Finset ℕ) (h : ∀ p ∈ S, p ∣ q-2) :
    (q-2 : ℕ) * (∑ p ∈ S, (1 : ℚ)/p) = ((∑ p ∈ S, ((q-2)/p : ℕ)) : ℕ) := by
  rw [Finset.mul_sum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Nat.cast_div_charZero (h p hp)]
  ring

private theorem bernoulli_den (q : ℕ) (hq : q.Prime) (ho : Odd q)
    (all : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ q → p-1 ∣ q-1 → p ∣ q-2) :
    (((2-(q : ℚ))*bernoulli (q-1)/4).den) = 8*q := by
  obtain ⟨k,hk⟩ := ho
  have hq2 := hq.two_le
  have hqne : q ≠ 2 := by omega
  have he : q-1 = 2*k := by omega
  let S := (range (2*k+2)).filter (fun p => p.Prime ∧ (p-1) ∣ 2*k)
  have ht : 2 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_two, by simp⟩
  have hqS : q ∈ S := by simp [S, hq, ← he]; omega
  let R := (S.erase 2).erase q
  have hr {p} (hp : p ∈ R) : p ∣ q-2 := by
    obtain ⟨hnq,hn2,hpS⟩ := (show p ≠ q ∧ p ≠ 2 ∧ p ∈ S by simpa [R] using hp)
    obtain ⟨pr,dvd⟩ := (mem_filter.mp hpS).2
    exact all p pr hn2 hnq (he ▸ dvd)
  have hex := Bernoulli.vonStaudt_clausen k
  obtain ⟨b,hb⟩ := hex
  change (b : ℚ) = bernoulli (2*k) + ∑ p ∈ S, (1:ℚ)/p at hb
  have hsplit : (∑ p ∈ S, (1:ℚ)/p) = (∑ p ∈ R, (1:ℚ)/p) + 1/q + 1/2 := by
    rw [← sum_erase_add _ _ ht, ← sum_erase_add _ _ (show q ∈ S.erase 2 by simp [hqne,hqS])]
    rfl
  rw [hsplit] at hb
  let t := q-2
  let T : ℤ := (t : ℤ)*b - ((∑ p ∈ R, (t/p : ℕ)) : ℕ)
  let A : ℤ := -2*(q:ℤ)*T + q*t + 2*t
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have htcast : (t : ℤ) = q-2 := by dsimp [t]; omega
  have htrat : (t : ℚ) = q-2 := by exact_mod_cast htcast
  have hfr := cancel_fractions q R (fun p hp => hr hp)
  change (t : ℚ) * _ = _ at hfr
  have hval : (2-(q:ℚ))*bernoulli (q-1)/4 = (A : ℚ) / (8*q) := by
    dsimp only [A,T]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast]
    rw [he, ← hfr, hb, htrat]
    field_simp
    ring
  have h2a : ¬(2:ℤ) ∣ A := by
    obtain ⟨u,hu⟩ := (show Odd (q:ℤ) from (show Odd q from ⟨k,hk⟩).natCast)
    intro hd
    dsimp [A] at hd
    rw [htcast, hu] at hd
    ring_nf at hd
    omega
  have hqa : ¬(q:ℤ) ∣ A := by
    intro hd
    have d := dvd_sub hd (dvd_mul_right (q:ℤ) (-2*T+(t:ℤ)+2))
    have ee : A - (q:ℤ)*(-2*T+(t:ℤ)+2) = -4 := by dsimp [A]; rw [htcast]; ring
    rw [ee] at d
    have d4 : q ∣ 4 := by exact_mod_cast (dvd_neg.mp d)
    have h2 : q ∣ 2 := (hq.dvd_mul.mp (show q ∣ 2*2 from d4)).elim id id
    exact hqne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)
  have c2 : Nat.Coprime 2 A.natAbs := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro hd; exact h2a (Int.natAbs_dvd_natAbs.mp hd))
  have cq : Nat.Coprime q A.natAbs := hq.coprime_iff_not_dvd.mpr (by
    intro hd; exact hqa (Int.natAbs_dvd_natAbs.mp (by simpa using hd)))
  have cc : Nat.Coprime (8*q) A.natAbs := (c2.pow_left 3).mul_left cq
  rw [hval]
  have eq : (A:ℚ)/(8*q) = mkRat A (8*q) := by rw [Rat.mkRat_eq_div]; push_cast; rfl
  rw [eq, Rat.den_mkRat]
  simp [hq.ne_zero, cc.gcd_eq_one]

private theorem prime_three_four {n : ℕ} (hn : n%4 = 3) :
    ∃ p, p.Prime ∧ p ∣ n ∧ p%4 = 3 := by
  by_contra! h
  have prod_one (l : List ℕ) (hl : ∀ p ∈ l, p%4 = 1) : l.prod%4 = 1 := by
    induction l with
    | nil => decide
    | cons x l ih =>
      rw [List.prod_cons, Nat.mul_mod, hl x (by simp), ih (fun p hp => hl p (by simp [hp]))]
  have hnn : n ≠ 0 := by omega
  have hp := prod_one n.primeFactorsList (by
    intro p hp
    have pr := Nat.prime_of_mem_primeFactorsList hp
    have hd := Nat.dvd_of_mem_primeFactorsList hp
    have hnd := h p pr hd
    have ho : p ≠ 2 := by rintro rfl; omega
    have op := Nat.odd_iff.mp (pr.odd_of_ne_two ho)
    omega)
  rw [Nat.prod_primeFactorsList hnn] at hp
  omega

open Polynomial

private theorem cyclo_four (n : ℕ) (hn : 1 < n) (hs : Squarefree n) :
    (cyclotomic n (ZMod 4)).eval 2 = -1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let p := n.minFac
    let m := n / p
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ n := Nat.minFac_dvd n
    have heq : m*p = n := Nat.div_mul_cancel hpd
    have hpm := hp.two_le
    have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos
    have hmlt : m < n := Nat.div_lt_self (by omega) hp.one_lt
    have hms : Squarefree m := hs.squarefree_of_dvd (heq ▸ dvd_mul_right m p)
    have hnd : ¬p ∣ m := by
      intro hd
      exact Nat.squarefree_iff_prime_squarefree.mp hs p hp (heq ▸ mul_dvd_mul hd (dvd_refl p))
    have hz : (2 : ZMod 4)^p = 0 := by
      obtain ⟨j,hj⟩ : ∃ j, p = 2+j := ⟨p-2,by omega⟩
      rw [hj,pow_add]
      rw [show (2 : ZMod 4)^2 = 0 by decide, zero_mul]
    have hh := congrArg (eval (2 : ZMod 4))
      (cyclotomic_expand_eq_cyclotomic_mul hp hnd (ZMod 4))
    rw [expand_eval, hz, eval_mul, heq] at hh
    by_cases hm1 : m = 1
    · simpa [hm1, cyclotomic_one, show (2 : ZMod 4)-1 = 1 by decide] using hh.symm
    · rw [← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero _ (by omega),
        ih m hmlt (by omega) hms] at hh
      linear_combination hh

private theorem phi_prod (n : ℕ) (hn : 0 < n) :
    (∏ d ∈ n.divisors, ((cyclotomic d ℤ).eval 2).toNat) = 2^n-1 := by
  have hp := congrArg (eval (2 : ℤ)) (prod_cyclotomic_eq_X_pow_sub_one hn ℤ)
  have he (d : ℕ) : (((cyclotomic d ℤ).eval 2).toNat : ℤ) = (cyclotomic d ℤ).eval 2 :=
    Int.toNat_of_nonneg (cyclotomic_pos' d (by decide : (1:ℤ)<2)).le
  have hpow : (1:ℕ) ≤ 2^n := Nat.one_le_pow _ _ (by decide)
  apply Int.ofNat_inj.mp
  push_cast [Nat.cast_sub hpow]
  simpa only [eval_prod, eval_sub, eval_pow, eval_X, eval_one, he] using hp

private theorem phi_mod (n : ℕ) (hn : 1 < n) (hs : Squarefree n) :
    ((cyclotomic n ℤ).eval 2).toNat % 4 = 3 := by
  have he : (((cyclotomic n ℤ).eval 2).toNat : ℤ) = (cyclotomic n ℤ).eval 2 :=
    Int.toNat_of_nonneg (cyclotomic_pos' n (by decide : (1:ℤ)<2)).le
  have hh := congrArg (fun z : ℤ => (z:ZMod 4)) he
  have hh' := cyclotomic.eval_apply (2:ℤ) n (Int.castRingHom (ZMod 4))
  have ee : ((((cyclotomic n ℤ).eval 2).toNat : ℕ) : ZMod 4) = 3 := by
    calc
      _ = (((cyclotomic n ℤ).eval 2 : ℤ) : ZMod 4) := by exact_mod_cast hh
      _ = (cyclotomic n (ZMod 4)).eval 2 := by simpa using hh'.symm
      _ = 3 := by rw [cyclo_four n hn hs]; decide
  exact congrArg ZMod.val ee

private theorem exclude_squarefree_quarter (q h : ℕ) (hq : InA334797 q)
    (hs : Squarefree (2^(q-1)-1)) (hodd : Odd h) (hsf : Squarefree h)
    (hh : 1 < h) (eq : q-1 = 4*h) : False := by
  let d := 2*h
  let F := fun j => ((cyclotomic j ℤ).eval 2).toNat
  have hdpos : 1 < d := by dsimp [d]; omega
  have hsfd : Squarefree d := (Nat.squarefree_mul (Nat.coprime_two_left.mpr hodd)).mpr
    ⟨Nat.prime_two.prime.irreducible.squarefree,hsf⟩
  have hdexp : d ∣ q-1 := ⟨2, by dsimp [d]; omega⟩
  have hdM : 2^d-1 ∣ 2^(q-1)-1 := Nat.pow_sub_one_dvd_pow_sub_one 2 hdexp
  obtain ⟨t,ht,htF,ht4⟩ := prime_three_four (phi_mod d hdpos hsfd)
  change t ∣ F d at htF
  have hdmem := Nat.mem_divisors_self d (by omega)
  have heF : (∏ i ∈ d.divisors, F i) = 2^d-1 := phi_prod _ (by omega)
  have htM := (htF.trans ((Finset.dvd_prod_of_mem F hdmem).trans (heF ▸ dvd_refl _))).trans hdM
  rcases hq.2 t ht htM with hle | hge
  · have hd : 2*(2*(t/4)+1) ∣ 2*(2*h) := by convert hle using 1 <;> omega
    have hu := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd
    have hcop := Nat.coprime_two_right.mpr (show Odd (2*(t/4)+1) from ⟨t/4,rfl⟩)
    have hsmall : t-1 ∣ d := by
      convert Nat.mul_dvd_mul_left 2 (hcop.dvd_of_dvd_mul_left hu) using 1
      omega
    have hq2 := hq.1.two_le
    have h3 := three_divides q hq.1 ⟨2*h,by omega⟩ hs (by omega)
    have hne : t-1 ≠ d := by
      intro he
      have h3t : 3 ∣ t := by dsimp [d] at he; omega
      have hsame := (Nat.prime_dvd_prime_iff_eq Nat.prime_three ht).mp h3t
      dsimp [d] at he
      omega
    have hpos : 0 < t-1 := by omega
    have hle' : t-1 ≤ d := Nat.le_of_dvd (by omega) hsmall
    have hsubset : (t-1).divisors ⊆ d.divisors.erase d := by
      intro j hj
      have hj' := Nat.dvd_of_mem_divisors hj
      exact Finset.mem_erase.mpr ⟨by have := Nat.le_of_dvd hpos hj'; omega,
        Nat.mem_divisors.mpr ⟨hj'.trans hsmall,by omega⟩⟩
    have hf2 : 2^(t-1)-1 ∣ ∏ j ∈ d.divisors.erase d, F j := by
      rw [← phi_prod _ hpos]
      exact prod_dvd_prod_of_subset _ _ _ hsubset
    have hcop2 := Nat.coprime_two_left.mpr (ht.odd_of_ne_two (by omega))
    have hf := Nat.ModEq.pow_totient hcop2
    rw [Nat.totient_prime ht] at hf
    have htf : t ∣ 2^(t-1)-1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp hf.symm
    have hsq := Nat.mul_dvd_mul (htf.trans hf2) htF
    rw [prod_erase_mul _ _ hdmem, heF] at hsq
    exact Nat.squarefree_iff_prime_squarefree.mp hs t ht (hsq.trans hdM)
  · have h4 : 4 ∣ t-1 := (show 4 ∣ q-1 by rw [eq]; exact dvd_mul_right _ _).trans hge
    omega

private theorem small_two_adic (q : ℕ) (hq : InA334797 q) (ho : Odd q)
    (hs : Squarefree (2^(q-1)-1)) (h8 : 8 ∣ q-1) : q = 17 := by
  let e := q-1
  have hq2 := hq.1.two_le
  have he : e+1 = q := by dsimp [e]; omega
  have hep : 0 < e := by omega
  have h8e : 8 ∣ e := h8
  have h3e : ¬3 ∣ e := by
    have := three_divides q hq.1 ho hs (by omega)
    dsimp [e]; omega
  have compare (t d : ℕ) (ht : t.Prime) (hd : d ∣ e) (hw : t ∣ 2^d-1) :
      t-1 ∣ e ∨ e ∣ t-1 := hq.2 t ht (hw.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hd))
  have no5 : ¬5 ∣ e := by
    intro h5
    rcases compare 31 5 (by decide) h5 (by decide) with h | h
    · exact h3e ((by decide : 3 ∣ 31-1).trans h)
    · have h40 : 40 ∣ e := by omega
      exact (by decide : ¬40 ∣ 31-1) (h40.trans h)
  rcases compare 17 8 (by decide) h8e (by decide) with h16 | h
  · have h16 : 16 ∣ e := h16
    have no256 : ¬256 ∣ e := by
      intro h256
      have h64 : 64 ∣ e := (by decide : 64 ∣ 256).trans h256
      rcases compare 641 64 (by norm_num) h64 (by decide +kernel) with h | h
      · exact no5 ((by decide : 5 ∣ 641-1).trans h)
      · exact (by decide : ¬256 ∣ 641-1) (h256.trans h)
    rcases compare 257 16 (by norm_num) h16 (by decide) with h | h
    · exact (no256 h).elim
    · have hEP : (e+1).Prime := he ▸ hq.1
      have hm : e ∈ (256 : ℕ).divisors.filter (fun u => 16∣u ∧ (u+1).Prime) :=
        mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h,by decide⟩,h16,hEP⟩
      have htab : (256 : ℕ).divisors.filter (fun u => 16∣u ∧ (u+1).Prime) = {16,256} := by decide +kernel
      rw [htab] at hm
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with heq | heq
      · omega
      · exact (no256 (heq ▸ dvd_refl _)).elim
  · have hle : e ≤ 16 := Nat.le_of_dvd (by decide) h
    have heq : e=8 ∨ e=16 := by omega
    rcases heq with heq | heq
    · have hn : q = 9 := by omega
      exact ((by decide : ¬ Nat.Prime 9) (hn ▸ hq.1)).elim
    · omega

theorem reduce_exponent :
  (∀ u : ℕ, 1 < u → Odd u → ¬u.Prime →
  InA334797 (2*u+1) → Squarefree (2^(2*u)-1) →
  ∀ s : ℕ, 1 < s → s < u → s ∣ u → (2*s+1).Prime → 2*s+1 ∣ 2*u-1) →
  (∀ h : ℕ, 1 < h → Odd h → ¬Squarefree h →
  InA334797 (4*h+1) → Squarefree (2^(4*h)-1) →
  ∀ p : ℕ, p.Prime → 5 ≤ p → p < 4*h+1 → p-1 ∣ 4*h → p ∣ 4*h-1) →
  type_of% @OMA.S_oeis_a334797.main := by
  intro half quarter q hq ho hs
  refine ⟨hq.1, ?_⟩
  rw [A027644, odd_formula q ho hq.1.one_lt]
  apply bernoulli_den q hq.1 ho
  intro p hp hn₂ hnq hd
  by_cases hp3 : p = 3
  · subst p
    exact three_divides q hq.1 ho hs (Ne.symm hnq)
  have hpo := hp.odd_of_ne_two hn₂
  have hp5 : 5 ≤ p := by obtain ⟨j,hj⟩ := hpo; have := hp.two_le; omega
  have hlt : p < q := by
    have := hq.1.two_le
    have := Nat.le_of_dvd (show 0 < q-1 by omega) hd
    omega
  obtain ⟨u,hu⟩ := ho
  rcases Nat.even_or_odd u with heu | hou
  · obtain ⟨h,hh⟩ := heu
    have eq : q-1 = 4*h := by omega
    rcases Nat.even_or_odd h with heh | hoh
    · obtain ⟨v,hv⟩ := heh
      have h17 := small_two_adic q hq ⟨u,hu⟩ hs (by omega)
      rw [h17] at hlt hd ⊢
      have table : ∀ v : Fin 17, v.val.Prime → 5 ≤ v.val → v.val-1 ∣ 16 → v.val ∣ 15 := by decide +kernel
      exact table ⟨p,hlt⟩ hp hp5 hd
    · have hbig : 1 < h := by omega
      have hns : ¬Squarefree h := fun hsf => exclude_squarefree_quarter q h hq hs hoh hsf hbig eq
      have hq' : q = 4*h+1 := by omega
      have hdiv := quarter h hbig hoh hns (hq' ▸ hq) (eq ▸ hs) p hp hp5 (by omega) (eq ▸ hd)
      convert hdiv using 1; omega
  · obtain ⟨s,hpform⟩ := hpo
    have d2 : 2*s ∣ 2*u := by convert hd using 1 <;> omega
    have ds := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) d2
    have hcomp : ¬u.Prime := by
      intro pr
      have := (Nat.dvd_prime pr).mp ds
      omega
    have eq : q-1 = 2*u := by omega
    have hh := half u (by omega) hou hcomp (hu ▸ hq) (eq ▸ hs) s (by omega)
      (by omega) ds (hpform ▸ hp)
    convert hh using 1; omega

end Prior

open OMA.S_oeis_a334797 Finset

namespace PairedFactors
private lemma unitProd {m : ℕ} (S : Finset ℕ)
    (h : ∀ q ∈ S, m ∣ q - 1) (hpos : ∀ q ∈ S, 1 ≤ q) :
    (∏ q ∈ S, q) ≡ 1 [MOD m] := by
  have he : ∀ q ∈ S, q ≡ 1 [MOD m] := fun q hq =>
    ((Nat.modEq_iff_dvd' (hpos q hq)).mpr (h q hq)).symm
  simpa using Nat.ModEq.prod (f := id) (g := fun _ => 1) he

private lemma prodExcept {m n p : ℕ} (hn : Squarefree n) (hp : p ∈ n.primeFactors)
    (h : ∀ q ∈ n.primeFactors, q ≠ p → m ∣ q - 1) :
    n ≡ p [MOD m] := by
  have he := unitProd (m := m) (n.primeFactors.erase p)
    (fun q hq => h q (mem_erase.mp hq).2 (mem_erase.mp hq).1)
    (fun q hq => (Nat.mem_primeFactors.mp (mem_erase.mp hq).2).1.one_le)
  have hh := he.mul_left p
  rw [mul_one, Finset.mul_prod_erase _ (fun x : ℕ => x) hp, Nat.prod_primeFactors_of_squarefree hn] at hh
  exact hh

private lemma prodAll {m n : ℕ} (hn : Squarefree n)
    (h : ∀ q ∈ n.primeFactors, m ∣ q - 1) :
    n ≡ 1 [MOD m] := by
  have he := unitProd (m := m) n.primeFactors h
    (fun q hq => (Nat.mem_primeFactors.mp hq).1.one_le)
  rwa [Nat.prod_primeFactors_of_squarefree hn] at he

theorem companion {a b m p : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (he : a + 2 = 3*b) (hc : m.Coprime 3) (hp : 2 < p)
    (hin : p ∈ a.primeFactors ∪ b.primeFactors) (hne : ¬ m ∣ p - 1) :
    ∃ q ∈ a.primeFactors ∪ b.primeFactors, q ≠ p ∧ ¬ m ∣ q - 1 := by
  by_contra h
  have all : ∀ q ∈ a.primeFactors ∪ b.primeFactors, q ≠ p → m ∣ q - 1 := by
    intro q hq hqp
    exact Classical.byContradiction fun hf => h ⟨q,hq,hqp,hf⟩
  have disj : p ∈ a.primeFactors → p ∈ b.primeFactors → False := by
    intro h1 h2
    have hd : p ∣ a + 2 := he.symm ▸ dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp h2).2.1 3
    exact (not_le.mpr hp) (Nat.le_of_dvd (by decide)
      ((Nat.dvd_add_iff_right (Nat.mem_primeFactors.mp h1).2.1).mpr hd))
  apply hne
  apply (Nat.modEq_iff_dvd' (show 1 ≤ p by omega)).mp
  rcases mem_union.mp hin with h1 | h2
  · have H := prodExcept ha h1 (fun q hq => all q (mem_union_left _ hq))
    have K := prodAll (m := m) hb (fun q hq =>
      all q (mem_union_right _ hq) (fun eq => disj h1 (eq ▸ hq)))
    apply Nat.ModEq.add_right_cancel' 2
    exact (show 1 + 2 ≡ a + 2 [MOD m] from by rw [he]; exact (K.mul_left 3).symm).trans (H.add_right 2)
  · have H := prodExcept hb h2 (fun q hq => all q (mem_union_right _ hq))
    have K := prodAll (m := m) ha (fun q hq =>
      all q (mem_union_left _ hq) (fun eq => disj (eq ▸ hq) h2))
    apply Nat.ModEq.cancel_left_of_coprime hc
    exact (show 3*1 ≡ 3*b [MOD m] from by rw [← he]; exact (K.add_right 2).symm).trans (H.mul_left 3)

theorem inBlock {d m p : ℕ} (ho : Odd d) (hs : Squarefree (2^(2*d)-1))
    (hc : m.Coprime 3) (hp : p.Prime) (h3 : 3 < p)
    (hd : p ∣ 2^(2*d)-1) (hne : ¬ m ∣ p-1) :
    ∃ q : ℕ, q.Prime ∧ 3 < q ∧ q ∣ 2^(2*d)-1 ∧ q ≠ p ∧ ¬ m ∣ q-1 := by
  let A := 2^d-1
  let B := (2^d+1)/3
  have hpos : 1 ≤ 2^d := Nat.one_le_pow _ _ (by decide)
  have hu : 2^d ≡ 2 [MOD 3] := by
    obtain ⟨k,hk⟩ := ho
    rw [hk,pow_succ,pow_mul]
    simpa using ((show 2^2 ≡ 1 [MOD 3] by decide).pow k).mul_right 2
  have he : A + 2 = 3*B := by unfold Nat.ModEq at hu; unfold A B; omega
  have heq : 2^(2*d)-1 = A * (3*B) := by
    rw [← he]
    unfold A
    rw [mul_comm 2 d, pow_mul, sq, show 2^d-1+2=2^d+1 by omega,
        Nat.sub_mul,one_mul,mul_add,mul_one]
    omega
  rw [heq] at hs hd ⊢
  have ha := hs.of_mul_left
  have hb := hs.of_mul_right.of_mul_right
  have hpn : p ∈ A.primeFactors ∪ B.primeFactors := by
    rcases hp.dvd_mul.mp hd with h|h
    · exact mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp,h,ha.ne_zero⟩)
    · have hd3 : ¬p ∣ 3 := fun hh => (not_le.mpr h3) (Nat.le_of_dvd (by decide) hh)
      exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp,(hp.dvd_mul.mp h).resolve_left hd3,hb.ne_zero⟩)
  obtain ⟨q,hq,hn,hm⟩ := companion ha hb he hc (by omega) hpn hne
  have hdiv : q.Prime ∧ q ∣ A*B := by
    rcases mem_union.mp hq with h|h
    · obtain ⟨hpr,hdq,_⟩ := Nat.mem_primeFactors.mp h
      exact ⟨hpr,dvd_mul_of_dvd_left hdq _⟩
    · obtain ⟨hpr,hdq,_⟩ := Nat.mem_primeFactors.mp h
      exact ⟨hpr,dvd_mul_of_dvd_right hdq _⟩
  rw [mul_left_comm A 3] at hs ⊢
  have h2 : q ≠ 2 := by
    intro h
    have ht := dvd_mul_of_dvd_right hdiv.2 3
    rw [← mul_left_comm A 3, ← heq,h] at ht
    have hv : 2 ∣ 2^d := dvd_pow_self 2 (by obtain ⟨k,hk⟩ := ho; omega)
    rw [mul_comm 2 d,pow_mul,sq] at ht
    have hw := dvd_mul_of_dvd_left hv (2^d)
    have hx : 0 < 2^d * 2^d := Nat.mul_pos hpos hpos
    omega
  have hq3 : q ≠ 3 := by
    intro h
    exact Nat.squarefree_iff_prime_squarefree.mp hs 3 Nat.prime_three
      (Nat.mul_dvd_mul_left 3 (h ▸ hdiv.2))
  have := hdiv.1.two_le
  exact ⟨q,hdiv.1,by omega,dvd_mul_of_dvd_right hdiv.2 _,hn,hm⟩

end PairedFactors

section
variable {U d s t : ℕ}

lemma commonCoprime (C : (Odd U ∧ Squarefree (2^(2*U)-1) ∧
    ∀ p : ℕ, p.Prime → p ∣ 2^(2*U)-1 → p-1 ∣ 2*U ∨ 2*U ∣ p-1)) : Nat.Coprime (2*U) 3 := by
  apply Nat.Coprime.symm
  apply Nat.prime_three.coprime_iff_not_dvd.mpr
  intro ht
  have h6 : 6 ∣ 2*U := by omega
  exact Nat.squarefree_iff_prime_squarefree.mp C.2.1 3 Nat.prime_three
    ((by decide : 3*3 ∣ 2^6-1).trans (Nat.pow_sub_one_dvd_pow_sub_one 2 h6))

lemma minFive (C : (Odd U ∧ Squarefree (2^(2*U)-1) ∧
    ∀ p : ℕ, p.Prime → p ∣ 2^(2*U)-1 → p-1 ∣ 2*U ∨ 2*U ∣ p-1)) (hu : 1 < U) : 5 ≤ U.minFac := by
  have hp := Nat.minFac_prime (by omega : U ≠ 1)
  have ht := hp.two_le
  have hv := Nat.minFac_dvd U
  have h2 := C.1.of_dvd_nat hv
  have h3 := Nat.prime_three.coprime_iff_not_dvd.mp (commonCoprime C).symm
  obtain ⟨i,hi⟩ := h2
  by_contra! h
  have hh : U.minFac = 3 := by omega
  rw [hh] at hv
  exact h3 (dvd_mul_of_dvd_right hv _)

lemma own (hp : (2*s+1).Prime) : 2*s+1 ∣ 2^(2*s)-1 := by
  have he := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr (hp.odd_of_ne_two (by omega)))
  rw [Nat.totient_prime hp,Nat.add_sub_cancel] at he
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp he.symm

lemma mate (C : (Odd U ∧ Squarefree (2^(2*U)-1) ∧
    ∀ p : ℕ, p.Prime → p ∣ 2^(2*U)-1 → p-1 ∣ 2*U ∨ 2*U ∣ p-1)) (hd : d ∣ U) (hs : (1 < s ∧ s < U ∧ s ∣ U ∧ (2*s+1).Prime ∧ 2*s+1 ∣ 2^(2*d)-1))
    {m : ℕ} (hm : m ∣ U) (hn : ¬ m ∣ s) :
    ∃ t, (1 < t ∧ t < U ∧ t ∣ U ∧ (2*t+1).Prime ∧ 2*t+1 ∣ 2^(2*d)-1) ∧ t ≠ s ∧ ¬ m ∣ t := by
  have hdd := Nat.pow_sub_one_dvd_pow_sub_one 2 (Nat.mul_dvd_mul_left 2 hd)
  have hn' : ¬2*m ∣ 2*s+1-1 := by
    rw [Nat.add_sub_cancel]
    exact fun h => hn (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) h)
  have hmc := Nat.mul_dvd_mul_left 2 hm
  have h1 := hs.1
  obtain ⟨q,hq,hq3,hqd,hqs,hqm⟩ := PairedFactors.inBlock (C.1.of_dvd_nat hd)
    (C.2.1.squarefree_of_dvd hdd) ((commonCoprime C).coprime_dvd_left hmc)
    hs.2.2.2.1 (by omega) hs.2.2.2.2 hn'
  have hqdiv := (C.2.2 q hq (hqd.trans hdd)).resolve_right (fun h => hqm (hmc.trans h))
  obtain ⟨t,ht⟩ := hq.odd_of_ne_two (by omega)
  rw [ht, Nat.add_sub_cancel] at hqdiv hqm
  have htU := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) hqdiv
  have htne : ¬ m ∣ t := fun h => hqm (Nat.mul_dvd_mul_left 2 h)
  have hle := Nat.le_of_dvd (show 0 < U by have := hs.2.1; omega) htU
  have hne : t ≠ U := fun eq => htne (eq.symm ▸ hm)
  exact ⟨t,⟨by omega,by omega,htU,ht ▸ hq,ht ▸ hqd⟩,by omega,htne⟩

/-- Every nonempty block has an incomparable pair. Choose the least index, then
the second. Either they are incomparable, or some later index is not a multiple
of the second, by the companion congruence. -/
lemma forkPair (C : (Odd U ∧ Squarefree (2^(2*U)-1) ∧
    ∀ p : ℕ, p.Prime → p ∣ 2^(2*U)-1 → p-1 ∣ 2*U ∨ 2*U ∣ p-1)) (hd : d ∣ U) (hex : ∃ s, (1 < s ∧ s < U ∧ s ∣ U ∧ (2*s+1).Prime ∧ 2*s+1 ∣ 2^(2*d)-1)) :
    ∃ s t, (1 < s ∧ s < U ∧ s ∣ U ∧ (2*s+1).Prime ∧ 2*s+1 ∣ 2^(2*d)-1) ∧ (1 < t ∧ t < U ∧ t ∣ U ∧ (2*t+1).Prime ∧ 2*t+1 ∣ 2^(2*d)-1) ∧ ¬ s ∣ t ∧ ¬ t ∣ s := by
  classical
  let a := Nat.find hex
  have ha : (1 < a ∧ a < U ∧ a ∣ U ∧ (2*a+1).Prime ∧ 2*a+1 ∣ 2^(2*d)-1) := Nat.find_spec hex
  have hna : ¬ U ∣ a := fun h => (not_le.mpr ha.2.1)
    (Nat.le_of_dvd (by have := ha.1; omega) h)
  obtain ⟨b,hb,hba,_⟩ := mate C hd ha (dvd_refl _) hna
  have hx : ∃ v, (1 < v ∧ v < U ∧ v ∣ U ∧ (2*v+1).Prime ∧ 2*v+1 ∣ 2^(2*d)-1) ∧ v ≠ a := ⟨b,hb,hba⟩
  let v := Nat.find hx
  obtain ⟨hv,hva⟩ : (1 < v ∧ v < U ∧ v ∣ U ∧ (2*v+1).Prime ∧ 2*v+1 ∣ 2^(2*d)-1) ∧ v ≠ a := Nat.find_spec hx
  have hav : a ≤ v := Nat.find_min' hex hv
  have ht : ¬ v ∣ a := fun h => hva (le_antisymm (Nat.le_of_dvd (by have := ha.1; omega) h) hav)
  by_cases h : a ∣ v
  · obtain ⟨w,hw,hwa,hwv⟩ := mate C hd ha hv.2.2.1 ht
    have hvw : v ≤ w := Nat.find_min' hx ⟨hw,hwa⟩
    exact ⟨v,w,hv,hw,hwv,fun hh => hwv ((le_antisymm hvw
      (Nat.le_of_dvd (by have := hv.1; omega) hh)) ▸ dvd_refl _)⟩
  · exact ⟨a,v,ha,hv,h,ht⟩

end

section
-- Credit: @Aranduil, reductions/oeis-a334797.R1.lean
private theorem get_three_four {n : ℕ} (hn : n%4 = 3) :
    ∃ p, p.Prime ∧ p ∣ n ∧ p%4 = 3 := by
  by_contra! h
  have prod_one (l : List ℕ) (hl : ∀ p ∈ l, p%4 = 1) : l.prod%4 = 1 := by
    induction l with
    | nil => decide
    | cons x l ih =>
      rw [List.prod_cons, Nat.mul_mod, hl x (by simp), ih (fun p hp => hl p (by simp [hp]))]
  have hnn : n ≠ 0 := by omega
  have hp := prod_one n.primeFactorsList (by
    intro p hp
    have pr := Nat.prime_of_mem_primeFactorsList hp
    have hd := Nat.dvd_of_mem_primeFactorsList hp
    have hnd := h p pr hd
    have ho : p ≠ 2 := by rintro rfl; omega
    have op := Nat.odd_iff.mp (pr.odd_of_ne_two ho)
    omega)
  rw [Nat.prod_primeFactorsList hnn] at hp
  omega

open Polynomial

-- Credit: @dywsy21, reductions/oeis-a334797.R1.H2.R1.lean
private lemma mod_eight {p d : ℕ} (hp : p.Prime) (ho : Odd d)
    (hd : p ∣ 2^d-1 ∨ p ∣ 2^d+1) :
    p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 7 := by
  have hp2 : p ≠ 2 := by
    have he : 2 ∣ 2^d := dvd_pow_self _ (by obtain ⟨j, hj⟩ := ho; omega)
    have hpos : 1 ≤ 2^d := Nat.one_le_pow _ _ (by decide)
    rintro rfl
    rcases hd with hw | hw <;> omega
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, d+1 = k+k := by
    obtain ⟨j, hj⟩ := ho
    exact ⟨j+1, by omega⟩
  rcases hd with hm | hm
  · have he : (2 : ZMod p)^d = 1 := by
      have hv := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr hm
      simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hv.symm
    have hsq : IsSquare (2 : ZMod p) := by
      refine ⟨2^k, ?_⟩
      rw [← pow_add, ← hk, pow_succ, he, one_mul]
    exact ((ZMod.exists_sq_eq_two_iff hp2).mp hsq).imp_right Or.inr
  · have he : (2 : ZMod p)^d = -1 := by
      have hv := (ZMod.natCast_eq_zero_iff _ _).mpr hm
      push_cast at hv
      exact eq_neg_of_add_eq_zero_left hv
    have hsq : IsSquare (-2 : ZMod p) := by
      refine ⟨2^k, ?_⟩
      rw [← pow_add, ← hk, pow_succ, he, neg_one_mul]
    exact ((ZMod.exists_sq_eq_neg_two_iff hp2).mp hsq).imp_right Or.inl

variable {U : ℕ}

private theorem square_split :
    2^(2*U)-1=(2^U-1)*(2^U+1) := by
  have hv : 1 ≤ 2^U := Nat.one_le_pow _ _ (by decide)
  rw [mul_comm 2 U, pow_mul, sq, Nat.sub_mul, one_mul, mul_add, mul_one]
  omega

theorem quarterConditions (ho : Odd U) (hq : InA334797 (4*U+1))
    (hs : Squarefree (2^(4*U)-1)) : (Odd U ∧ Squarefree (2^(2*U)-1) ∧
    ∀ p : ℕ, p.Prime → p ∣ 2^(2*U)-1 → p-1 ∣ 2*U ∨ 2*U ∣ p-1) := by
  have hv : 2*U ∣ 4*U := ⟨2, by omega⟩
  have hM := Nat.pow_sub_one_dvd_pow_sub_one 2 hv
  refine ⟨ho, hs.squarefree_of_dvd hM, ?_⟩
  intro p hp hd
  have hc := hq.2 p hp (by simpa using hd.trans hM)
  rw [Nat.add_sub_cancel] at hc
  rcases hc with hl | hg
  · left
    rw [square_split] at hd
    have h8 := mod_eight hp ho (hp.dvd_mul.mp hd)
    have hp8 : ¬ 8 ∣ p-1 := by
      intro h8
      have := h8.trans hl
      obtain ⟨j,hj⟩ := ho
      omega
    obtain ⟨s,hps⟩ := hp.odd_of_ne_two (by omega)
    have h2 : 2*s ∣ 2*(2*U) := by convert hl using 1 <;> omega
    have hso : Odd s := by rw [Nat.odd_iff]; omega
    have hsu := (Nat.coprime_two_right.mpr hso).dvd_of_dvd_mul_left
      (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h2)
    rw [hps,Nat.add_sub_cancel]
    exact Nat.mul_dvd_mul_left 2 hsu
  · exact Or.inr (hv.trans hg)

theorem quarterActive (hu : 1 < U) (ho : Odd U) (hq : InA334797 (4*U+1))
    (hs : Squarefree (2^(4*U)-1)) : ∃ s, (1 < s ∧ s < U ∧ s ∣ U ∧ (2*s+1).Prime ∧ 2*s+1 ∣ 2^(2*U)-1) := by
  have h4 : 4 ∣ 2^U := pow_dvd_pow 2 (show 2 ≤ U by omega)
  have hpos : 1 ≤ 2^U := Nat.one_le_pow _ _ (by decide)
  obtain ⟨p,hp,hpd,hp4⟩ := get_three_four (n := 2^U-1) (by omega)
  have h3 : 2^U ≡ 2 [MOD 3] := by
    obtain ⟨k,hk⟩ := ho
    rw [hk,pow_succ,pow_mul]
    simpa using ((show 2^2 ≡ 1 [MOD 3] by decide).pow k).mul_right 2
  unfold Nat.ModEq at h3
  have hp3 : p ≠ 3 := by rintro rfl; omega
  have hpm : p ∣ 2^(2*U)-1 := by rw [square_split]; exact dvd_mul_of_dvd_left hpd _
  have hv : 2*U ∣ 4*U := ⟨2,by omega⟩
  have hc := hq.2 p hp (by simpa using hpm.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hv))
  rw [Nat.add_sub_cancel] at hc
  have hl := hc.resolve_right (fun h => by have := (dvd_mul_right 4 U).trans h; omega)
  obtain ⟨s,hps⟩ := hp.odd_of_ne_two (by omega)
  have hso : Odd s := by rw [Nat.odd_iff]; omega
  have h2 : 2*s ∣ 2*(2*U) := by convert hl using 1 <;> omega
  have hsu := (Nat.coprime_two_right.mpr hso).dvd_of_dvd_mul_left
    (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) h2)
  have hle := Nat.le_of_dvd (by omega : 0<U) hsu
  have hq3 : ¬3 ∣ 4*U+1 := fun hh =>
    (by omega : 3 ≠ 4*U+1) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq.1).mp hh)
  have hU3 := Nat.prime_three.coprime_iff_not_dvd.mp (commonCoprime (quarterConditions ho hq hs)).symm
  have hp3' : ¬3 ∣ p := fun hh => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hh).symm
  have hne : s ≠ U := by
    intro hu'
    have he : p=2*U+1 := by omega
    let k := U/3
    have dis : U=3*k ∨ U=3*k+1 ∨ U=3*k+2 := by unfold k; omega
    rcases dis with h0|h1|h2'
    · exact hU3 ⟨2*k,by omega⟩
    · exact hp3' ⟨2*k+1,by omega⟩
    · exact hq3 ⟨4*k+3,by omega⟩
  refine ⟨s,by omega,by omega,hsu,?_,?_⟩
  · rw [← hps]; exact hp
  · rw [← hps]; exact hpm

end

section
variable {U d e s t m p : ℕ}

lemma splitM (d : ℕ) : 2^(2*d)-1 = (2^d-1)*(2^d+1) := by
  have hv : 1 ≤ 2^d := Nat.one_le_pow _ _ (by decide)
  rw [mul_comm 2 d, pow_mul, sq, Nat.sub_mul, one_mul, mul_add, mul_one]
  omega

lemma visible_iff {n : ℕ} (hn : Squarefree n) :
    p ∈ ((n : ℕ).primeFactors.filter (fun p => ¬m ∣ p-1)) ↔ p.Prime ∧ p ∣ n ∧ ¬m ∣ p-1 := by
  simp [Nat.mem_primeFactors,hn.ne_zero,and_assoc]

lemma visible_congr {n : ℕ} (hn : Squarefree n) (m : ℕ) :
    n ≡ (∏ q ∈ ((n : ℕ).primeFactors.filter (fun p => ¬m ∣ p-1)), q) [MOD m] := by
  have he := Nat.ModEq.prod (s := n.primeFactors) (f := id)
    (g := fun p => if ¬m ∣ p-1 then p else 1) (n := m) (by
      intro q hq
      split
      · exact Nat.ModEq.refl _
      · rename_i h
        exact ((Nat.modEq_iff_dvd' (Nat.mem_primeFactors.mp hq).1.one_le).mpr
          (Classical.byContradiction h)).symm)
  simp only [id_eq, Nat.prod_primeFactors_of_squarefree hn] at he
  rw [Finset.prod_filter]
  exact he

lemma blockSF (C : (Odd U ∧ Squarefree (2^(2*U)-1) ∧
    ∀ p : ℕ, p.Prime → p ∣ 2^(2*U)-1 → p-1 ∣ 2*U ∨ 2*U ∣ p-1)) (hd : d ∣ U) : Squarefree (2^(2*d)-1) :=
  C.2.1.squarefree_of_dvd (Nat.pow_sub_one_dvd_pow_sub_one 2 (Nat.mul_dvd_mul_left 2 hd))

lemma active_as_visible (C : (Odd U ∧ Squarefree (2^(2*U)-1) ∧
    ∀ p : ℕ, p.Prime → p ∣ 2^(2*U)-1 → p-1 ∣ 2*U ∨ 2*U ∣ p-1)) (hd : d ∣ U) (ha : (1 < s ∧ s < U ∧ s ∣ U ∧ (2*s+1).Prime ∧ 2*s+1 ∣ 2^(2*d)-1)) (hmU : m ∣ U)
    (hm : ¬ m ∣ s) :
    2*s+1 ∈ (((2^(2*d)-1) : ℕ).primeFactors.filter (fun p => ¬m ∣ p-1)) := by
  rw [visible_iff (blockSF C hd),Nat.add_sub_cancel]
  exact ⟨ha.2.2.2.1,ha.2.2.2.2, fun h => hm
    ((Nat.coprime_two_right.mpr (C.1.of_dvd_nat hmU)).dvd_of_dvd_mul_left h)⟩

lemma always_three (_C : (Odd U ∧ Squarefree (2^(2*U)-1) ∧
    ∀ p : ℕ, p.Prime → p ∣ 2^(2*U)-1 → p-1 ∣ 2*U ∨ 2*U ∣ p-1)) (_hd : d ∣ U) : 3 ∣ 2^(2*d)-1 := by
  simpa using Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right 2 d)

lemma visible_out (C : (Odd U ∧ Squarefree (2^(2*U)-1) ∧
    ∀ p : ℕ, p.Prime → p ∣ 2^(2*U)-1 → p-1 ∣ 2*U ∨ 2*U ∣ p-1)) (hd : d ∣ U) (he : e ∣ U)
    (hm : m ∣ U) (hp : p ∈ (((2^(2*d)-1) : ℕ).primeFactors.filter (fun p => ¬m ∣ p-1)))
    (hn : p ∉ (((2^(2*e)-1) : ℕ).primeFactors.filter (fun p => ¬m ∣ p-1))) :
    ∃ s, p = 2*s+1 ∧ (1 < s ∧ s < U ∧ s ∣ U ∧ (2*s+1).Prime ∧ 2*s+1 ∣ 2^(2*d)-1) ∧ ¬ (1 < s ∧ s < U ∧ s ∣ U ∧ (2*s+1).Prime ∧ 2*s+1 ∣ 2^(2*e)-1) ∧ ¬ m ∣ s := by
  obtain ⟨hp,hdiv,hnot⟩ := (visible_iff (blockSF C hd)).mp hp
  have h3 : p ≠ 3 := by
    rintro rfl
    exact hn ((visible_iff (blockSF C he)).mpr ⟨hp,always_three C he,hnot⟩)
  have hp2 : p ≠ 2 := by
    have ht := (C.1.of_dvd_nat hd)
    have hpow : 2 ∣ 2^(2*d) := dvd_pow_self 2 (by obtain ⟨i,hi⟩ := ht; omega)
    have hpos : 1 ≤ 2^(2*d) := Nat.one_le_pow _ _ (by decide)
    rintro rfl
    omega
  have hc := (C.2.2 p hp (hdiv.trans (Nat.pow_sub_one_dvd_pow_sub_one 2
    (Nat.mul_dvd_mul_left 2 hd)))).resolve_right (fun h => hnot
      ((hm.trans (dvd_mul_left U 2)).trans h))
  obtain ⟨s,rfl⟩ := hp.odd_of_ne_two hp2
  rw [Nat.add_sub_cancel] at hc hnot
  have hsU := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hc
  have hnsm : ¬ m ∣ s := fun h => hnot (dvd_mul_of_dvd_right h _)
  have hsne : s ≠ U := by rintro rfl; contradiction
  have hsle := Nat.le_of_dvd (show 0 < U by obtain ⟨k,hk⟩ := C.1; omega) hsU
  have hp2' := hp.two_le
  exact ⟨s,rfl,⟨by omega,by omega,hsU,hp,hdiv⟩,
    fun he' => hn (active_as_visible C he he' hm hnsm),hnsm⟩

end

section
variable {U d m n p s : ℕ}

lemma partial_dvd (U n : ℕ) : (∏ p ∈ ((n : ℕ).primeFactors.filter (fun p => ¬U ∣ p-1)), p) ∣ n := by
  exact (Finset.prod_dvd_prod_of_subset _ n.primeFactors (fun q : ℕ => q)
    (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)

lemma partial_prime (hn : Squarefree n) (hp : p.Prime) :
    p ∣ (∏ p ∈ ((n : ℕ).primeFactors.filter (fun p => ¬U ∣ p-1)), p) ↔ p ∣ n ∧ ¬U ∣ p-1 := by
  constructor
  · intro h
    obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp h
    have hq' := (visible_iff hn).mp hq
    have he := (Nat.prime_dvd_prime_iff_eq hp hq'.1).mp hpq
    exact he.symm ▸ hq'.2
  · intro h
    exact Finset.dvd_prod_of_mem (fun q : ℕ => q) ((visible_iff hn).mpr ⟨hp,h⟩)

lemma side_eq (ho : Odd d) : 3*(if (true : Bool) then (2^d+1)/3 else 2^d-1) = 2^d+1 := by
  have h : 2^d ≡ 2 [MOD 3] := by
    obtain ⟨k,hk⟩ := ho
    rw [hk,pow_succ,pow_mul]
    simpa using ((show 2^2 ≡ 1 [MOD 3] by decide).pow k).mul_right 2
  unfold Nat.ModEq at h
  simp only [if_true]
  omega

lemma side_three (ho : Odd d) (b : Bool) : 3*(if (b : Bool) then (2^d+1)/3 else 2^d-1) ∣ 2^(2*d)-1 := by
  conv_rhs => rw [splitM d,← side_eq ho]
  cases b
  · change 3*(2^d-1) ∣ (2^d-1)*(3*(if (true : Bool) then (2^d+1)/3 else 2^d-1))
    rw [mul_comm 3 (2^d-1),← mul_assoc]
    exact dvd_mul_right _ _
  · exact dvd_mul_left _ _

lemma side_dvd (ho : Odd d) (b : Bool) : (if (b : Bool) then (2^d+1)/3 else 2^d-1) ∣ 2^(2*d)-1 :=
  (dvd_mul_left _ 3).trans (side_three ho b)

lemma side_mod (C : (Odd U ∧ Squarefree (2^(2*U)-1) ∧
    ∀ p : ℕ, p.Prime → p ∣ 2^(2*U)-1 → p-1 ∣ 2*U ∨ 2*U ∣ p-1)) (hd : d ∣ U) (b : Bool) :
    (if (b : Bool) then (2^d+1)/3 else 2^d-1) ≡ 1 [MOD U] ↔ 2^d ≡ 2 [MOD U] := by
  have h1 : 1 ≤ 2^d := Nat.one_le_pow _ _ (by decide)
  cases b
  · change 2^d-1 ≡ 1 [MOD U] ↔ _
    constructor
    · intro h
      simpa [Nat.sub_add_cancel h1] using h.add_right 1
    · intro h
      apply Nat.ModEq.add_right_cancel' 1
      simpa [Nat.sub_add_cancel h1]
  · constructor
    · intro h
      have he := h.mul_left 3
      rw [side_eq (C.1.of_dvd_nat hd)] at he
      exact Nat.ModEq.add_right_cancel' 1 he
    · intro h
      have hc : U.Coprime 3 := (commonCoprime C).coprime_dvd_left (dvd_mul_left _ 2)
      apply Nat.ModEq.cancel_left_of_coprime hc
      rw [side_eq (C.1.of_dvd_nat hd)]
      exact h.add_right 1

lemma eitherSide (hs : (1 < s ∧ s < U ∧ s ∣ U ∧ (2*s+1).Prime ∧ 2*s+1 ∣ 2^(2*d)-1)) (ho : Odd d) :
    ∃ b : Bool, 2*s+1 ∣ (if (b : Bool) then (2^d+1)/3 else 2^d-1) := by
  have h := hs.2.2.2.2
  rw [splitM d,← side_eq ho] at h
  have hp := hs.2.2.2.1
  rcases hp.dvd_mul.mp h with h1|h2
  · exact ⟨false,h1⟩
  · have hn : ¬2*s+1 ∣ 3 := by
      have hx := hs.1
      intro h3
      have := Nat.le_of_dvd (by decide : 0<3) h3
      omega
    exact ⟨true,(hp.dvd_mul.mp h2).resolve_left hn⟩

lemma side_active (C : (Odd U ∧ Squarefree (2^(2*U)-1) ∧
    ∀ p : ℕ, p.Prime → p ∣ 2^(2*U)-1 → p-1 ∣ 2*U ∨ 2*U ∣ p-1)) (hd : d ∣ U) {b : Bool}
    (hp : p.Prime) (h : p ∣ (∏ p ∈ ((((if (b : Bool) then (2^d+1)/3 else 2^d-1)) : ℕ).primeFactors.filter (fun p => ¬U ∣ p-1)), p)) :
    ∃ s, p = 2*s+1 ∧ (1 < s ∧ s < U ∧ s ∣ U ∧ (2*s+1).Prime ∧ 2*s+1 ∣ 2^(2*d)-1) := by
  have ho := C.1.of_dvd_nat hd
  have hs := blockSF C hd
  have hb := side_dvd ho b
  have hn := hs.squarefree_of_dvd hb
  obtain ⟨hpdiv,hnot⟩ := (partial_prime hn hp).mp h
  have h3 : p ≠ 3 := by
    rintro rfl
    apply Nat.squarefree_iff_prime_squarefree.mp hs 3 Nat.prime_three
    exact (Nat.mul_dvd_mul_left 3 hpdiv).trans (side_three ho b)
  have hv : p ∈ (((2^(2*d)-1) : ℕ).primeFactors.filter (fun p => ¬U ∣ p-1)) :=
    (visible_iff hs).mpr ⟨hp,hpdiv.trans hb,hnot⟩
  have hw : p ∉ (((2^(2*1)-1) : ℕ).primeFactors.filter (fun p => ¬U ∣ p-1)) := by
    intro hpv
    have hdv : p ∣ 3 := ((visible_iff (blockSF C (one_dvd U))).mp hpv).2.1
    exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdv)
  obtain ⟨s,he,hs,_⟩ := visible_out C hd (one_dvd U) (dvd_refl _) hv hw
  exact ⟨s,he,hs⟩

lemma side_sf (C : (Odd U ∧ Squarefree (2^(2*U)-1) ∧
    ∀ p : ℕ, p.Prime → p ∣ 2^(2*U)-1 → p-1 ∣ 2*U ∨ 2*U ∣ p-1)) (hd : d ∣ U) (b : Bool) :
    Squarefree ((if (b : Bool) then (2^d+1)/3 else 2^d-1)) :=
  (blockSF C hd).squarefree_of_dvd (side_dvd (C.1.of_dvd_nat hd) b)

lemma side_primes (C : (Odd U ∧ Squarefree (2^(2*U)-1) ∧
    ∀ p : ℕ, p.Prime → p ∣ 2^(2*U)-1 → p-1 ∣ 2*U ∨ 2*U ∣ p-1)) (hd : d ∣ U) {b : Bool} (hs : (1 < s ∧ s < U ∧ s ∣ U ∧ (2*s+1).Prime ∧ 2*s+1 ∣ 2^(2*d)-1)) :
    2*s+1 ∣ (∏ p ∈ ((((if (b : Bool) then (2^d+1)/3 else 2^d-1)) : ℕ).primeFactors.filter (fun p => ¬U ∣ p-1)), p) ↔ 2*s+1 ∣ (if (b : Bool) then (2^d+1)/3 else 2^d-1) := by
  rw [partial_prime (side_sf C hd b) hs.2.2.2.1]
  have hU := hs.2.1
  have hs1 := hs.1
  have hn : ¬U ∣ 2*s+1-1 := by
    rw [Nat.add_sub_cancel]
    intro h
    have hv := (Nat.coprime_two_right.mpr C.1).dvd_of_dvd_mul_left h
    exact (not_le.mpr hU) (Nat.le_of_dvd (by omega) hv)
  exact and_iff_left hn

lemma partial_odd (C : (Odd U ∧ Squarefree (2^(2*U)-1) ∧
    ∀ p : ℕ, p.Prime → p ∣ 2^(2*U)-1 → p-1 ∣ 2*U ∨ 2*U ∣ p-1)) (hd : d ∣ U) (b : Bool) :
    Odd ((∏ p ∈ ((((if (b : Bool) then (2^d+1)/3 else 2^d-1)) : ℕ).primeFactors.filter (fun p => ¬U ∣ p-1)), p)) := by
  have hx : 2 ∣ 2^(2*d) :=
    dvd_pow_self _ (by obtain ⟨k,hk⟩ := C.1.of_dvd_nat hd; omega)
  have h1 : 1 ≤ 2^(2*d) := Nat.one_le_pow _ _ (by decide)
  have ho : Odd (2^(2*d)-1) := by rw [Nat.odd_iff]; omega
  exact ho.of_dvd_nat ((partial_dvd _ _).trans (side_dvd (C.1.of_dvd_nat hd) b))

end

section
variable {U d s : ℕ}

lemma unitEmpty (h : (1 < s ∧ s < U ∧ s ∣ U ∧ (2*s+1).Prime ∧ 2*s+1 ∣ 2^(2*1)-1)) : False := by
  have h1 := h.1
  have hl := Nat.le_of_dvd (by decide : 0 < 2^(2*1)-1) h.2.2.2.2
  norm_num at hl
  omega

lemma firstLayer (C : (Odd U ∧ Squarefree (2^(2*U)-1) ∧
    ∀ p : ℕ, p.Prime → p ∣ 2^(2*U)-1 → p-1 ∣ 2*U ∨ 2*U ∣ p-1)) (hex : ∃ s, (1 < s ∧ s < U ∧ s ∣ U ∧ (2*s+1).Prime ∧ 2*s+1 ∣ 2^(2*U)-1)) :
    ∃ d, (1 < d ∧ d ∣ U ∧ (∃ s : ℕ, (1 < s ∧ s < U ∧ s ∣ U ∧ (2*s+1).Prime ∧ 2*s+1 ∣ 2^(2*d)-1)) ∧
      (∀ s : ℕ, (1 < s ∧ s < U ∧ s ∣ U ∧ (2*s+1).Prime ∧ 2*s+1 ∣ 2^(2*d)-1) → d ∣ s ∧ (2*s+1 ∣ 2^(2*d)-1 ∧ ∀ v : ℕ, 1 ≤ v → v < d → ¬2*s+1 ∣ 2^(2*v)-1)) ∧
      ∀ v : ℕ, v ∣ U → v < d → 2^v ≡ 2 [MOD U]) := by
  classical
  have hu : 0 < U := by obtain ⟨s,h⟩ := hex; have := h.2.1; omega
  have hx : ∃ k, k ∣ U ∧ ∃ s, (1 < s ∧ s < U ∧ s ∣ U ∧ (2*s+1).Prime ∧ 2*s+1 ∣ 2^(2*k)-1) := ⟨U,dvd_refl U,hex⟩
  let d := Nat.find hx
  obtain ⟨hd,hn⟩ : d ∣ U ∧ ∃ s, (1 < s ∧ s < U ∧ s ∣ U ∧ (2*s+1).Prime ∧ 2*s+1 ∣ 2^(2*d)-1) := Nat.find_spec hx
  have hpos := Nat.pos_of_dvd_of_pos hd hu
  refine ⟨d,?_,hd,hn,?_,?_⟩
  · obtain ⟨s,hs⟩ := hn
    by_contra! h
    have he : d=1 := by omega
    exact unitEmpty (he ▸ hs)
  · intro s hs
    have hmin (t : ℕ) (ht : 0 < t) (hdv : 2*s+1 ∣ 2^(2*t)-1) : d ∣ t := by
      have h := Nat.dvd_gcd hs.2.2.2.2 hdv
      rw [pow_mul,pow_mul,Nat.pow_sub_one_gcd_pow_sub_one,← pow_mul] at h
      have hg : d ≤ d.gcd t := Nat.find_min' hx
        ⟨(Nat.gcd_dvd_left d t).trans hd,s,hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,h⟩
      have he := le_antisymm hg (Nat.le_of_dvd hpos (Nat.gcd_dvd_left d t))
      exact he.symm ▸ Nat.gcd_dvd_right d t
    have hs1 := hs.1
    refine ⟨hmin s (by omega) (own hs.2.2.2.1),hs.2.2.2.2,?_⟩
    exact fun v hv hlt hdiv => (not_le.mpr hlt) (Nat.le_of_dvd hv (hmin v hv hdiv))
  · intro v hv hvd
    by_contra hne
    have sf := side_sf C hv false
    have hnot : (∏ p ∈ ((((if (false : Bool) then (2^v+1)/3 else 2^v-1)) : ℕ).primeFactors.filter (fun p => ¬U ∣ p-1)), p) ≠ 1 := by
      intro h1
      apply hne
      apply (side_mod C hv false).mp
      simpa only [h1] using visible_congr sf U
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hnot
    obtain ⟨s,_,hs⟩ := side_active C hv (b := false) hp hpd
    exact (not_le.mpr hvd) (show d ≤ v from Nat.find_min' hx ⟨hv,s,hs⟩)

lemma rigid (F : (1 < d ∧ d ∣ U ∧ (∃ s : ℕ, (1 < s ∧ s < U ∧ s ∣ U ∧ (2*s+1).Prime ∧ 2*s+1 ∣ 2^(2*d)-1)) ∧
      (∀ s : ℕ, (1 < s ∧ s < U ∧ s ∣ U ∧ (2*s+1).Prime ∧ 2*s+1 ∣ 2^(2*d)-1) → d ∣ s ∧ (2*s+1 ∣ 2^(2*d)-1 ∧ ∀ v : ℕ, 1 ≤ v → v < d → ¬2*s+1 ∣ 2^(2*v)-1)) ∧
      ∀ v : ℕ, v ∣ U → v < d → 2^v ≡ 2 [MOD U])) :
    d.Prime ∨ 2^d ≡ 2 [MOD U] := by
  by_cases hp : d.Prime
  · exact Or.inl hp
  right
  have hd1 := F.1
  have hd : d ≠ 1 := by omega
  have hmp := Nat.minFac_prime hd
  have hlt : d.minFac < d := lt_of_le_of_ne (Nat.minFac_le (by omega))
    (by intro eq; rw [eq] at hmp; contradiction)
  obtain ⟨k,hk⟩ := Nat.minFac_dvd d
  have hm2 := hmp.two_le
  have hk1 : 1 < k := by
    by_contra! h
    have h1 := Nat.mul_le_mul_left d.minFac h
    rw [mul_one,← hk] at h1
    omega
  have hkm : k < d := by
    have h2 := Nat.mul_le_mul_right k hm2
    omega
  have hkd : k ∣ d := hk ▸ dvd_mul_left _ _
  have hh := F.2.2.2.2 _ ((Nat.minFac_dvd d).trans F.2.1) hlt
  have hi := F.2.2.2.2 _ (hkd.trans F.2.1) hkm
  have he : 2^d ≡ 2 [MOD U] := by
    conv_lhs => rw [hk,pow_mul]
    exact (hh.pow k).trans hi
  exact he

lemma cluster (F : (1 < d ∧ d ∣ U ∧ (∃ s : ℕ, (1 < s ∧ s < U ∧ s ∣ U ∧ (2*s+1).Prime ∧ 2*s+1 ∣ 2^(2*d)-1)) ∧
      (∀ s : ℕ, (1 < s ∧ s < U ∧ s ∣ U ∧ (2*s+1).Prime ∧ 2*s+1 ∣ 2^(2*d)-1) → d ∣ s ∧ (2*s+1 ∣ 2^(2*d)-1 ∧ ∀ v : ℕ, 1 ≤ v → v < d → ¬2*s+1 ∣ 2^(2*v)-1)) ∧
      ∀ v : ℕ, v ∣ U → v < d → 2^v ≡ 2 [MOD U])) (C : (Odd U ∧ Squarefree (2^(2*U)-1) ∧
    ∀ p : ℕ, p.Prime → p ∣ 2^(2*U)-1 → p-1 ∣ 2*U ∨ 2*U ∣ p-1)) (hr : 2^d ≡ 2 [MOD U]) :
    ∃ N : ℕ, (Squarefree N ∧ ¬N.Prime ∧ 2*U < N ∧ 2*U ∣ N-1 ∧
      (∀ p : ℕ, p.Prime → p ∣ N → p-1 ∣ N-1 ∧ ∃ s : ℕ, p = 2*s+1 ∧
        (1 < s ∧ s < U ∧ s ∣ U ∧ (2*s+1).Prime ∧ 2*s+1 ∣ 2^(2*d)-1) ∧ (2*s+1 ∣ 2^(2*d)-1 ∧ ∀ v : ℕ, 1 ≤ v → v < d → ¬2*s+1 ∣ 2^(2*v)-1)) ∧
      ∃ b : Bool, N ∣ (if (b : Bool) then (2^d+1)/3 else 2^d-1)) := by
  obtain ⟨s,hs⟩ := F.2.2.1
  obtain ⟨b,hb⟩ := eitherSide hs (C.1.of_dvd_nat F.2.1)
  let N := (∏ p ∈ ((((if (b : Bool) then (2^d+1)/3 else 2^d-1)) : ℕ).primeFactors.filter (fun p => ¬U ∣ p-1)), p)
  have sf := side_sf C F.2.1 b
  have hsN : 2*s+1 ∣ N := (side_primes C F.2.1 hs).mpr hb
  have hsf : Squarefree N := sf.squarefree_of_dvd (partial_dvd _ _)
  have hpos : 0 < N := Nat.pos_of_ne_zero hsf.ne_zero
  have h1 := (visible_congr sf U).symm.trans ((side_mod C F.2.1 b).mpr hr)
  have hud : U ∣ N-1 := (Nat.modEq_iff_dvd' hpos).mp h1.symm
  have ho : Odd N := partial_odd C F.2.1 b
  have h2 : 2 ∣ N-1 := by obtain ⟨k,hk⟩ := ho; omega
  have h2u := (Nat.coprime_two_left.mpr C.1).mul_dvd_of_dvd_of_dvd h2 hud
  have hls := Nat.le_of_dvd hpos hsN
  have hs1 := hs.1
  have hsu := hs.2.1
  have hlarge := Nat.le_of_dvd (show 0<N-1 by omega) h2u
  refine ⟨N,hsf,?_,by omega,h2u,?_,b,partial_dvd _ _⟩
  · intro hp
    have he := (Nat.prime_dvd_prime_iff_eq hs.2.2.2.1 hp).mp hsN
    omega
  · intro p hp hpp
    obtain ⟨t,rfl,ht⟩ := side_active C F.2.1 hp hpp
    refine ⟨?_,t,rfl,ht,(F.2.2.2.1 t ht).2⟩
    rw [Nat.add_sub_cancel]
    exact (Nat.mul_dvd_mul_left 2 ht.2.2.1).trans h2u

lemma splitSides (F : (1 < d ∧ d ∣ U ∧ (∃ s : ℕ, (1 < s ∧ s < U ∧ s ∣ U ∧ (2*s+1).Prime ∧ 2*s+1 ∣ 2^(2*d)-1)) ∧
      (∀ s : ℕ, (1 < s ∧ s < U ∧ s ∣ U ∧ (2*s+1).Prime ∧ 2*s+1 ∣ 2^(2*d)-1) → d ∣ s ∧ (2*s+1 ∣ 2^(2*d)-1 ∧ ∀ v : ℕ, 1 ≤ v → v < d → ¬2*s+1 ∣ 2^(2*v)-1)) ∧
      ∀ v : ℕ, v ∣ U → v < d → 2^v ≡ 2 [MOD U])) (C : (Odd U ∧ Squarefree (2^(2*U)-1) ∧
    ∀ p : ℕ, p.Prime → p ∣ 2^(2*U)-1 → p-1 ∣ 2*U ∨ 2*U ∣ p-1)) (hne : ¬2^d ≡ 2 [MOD U]) :
    d.Prime ∧ ∀ b : Bool, ∃ s, (1 < s ∧ s < U ∧ s ∣ U ∧ (2*s+1).Prime ∧ 2*s+1 ∣ 2^(2*d)-1) ∧ 2*s+1 ∣ (if (b : Bool) then (2^d+1)/3 else 2^d-1) := by
  refine ⟨(rigid F).resolve_right hne,?_⟩
  intro b
  have sf := side_sf C F.2.1 b
  have hn : (∏ p ∈ ((((if (b : Bool) then (2^d+1)/3 else 2^d-1)) : ℕ).primeFactors.filter (fun p => ¬U ∣ p-1)), p) ≠ 1 := by
    intro h1
    apply hne
    apply (side_mod C F.2.1 b).mp
    simpa only [h1] using visible_congr sf U
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hn
  obtain ⟨s,rfl,hs⟩ := side_active C F.2.1 hp hpd
  exact ⟨s,hs,hpd.trans (partial_dvd _ _)⟩

end

section
variable {U : ℕ}

lemma threeFactors (C : (Odd U ∧ Squarefree (2^(2*U)-1) ∧
    ∀ p : ℕ, p.Prime → p ∣ 2^(2*U)-1 → p-1 ∣ 2*U ∨ 2*U ∣ p-1)) (hex : ∃ s, (1 < s ∧ s < U ∧ s ∣ U ∧ (2*s+1).Prime ∧ 2*s+1 ∣ 2^(2*U)-1)) :
    ∃ d a b : ℕ, 1 < d ∧ 1 < a ∧ 1 < b ∧ U = d*a*b := by
  obtain ⟨d,hd,hdU,he,hall,_⟩ := firstLayer C hex
  obtain ⟨s,t,hs,ht,hn,_⟩ := forkPair C hdU he
  have hsd := (hall s hs).1
  have htd := (hall t ht).1
  have hne : s ≠ d := by rintro rfl; exact hn htd
  obtain ⟨a,ha⟩ := hsd
  obtain ⟨b,hb⟩ := hs.2.2.1
  have hs1 := hs.1
  have hsu := hs.2.1
  have ha1 : 1 < a := by
    by_contra! h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
    · rw [h0,mul_zero] at ha; omega
    · rw [h1,mul_one] at ha; omega
  have hb1 : 1 < b := by
    by_contra! h
    have h' := Nat.mul_le_mul_left s h
    rw [mul_one] at h'
    omega
  exact ⟨d,a,b,hd,ha1,hb1,by rw [← ha,hb]⟩

lemma cubeBound (C : (Odd U ∧ Squarefree (2^(2*U)-1) ∧
    ∀ p : ℕ, p.Prime → p ∣ 2^(2*U)-1 → p-1 ∣ 2*U ∨ 2*U ∣ p-1)) (hex : ∃ s, (1 < s ∧ s < U ∧ s ∣ U ∧ (2*s+1).Prime ∧ 2*s+1 ∣ 2^(2*U)-1)) :
    U.minFac^3 ≤ U := by
  obtain ⟨d,a,b,hd,ha,hb,he⟩ := threeFactors C hex
  have h1 := Nat.minFac_le_of_dvd hd (show d ∣ U from
    he.symm ▸ dvd_mul_of_dvd_left (dvd_mul_right d a) b)
  have h2 := Nat.minFac_le_of_dvd ha (show a ∣ U from
    he.symm ▸ dvd_mul_of_dvd_left (dvd_mul_left a d) b)
  have h3 := Nat.minFac_le_of_dvd hb (show b ∣ U from he.symm ▸ dvd_mul_left b (d*a))
  rw [pow_succ,sq]
  exact (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3).trans_eq he.symm

end

/-- A squarefree composite on one side with all primes at the same exact order. -/
def H1 : Prop :=
  ∀ U d N : ℕ, 1 < U → (Odd U ∧ Squarefree (2^(2*U)-1) ∧
    ∀ p : ℕ, p.Prime → p ∣ 2^(2*U)-1 → p-1 ∣ 2*U ∨ 2*U ∣ p-1) →
    ((InA334797 (2*U+1) ∧ ∃ s : ℕ, (1 < s ∧ s < U ∧ s ∣ U ∧ (2*s+1).Prime ∧ 2*s+1 ∣ 2^(2*U)-1) ∧ ¬ 2*s+1 ∣ 2*U-1) ∨
     (InA334797 (4*U+1) ∧ ¬Squarefree U ∧ Squarefree (2^(4*U)-1))) →
    5 ≤ U.minFac → U.minFac^3 ≤ U → 1 < d → d ∣ U →
    (∀ v : ℕ, v ∣ U → v < d → 2^v ≡ 2 [MOD U]) →
    (∀ s : ℕ, (1 < s ∧ s < U ∧ s ∣ U ∧ (2*s+1).Prime ∧ 2*s+1 ∣ 2^(2*d)-1) → d ∣ s ∧ (2*s+1 ∣ 2^(2*d)-1 ∧ ∀ v : ℕ, 1 ≤ v → v < d → ¬2*s+1 ∣ 2^(2*v)-1)) →
    (∃ s t : ℕ, (1 < s ∧ s < U ∧ s ∣ U ∧ (2*s+1).Prime ∧ 2*s+1 ∣ 2^(2*d)-1) ∧ (1 < t ∧ t < U ∧ t ∣ U ∧ (2*t+1).Prime ∧ 2*t+1 ∣ 2^(2*d)-1) ∧ ¬s ∣ t ∧ ¬t ∣ s) →
    2^d ≡ 2 [MOD U] → (Squarefree N ∧ ¬N.Prime ∧ 2*U < N ∧ 2*U ∣ N-1 ∧
      (∀ p : ℕ, p.Prime → p ∣ N → p-1 ∣ N-1 ∧ ∃ s : ℕ, p = 2*s+1 ∧
        (1 < s ∧ s < U ∧ s ∣ U ∧ (2*s+1).Prime ∧ 2*s+1 ∣ 2^(2*d)-1) ∧ (2*s+1 ∣ 2^(2*d)-1 ∧ ∀ v : ℕ, 1 ≤ v → v < d → ¬2*s+1 ∣ 2^(2*v)-1)) ∧
      ∃ b : Bool, N ∣ (if (b : Bool) then (2^d+1)/3 else 2^d-1)) → False

/-- A prime first exponent with an exceptional prime on each side. -/
def H2 : Prop :=
  ∀ U d : ℕ, 1 < U → (Odd U ∧ Squarefree (2^(2*U)-1) ∧
    ∀ p : ℕ, p.Prime → p ∣ 2^(2*U)-1 → p-1 ∣ 2*U ∨ 2*U ∣ p-1) →
    ((InA334797 (2*U+1) ∧ ∃ s : ℕ, (1 < s ∧ s < U ∧ s ∣ U ∧ (2*s+1).Prime ∧ 2*s+1 ∣ 2^(2*U)-1) ∧ ¬ 2*s+1 ∣ 2*U-1) ∨
     (InA334797 (4*U+1) ∧ ¬Squarefree U ∧ Squarefree (2^(4*U)-1))) →
    5 ≤ U.minFac → U.minFac^3 ≤ U → 1 < d → d ∣ U →
    (∀ v : ℕ, v ∣ U → v < d → 2^v ≡ 2 [MOD U]) →
    (∀ s : ℕ, (1 < s ∧ s < U ∧ s ∣ U ∧ (2*s+1).Prime ∧ 2*s+1 ∣ 2^(2*d)-1) → d ∣ s ∧ (2*s+1 ∣ 2^(2*d)-1 ∧ ∀ v : ℕ, 1 ≤ v → v < d → ¬2*s+1 ∣ 2^(2*v)-1)) →
    (∃ s t : ℕ, (1 < s ∧ s < U ∧ s ∣ U ∧ (2*s+1).Prime ∧ 2*s+1 ∣ 2^(2*d)-1) ∧ (1 < t ∧ t < U ∧ t ∣ U ∧ (2*t+1).Prime ∧ 2*t+1 ∣ 2^(2*d)-1) ∧ ¬s ∣ t ∧ ¬t ∣ s) →
    d.Prime → ¬2^d ≡ 2 [MOD U] →
    (∀ b : Bool, ∃ s : ℕ, (1 < s ∧ s < U ∧ s ∣ U ∧ (2*s+1).Prime ∧ 2*s+1 ∣ 2^(2*d)-1) ∧ 2*s+1 ∣ (if (b : Bool) then (2^d+1)/3 else 2^d-1)) → False

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a334797.main := by
  intro h₁ h₂
  have close (U : ℕ) (C : (Odd U ∧ Squarefree (2^(2*U)-1) ∧
    ∀ p : ℕ, p.Prime → p ∣ 2^(2*U)-1 → p-1 ∣ 2*U ∨ 2*U ∣ p-1)) (hu : 1 < U)
      (hex : ∃ s : ℕ, (1 < s ∧ s < U ∧ s ∣ U ∧ (2*s+1).Prime ∧ 2*s+1 ∣ 2^(2*U)-1)) (shape : ((InA334797 (2*U+1) ∧ ∃ s : ℕ, (1 < s ∧ s < U ∧ s ∣ U ∧ (2*s+1).Prime ∧ 2*s+1 ∣ 2^(2*U)-1) ∧ ¬ 2*s+1 ∣ 2*U-1) ∨
     (InA334797 (4*U+1) ∧ ¬Squarefree U ∧ Squarefree (2^(4*U)-1)))) : False := by
    obtain ⟨d,F⟩ := firstLayer C hex
    have hi := forkPair C F.2.1 F.2.2.1
    have h₅ := minFive C hu
    have hc := cubeBound C hex
    by_cases h : 2^d ≡ 2 [MOD U]
    · obtain ⟨N,hN⟩ := cluster F C h
      exact h₁ U d N hu C shape h₅ hc F.1 F.2.1 F.2.2.2.2 F.2.2.2.1 hi h hN
    · obtain ⟨hp,hb⟩ := splitSides F C h
      exact h₂ U d hu C shape h₅ hc F.1 F.2.1 F.2.2.2.2 F.2.2.2.1 hi hp h hb
  apply Prior.reduce_exponent
  · intro U hu ho _ hq hs s hs1 hsU hd hp
    by_contra hn
    have hac : (1 < s ∧ s < U ∧ s ∣ U ∧ (2*s+1).Prime ∧ 2*s+1 ∣ 2^(2*U)-1) := ⟨hs1,hsU,hd,hp,(own hp).trans
      (Nat.pow_sub_one_dvd_pow_sub_one 2 (Nat.mul_dvd_mul_left 2 hd))⟩
    have C : (Odd U ∧ Squarefree (2^(2*U)-1) ∧
    ∀ p : ℕ, p.Prime → p ∣ 2^(2*U)-1 → p-1 ∣ 2*U ∨ 2*U ∣ p-1) := ⟨ho,hs,by simpa using hq.2⟩
    exact close U C hu ⟨s,hac⟩ (Or.inl ⟨hq,s,hac,hn⟩)
  · intro U hu ho hf hq hs
    exact (close U (quarterConditions ho hq hs) hu (quarterActive hu ho hq hs)
      (Or.inr ⟨hq,hf,hs⟩)).elim

end OMA.R_oeis_a334797_R2
