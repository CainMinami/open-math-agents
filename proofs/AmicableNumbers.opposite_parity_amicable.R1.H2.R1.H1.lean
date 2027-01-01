import OMAReductions.R_AmicableNumbers_opposite_parity_amicable_R1_H2_R1

/-! A valuation test for opposite-parity amicable pairs.
An inert prime dividing the Mersenne factor to an odd exponent
must also divide the sum of divisors of the odd square part.
At five this gives a test purely on the exponents of the root. -/
-- Credit: @kumagi

open ArithmeticFunction Finset OMA.R_AmicableNumbers_opposite_parity_amicable_R1_H2_R1
open scoped ArithmeticFunction.sigma
namespace MixedValuation

lemma local_five {r : ℕ} (hr : r.Prime) (a : ℕ) :
    (σ 1 (r^(2*a))).factorization 5 =
      if r%5 = 1 then (2*a+1).factorization 5 else 0 := by
  have hp : Nat.Prime 5 := by decide
  have : Fact (Nat.Prime 5) := ⟨hp⟩
  have g := OMA.R_AmicableNumbers_opposite_parity_amicable_R1.geometric hr (2*a)
  rw [← pow_succ'] at g
  have hr1 := hr.one_lt
  split
  · next h =>
    have h5 : 5 ∣ r-1 := by omega
    have hu : ¬5 ∣ r := by omega
    have he := padicValNat.pow_sub_pow (by decide : Odd 5) hr1 h5 hu
      (show 2*a+1 ≠ 0 by omega)
    rw [one_pow, ← g, Nat.add_sub_cancel, ← Nat.factorization_def _ hp,
      Nat.factorization_mul (by omega) (sigma_pos 1 _ (pow_ne_zero _ hr.ne_zero)).ne',
      Finsupp.add_apply, Nat.factorization_def (r-1) hp] at he
    rw [Nat.factorization_def (2*a+1) hp]
    exact Nat.add_left_cancel he
  · next h =>
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have hpow : (r : ZMod 5)^(2*a+1) = 1 := by
      have hg := congrArg (fun x : ℕ => (x : ZMod 5)) g
      rw [Nat.cast_add,Nat.cast_mul,(ZMod.natCast_eq_zero_iff _ _).mpr hd,
        mul_zero,zero_add,Nat.cast_one,Nat.cast_pow] at hg
      exact hg.symm
    have hn : (r : ZMod 5) ≠ 0 := by
      intro hz
      rw [hz,zero_pow (by omega)] at hpow
      exact zero_ne_one hpow
    have hf : (r : ZMod 5)^4 = 1 := ZMod.pow_card_sub_one_eq_one hn
    have hs : (r : ZMod 5)^2 = 1 := by
      have hh := congrArg (fun x : ZMod 5 => x^2) hpow
      rw [← pow_mul,show (2*a+1)*2 = 4*a+2 by ring,pow_add,pow_mul,hf,one_pow,one_mul,one_pow] at hh
      exact hh
    rw [pow_succ,pow_mul,hs,one_pow,one_mul] at hpow
    exact h (by rw [← ZMod.val_natCast,hpow,ZMod.val_one])

theorem square_five {x : ℕ} (hx : 0 < x) :
    (σ 1 (x^2)).factorization 5 =
      ∑ r ∈ x.primeFactors, if r%5 = 1 then (2*x.factorization r+1).factorization 5 else 0 := by
  rw [isMultiplicative_sigma.multiplicative_factorization _ (pow_ne_zero 2 hx.ne'),
    Finsupp.prod, Nat.support_factorization, Nat.primeFactors_pow x (by decide : 2 ≠ 0)]
  have hpos (r : ℕ) (hr : r ∈ x.primeFactors) :
      σ 1 (r ^ (x^2).factorization r) ≠ 0 :=
    (sigma_pos 1 _ (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hr).ne_zero)).ne'
  rw [Nat.factorization_prod_apply hpos]
  refine sum_congr rfl fun r hr => ?_
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  exact local_five (Nat.prime_of_mem_primeFactors hr) _

/-- The valuation of the common sum is at least the next even integer
at or above the valuation of M. This also restricts the first root alone. -/
theorem rounded {e x y M p : ℕ} (hM : M ≠ 0) (hx : 0 < x)
    (hn : M ∣ x^2+2*y^2) (hs : M*σ 1 (x^2) = 2^e*x^2+y^2)
    (hp : p.Prime) (hj : jacobiSym (-2) p = -1) :
    p ^ ((M.factorization p + 1)/2) ∣ x.gcd y ∧
    M.factorization p % 2 ≤ (σ 1 (x^2)).factorization p := by
  by_cases hd : p ∣ M
  · have h := multiplicity hn (Nat.mem_primeFactors.mpr ⟨hp,hd,hM⟩) hj
    refine ⟨h,?_⟩
    obtain ⟨u,v⟩ := Nat.dvd_gcd_iff.mp h
    have hx0 := (sigma_pos 1 _ (pow_ne_zero 2 hx.ne')).ne'
    have hd' : p^(((M.factorization p + 1)/2)*2) ∣ M*σ 1 (x^2) := by
      rw [hs,pow_mul]
      exact dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd u 2) _) (pow_dvd_pow_of_dvd v 2)
    have le := (hp.pow_dvd_iff_le_factorization (mul_ne_zero hM hx0)).mp hd'
    rw [Nat.factorization_mul hM hx0,Finsupp.add_apply] at le
    omega
  · simp [Nat.factorization_eq_zero_of_not_dvd hd]

/-- An exact balance on the two roots. It involves only the primes
1 mod 5 in each root, not the factorizations of their divisor sums. -/
theorem balance {e x y M : ℕ} (hM : M ≠ 0) (hx : 0 < x) (hy : 0 < y)
    (hn : M ∣ x^2+2*y^2) (hs : M*σ 1 (x^2) = 2^e*x^2+y^2)
    (hy' : σ 1 (y^2) = M*σ 1 (x^2)) :
    let weight := fun z : ℕ =>
      ∑ r ∈ z.primeFactors, if r%5 = 1 then (2*z.factorization r+1).factorization 5 else 0
    weight y = M.factorization 5 + weight x ∧ M.factorization 5 % 2 ≤ weight x := by
  dsimp only
  rw [← square_five hx,← square_five hy,hy',
    Nat.factorization_mul hM (sigma_pos 1 _ (pow_ne_zero 2 hx.ne')).ne',Finsupp.add_apply]
  exact ⟨rfl,(rounded hM hx hn hs (by decide : Nat.Prime 5) (by norm_num)).2⟩

/-- A pretest on the first root before forming the proposed partner. -/
theorem forced_exponent {e x y M : ℕ} (hM : M ≠ 0) (hx : 0 < x)
    (hn : M ∣ x^2+2*y^2) (hs : M*σ 1 (x^2) = 2^e*x^2+y^2)
    (ho : Odd (M.factorization 5)) :
    ∃ r ∈ x.primeFactors, r%5 = 1 ∧ x.factorization r % 5 = 2 := by
  have h := (rounded hM hx hn hs (by decide : Nat.Prime 5) (by norm_num)).2
  rw [square_five hx, Nat.odd_iff.mp ho] at h
  by_contra! he
  have hz : (∑ r ∈ x.primeFactors,
      if r%5 = 1 then (2*x.factorization r+1).factorization 5 else 0) = 0 := by
    refine sum_eq_zero fun r hr => ?_
    split
    · next h1 =>
      have h2 := he r hr h1
      exact Nat.factorization_eq_zero_of_not_dvd (by omega)
    · rfl
  omega

end MixedValuation

-- Adapted from my pointwise reconstruction in #428799.
theorem OMA.solution : OMA.R_AmicableNumbers_opposite_parity_amicable_R1_H2_R1.H1 := by
  intro e x he hx
  let a := 2^e*x^2
  let M := 2^(e+1)-1
  let N := M*σ 1 (x^2)
  have hM : M ≠ 0 := Nat.sub_ne_zero_of_lt
    (Nat.one_lt_pow (by omega) (by decide : 1 < 2))
  have ev : Even a := (even_iff_two_dvd.mpr (dvd_pow_self 2 he.ne')).mul_right _
  have hs : σ 1 a = N := by
    unfold a N M
    rw [isMultiplicative_sigma.map_mul_of_coprime
      ((Nat.coprime_two_left.mpr (hx.pow (n := 2))).pow_left e), power_sum]
  constructor
  · rintro ⟨b,h,ob⟩
    have hn : N = a+b := hs.symm.trans h.left
    have hod : Odd (σ 1 b) := by rw [h.right,add_comm]; exact ob.add_even ev
    obtain ⟨y,hy⟩ := OMA.R_AmicableNumbers_opposite_parity_amicable_R1.square_seed ob hod
    rw [← sq] at hy
    have eq : M*σ 1 (x^2) = 2^e*x^2+y^2 := hn.trans (by rw [hy])
    have hd := norm_dvd e x y eq
    have req := orders e x y hx.pos hd
    dsimp only
    rw [show (2^(e+1)-1)*σ 1 (x^2) - 2^e*x^2 = b from Nat.sub_eq_of_eq_add' hn,
      show Nat.sqrt b = y by rw [hy,Nat.sqrt_eq']]
    exact ⟨ob,hy,req.1,req.2,fun _ hp hj =>
      (MixedValuation.rounded hM hx.pos hd eq (Nat.prime_of_mem_primeFactors hp) hj).1,
      h.right.trans hn.symm⟩
  · rintro ⟨ob,_,_,_,_,eb⟩
    have ha : 0 < a := Nat.mul_pos (by positivity) (pow_pos hx.pos _)
    have le : a ≤ N := by
      rw [← hs, sigma_one_apply]
      exact Finset.single_le_sum (f := fun n : ℕ => n) (fun _ _ => Nat.zero_le _)
        (Nat.mem_divisors_self a ha.ne')
    change Odd (N-a) at ob
    have hne : a ≠ N-a := fun h => (Nat.not_even_iff_odd.mpr ob) (h ▸ ev)
    exact ⟨N-a,⟨hs.trans (Nat.add_sub_of_le le).symm,
      eb.trans (Nat.add_sub_of_le le).symm,hne⟩,ob⟩
