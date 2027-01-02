import OMAReductions.R_oeis_a198245_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# From composite moduli to prime quarter sums

H1 handles complete periods and the reflected quarter.
H2 projects to a prime divisor and excludes other primes one at a time.
H3 identifies the Euler number by a telescoping binomial transform.

Moduli supported on 3 and 5 have nonvanishing sums modulo 25 or 27
above the given bound. H4 is the remaining finite-set problem. Its
failure would give a directed cycle on primes greater than 5, with
an edge from p to q when p divides q squared minus the sign of q
modulo four. It does not assume that such edges are reciprocal.

Related reference: Cosgrave and Dilcher, Acta Arithmetica 161 (2013),
47–67, Corollary 2(a), doi:10.4064/aa161-1-4.
-/
namespace OMA.R_oeis_a198245_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a198245

private noncomputable def rowSum (m d k : ℕ) : ZMod m :=
  ∑ j ∈ Finset.range k, if j.Coprime d then ((j : ZMod m)⁻¹)^2 else 0

private def checkRows (m d : ℕ) : Prop :=
  rowSum m d (3*d) = 0 ∧
    ∀ a : Fin 12, a.val%2 = 1 → rowSum m d (a.val*d/4+1) ≠ 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem rows : checkRows 25 25 ∧ checkRows 25 75 ∧
    checkRows 27 27 ∧ checkRows 27 135 := by
  unfold checkRows
  decide +kernel

private theorem noSmall (n m d : ℕ) (hm : m ∣ d) (hd : d ∣ n) (hn : Odd n)
    (ld : 1 < d) (supp : ∀ q : ℕ, q.Prime → q ∣ n → q ∣ d)
    (trial : checkRows m d)
    (van : (∑ j ∈ (Finset.Icc 1 (n/4)).filter (fun j => j.Coprime n),
        ((j : ZMod n)⁻¹)^2) = 0) : False := by
  have rep (k : ℕ) : rowSum m d (3*d+k) = rowSum m d k := by
    have hz := trial.1
    unfold rowSum at hz ⊢
    rw [Finset.sum_range_add,hz,zero_add]
    apply Finset.sum_congr rfl
    intro j _
    rw [add_comm]
    simp only [Nat.coprime_add_mul_right_left,Nat.cast_add,Nat.cast_mul,
      (ZMod.natCast_eq_zero_iff d m).mpr hm,mul_zero,add_zero]
  have never (a : ℕ) (ha : a%2 = 1) : rowSum m d (a*d/4+1) ≠ 0 := by
    induction a using Nat.strong_induction_on with
    | h a ih =>
      by_cases l : a < 12
      · exact trial.2 ⟨a,l⟩ ha
      have e : a*d/4+1 = 3*d+((a-12)*d/4+1) := by
        have : a*d = (a-12)*d+12*d := by rw [← add_mul,Nat.sub_add_cancel (by omega)]
        omega
      rw [e,rep]
      exact ih _ (by omega) (by omega)
  have witness := hd
  obtain ⟨a,ea⟩ := witness
  rw [mul_comm] at ea
  have oa := Nat.odd_iff.mp (hn.of_dvd_nat (show a ∣ n by rw [ea];exact dvd_mul_right _ _))
  have non := never a oa
  rw [← ea] at non
  apply non
  let f := ZMod.castHom (hm.trans hd) (ZMod m)
  have v := congrArg f van
  rw [map_sum,map_zero] at v
  unfold rowSum
  rw [← Finset.sum_filter]
  refine Eq.trans ?_ v
  have eq : (Finset.range (n/4+1)).filter (fun j => j.Coprime d) =
      (Finset.Icc 1 (n/4)).filter (fun j => j.Coprime n) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Icc]
    constructor
    · rintro ⟨jl,c⟩
      have : j ≠ 0 := by
        intro h
        rw [h,Nat.coprime_zero_left] at c
        omega
      refine ⟨⟨by omega,by omega⟩,?_⟩
      by_contra no
      obtain ⟨q,hq,g⟩ := Nat.exists_prime_and_dvd (show j.gcd n ≠ 1 from no)
      obtain ⟨u,w⟩ := Nat.dvd_gcd_iff.mp g
      exact hq.not_dvd_one (c.gcd_eq_one ▸ Nat.dvd_gcd u (supp q hq w))
    · exact fun h => ⟨by omega,h.2.of_dvd_right hd⟩
  rw [eq]
  apply Finset.sum_congr rfl
  intro i hi
  have c := (Finset.mem_filter.mp hi).2
  have e := congrArg f (ZMod.coe_mul_inv_eq_one i c)
  rw [map_mul,map_natCast,map_one] at e
  rw [map_pow,ZMod.inv_eq_of_mul_eq_one _ _ _ e]

private theorem largePrime (n : ℕ) (ln : 2760 < n) (hn : Odd n)
    (van : (∑ j ∈ (Finset.Icc 1 (n/4)).filter (fun j => j.Coprime n),
        ((j : ZMod n)⁻¹)^2) = 0) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 5 < p := by
  by_contra! none
  have small (q : ℕ) (hq : q.Prime) (dq : q ∣ n) : q = 3 ∨ q = 5 := by
    have u := none q hq dq
    have l := hq.two_le
    have o := Nat.odd_iff.mp (hn.of_dvd_nat dq)
    omega
  by_cases h : 25 ∣ n
  · by_cases t : 3 ∣ n
    · have dn : 75 ∣ n := (by decide : Nat.Coprime 3 25).mul_dvd_of_dvd_of_dvd t h
      refine noSmall n 25 75 (by decide) dn hn (by decide) ?_ rows.2.1 van
      intro q hq dq
      rcases small _ hq dq with rfl|rfl <;> decide
    refine noSmall n 25 25 (dvd_refl _) h hn (by decide) ?_ rows.1 van
    intro q hq dq
    rcases small _ hq dq with rfl|rfl
    · exact False.elim (t dq)
    decide
  by_cases g : 27 ∣ n
  · by_cases t : 5 ∣ n
    · have dn : 135 ∣ n := (by decide : Nat.Coprime 5 27).mul_dvd_of_dvd_of_dvd t g
      refine noSmall n 27 135 (by decide) dn hn (by decide) ?_ rows.2.2.2 van
      intro q hq dq
      rcases small _ hq dq with rfl|rfl <;> decide
    refine noSmall n 27 27 (dvd_refl _) g hn (by decide) ?_ rows.2.2.1 van
    intro q hq dq
    rcases small _ hq dq with rfl|rfl
    · decide
    exact False.elim (t dq)
  have nn : n ≠ 0 := by omega
  have d : n ∣ 45 := by
    rw [← Nat.factorization_le_iff_dvd nn (by decide)]
    intro q
    by_cases hp : q.Prime
    · by_cases dq : q ∣ n
      · rcases small q hp dq with rfl|rfl
        · have lt : ¬ 3 ≤ n.factorization 3 :=
            fun l => g (((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization nn).mpr l)
          rw [show Nat.factorization 45 3 = 2 by decide +kernel]
          omega
        · have lt : ¬ 2 ≤ n.factorization 5 :=
            fun l => h (((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization nn).mpr l)
          rw [show Nat.factorization 45 5 = 1 by decide +kernel]
          omega
      rw [Nat.factorization_eq_zero_of_not_dvd dq]
      exact Nat.zero_le _
    rw [Nat.factorization_eq_zero_of_not_prime n hp]
    exact Nat.zero_le _
  have := Nat.le_of_dvd (by decide : 0 < 45) d
  omega

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → (∑ j ∈ Finset.range (p/2+1), ((j : ZMod p)⁻¹)^2) = 0 ∧
    ∀ m : ℕ, Odd m → (∑ j ∈ Finset.range (m*p/4+1), ((j : ZMod p)⁻¹)^2) = (if m % 4 = 1 then 1 else -1) * (∑ j ∈ Finset.range (p/4+1), ((j : ZMod p)⁻¹)^2)

def H2 : Prop :=
  ∀ p n : ℕ, p.Prime → 3 < p → Odd n → p ∣ n →
    (∀ m : ℕ, Odd m → (∑ j ∈ Finset.range (m*p/4+1), ((j : ZMod p)⁻¹)^2) = (if m % 4 = 1 then 1 else -1) * (∑ j ∈ Finset.range (p/4+1), ((j : ZMod p)⁻¹)^2)) →
    (∀ q : ℕ, q.Prime → q ∣ n → (q : ZMod p)^2 ≠ (if q % 4 = 1 then 1 else -1)) →
    (∑ j ∈ (Finset.Icc 1 (n / 4)).filter (fun j => j.Coprime n),
      ((j : ZMod n)⁻¹) ^ 2) = 0 → (∑ j ∈ Finset.range (p/4+1), ((j : ZMod p)⁻¹)^2) = 0

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → (∑ j ∈ Finset.range (p/2+1), ((j : ZMod p)⁻¹)^2) = 0 → (∑ j ∈ Finset.range (p/4+1), ((j : ZMod p)⁻¹)^2) = 0 →
    (p : ℤ) ∣ eulerE ((p-3)/2)

def H4 : Prop :=
  ∀ S : Finset ℕ, S.Nonempty → (∀ q ∈ S, Nat.Prime q ∧ 5 < q) →
    ∃ p ∈ S, ∀ q ∈ S, (q : ZMod p)^2 ≠ (if q % 4 = 1 then 1 else -1)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a198245_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro periods sieve euler clean n ln hn van
  let S := n.primeFactors.filter (5 < ·)
  obtain ⟨r,pr,dr,lr⟩ := largePrime n ln hn van
  have mem (q : ℕ) (h : q ∈ S) : q.Prime ∧ q ∣ n ∧ 5 < q := by
    obtain ⟨u,l⟩ := Finset.mem_filter.mp h
    have v := Nat.mem_primeFactors.mp u
    exact ⟨v.1,v.2.1,l⟩
  have ne : S.Nonempty := ⟨r,Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨pr,dr,by omega⟩,lr⟩⟩
  obtain ⟨p,mp,avoid⟩ := clean S ne (fun q h => ⟨(mem q h).1,(mem q h).2.2⟩)
  obtain ⟨hp,dp,lp⟩ := mem p mp
  obtain ⟨half,per⟩ := periods p hp (by omega)
  refine ⟨p,hp,by omega,dp,euler p hp (by omega) half
    (sieve p n hp (by omega) hn dp per ?_ van)⟩
  intro q hq dq
  by_cases lq : 5 < q
  · exact avoid q (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,dq,by omega⟩,lq⟩)
  have qo := Nat.odd_iff.mp (hn.of_dvd_nat dq)
  have := hq.two_le
  rcases show q = 3 ∨ q = 5 by omega with rfl|rfl
  · intro bad
    have e : (3 : ZMod p)^2 = -1 := by simpa using bad
    have d : p ∣ 10 := (ZMod.natCast_eq_zero_iff _ _).mp (by
      simp only [Nat.cast_ofNat]
      linear_combination e)
    have : p ∣ 2*5 := d
    rcases hp.dvd_mul.mp this with h|h
    · have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 5) h
      omega
  · intro bad
    have e : (5 : ZMod p)^2 = 1 := by simpa using bad
    have d : p ∣ 24 := (ZMod.natCast_eq_zero_iff _ _).mp (by
      simp only [Nat.cast_ofNat]
      linear_combination e)
    have : p ∣ 2^3*3 := d
    rcases hp.dvd_mul.mp this with h|h
    · have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h)
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 3) h
      omega

end OMA.R_oeis_a198245_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
