import OMAReductions.R_oeis_a114888_R1_H1_R2
import Mathlib

/-!
Write n=qL and σ(n)=kn. Oddness of the repeated prime sum forces
an odd number t of prime factors with odd exponents, and each such
factor contributes a factor of two to k. The Euler factors, ordered
using the two prime residue classes modulo six, give a cubic bound
on k in terms of the support size. Finally for L fixed by the two
sums A,B and k fixed, reducing kL/σ(L) to u/v restricts q to v*m
and replaces both divisibility tests by the equation σ(v*m)=u*m.
-/

namespace OMA.R_oeis_a114888_R1_H1_R2_H1_R1

open ArithmeticFunction Finset OMA.S_oeis_a114888
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ n k : ℕ, Odd n → Odd (sopfr n) → σ 1 n = k*n →
    Odd (n.primeFactors.filter (fun p => Odd (n.factorization p))).card ∧
    2^(n.primeFactors.filter (fun p => Odd (n.factorization p))).card ∣ k

def H2 : Prop :=
  ∀ n k : ℕ, 1 < n → Odd n → σ 1 n = k*n →
    16*k^3 ≤ 27*(3*n.primeFactors.card-1)

def H3 : Prop :=
  ∀ x y q s : ℕ, 0 < x → 0 < q → q < s → s*x = q*y →
    let g := Nat.gcd x y
    let v := x/g
    let u := y/g
    0 < v ∧ v < u ∧ v.Coprime u ∧ ∃ m : ℕ, 0 < m ∧ q = v*m ∧ s = u*m

def H4 : Prop :=
  ∃ C : ℕ, ∀ A B L k : ℕ, 2 ≤ A → A ≤ B → Odd A → Odd B →
    ¬ A.Prime → ¬ B.Prime → 0 < L → Odd L → L = Nat.lcm A B →
    let g := Nat.gcd (σ 1 L) (k*L)
    let v := σ 1 L / g
    let u := k*L / g
    0 < v → v < u → v.Coprime u →
    ∀ m : ℕ, 0 < m →
    let q := v*m
    let n := q*L
    let t := (n.primeFactors.filter (fun p => Odd (n.factorization p))).card
    5 < q → Odd q → q.Coprime L → σ 1 q = u*m →
    sopf q + sopf L = A → sopfr q + sopfr L = B →
    Odd t → 2^t ∣ k → 16*k^3 ≤ 27*(3*n.primeFactors.card-1) → B ≤ C

open OMA.R_oeis_a114888_R1_H1_R2 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a114888_R1_H1_R2.H1 := by
  intro h1 h2 h3 h4
  obtain ⟨C,hC⟩ := h4
  refine ⟨C,?_⟩
  intro D q L hq _ hD ho hl _ hol hc
  subst D
  dsimp only
  intro he _ hdq hdl
  have hq0 : 0 < q := by omega
  have hn : 1 < q*L := by nlinarith
  have hon := ho.mul hol
  have hd := hc.mul_dvd_of_dvd_of_dvd hdq hdl
  have hs : q*L ∣ σ 1 (q*L) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hc]
    exact hd
  obtain ⟨k,hk⟩ := hd
  have hkn : σ 1 (q*L) = k*(q*L) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hc,hk,mul_comm]
  have ha : sopf (q*L) = sopf q + sopf L := by
    unfold sopf
    rw [Nat.primeFactors_mul hq0.ne' hl.ne',sum_union hc.disjoint_primeFactors]
  have hb := add_mass hq0.ne' hl.ne'
  have had : sopf (q*L) ∣ L := by
    rw [ha]
    exact (Nat.dvd_lcm_left _ (sopfr q+sopfr L)).trans (dvd_of_eq he.symm)
  have hbd : sopfr (q*L) ∣ L := by
    rw [hb]
    exact (Nat.dvd_lcm_right (sopf q+sopf L) _).trans (dvd_of_eq he.symm)
  obtain ⟨hA,hna,hnb⟩ := composite_sums hn.le hs
    (had.trans (dvd_mul_left _ _)) (hbd.trans (dvd_mul_left _ _))
  have hoB := hol.of_dvd_nat hbd
  obtain ⟨ht,htk⟩ := h1 _ k hon hoB hkn
  have hx : 0 < σ 1 L := by
    rw [sigma_one_apply]
    exact single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _)
      (Nat.one_mem_divisors.mpr hl.ne')
  have hsq : q < σ 1 q := by
    rw [sigma_one_apply,← sum_erase_add _ _ (Nat.mem_divisors_self q hq0.ne')]
    have hmem : 1 ∈ q.divisors.erase q :=
      mem_erase.mpr ⟨by omega,Nat.one_mem_divisors.mpr hq0.ne'⟩
    have := single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hmem
    exact Nat.lt_add_of_pos_left this
  obtain ⟨hv,hvu,hcop,m,hm,hmq,hms⟩ := h3 (σ 1 L) (k*L) q (σ 1 q) hx hq0 hsq
    (by rw [hk]; ring)
  have hc' := hC (sopf (q*L)) (sopfr (q*L)) L k hA (distinct_le_mass _)
    (hol.of_dvd_nat had) hoB hna hnb hl hol (by rw [ha,hb]; exact he) hv hvu hcop m hm
  dsimp only at hc'
  rw [← hmq] at hc'
  have hres := hc' hq ho hc hms ha.symm hb.symm ht htk (h2 _ k hn hon hkn)
  rw [hb] at hres
  omega

end OMA.R_oeis_a114888_R1_H1_R2_H1_R1
