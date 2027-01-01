import OMAReductions.R_oeis_a198245_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Removing multiples of the other prime factors
-/
open OMA.R_oeis_a198245_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

private noncomputable def termQ2 (p j : ℕ) : ZMod p := ((j : ZMod p)⁻¹)^2

private noncomputable def partialSumQ2 (p k : ℕ) : ZMod p := ∑ j ∈ Finset.range (k+1), termQ2 p j

private def sign4Q2 (p m : ℕ) : ZMod p := if m % 4 = 1 then 1 else -1



private noncomputable def screenedQ2 (p n : ℕ) (s : Finset ℕ) : ZMod p :=
  ∑ j ∈ (Finset.range (n/4+1)).filter (fun j => ∀ q ∈ s, ¬q ∣ j), termQ2 p j

private theorem screenStep (p q k : ℕ) [Fact p.Prime] (s : Finset ℕ) (nq : q ∉ s)
    (hq : q.Prime) (pr : ∀ r ∈ s, Nat.Prime r) :
    screenedQ2 p (q*k) (insert q s) + termQ2 p q * screenedQ2 p k s = screenedQ2 p (q*k) s := by
  let S (n : ℕ) := (Finset.range (n/4+1)).filter (fun j => ∀ r ∈ s, ¬ r ∣ j)
  have eq : (Finset.range (q*k/4+1)).filter (fun j => ∀ r ∈ insert q s, ¬ r ∣ j) =
      (S (q*k)).filter (fun j => ¬ q ∣ j) := by
    ext j
    simp [S,and_left_comm,and_comm]
  unfold screenedQ2
  rw [eq, Finset.mul_sum]
  have e :
      (∑ j ∈ S k, termQ2 p q * termQ2 p j) =
      ∑ j ∈ (S (q*k)).filter (fun j => q ∣ j), termQ2 p j := by
    apply Finset.sum_bij (fun j _ => q*j)
    · intro j hj
      obtain ⟨lt,avoid⟩ := Finset.mem_filter.mp hj
      have jk : j*4 ≤ k := by have := Finset.mem_range.mp lt; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,?_⟩,dvd_mul_right _ _⟩
      · have := Nat.mul_le_mul_left q jk
        rw [← mul_assoc] at this
        omega
      · intro r hr d
        rcases (pr r hr).dvd_mul.mp d with dr|dr
        · exact nq (((Nat.prime_dvd_prime_iff_eq (pr r hr) hq).mp dr) ▸ hr)
        exact avoid _ hr dr
    · intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_left hq.pos h
    · intro y hy
      obtain ⟨hy,j,rfl⟩ := Finset.mem_filter.mp hy
      obtain ⟨lt,avoid⟩ := Finset.mem_filter.mp hy
      refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,?_⟩,rfl⟩
      · have le := Finset.mem_range.mp lt
        have hh : q*(j*4) ≤ q*k := by rw [← mul_assoc]; omega
        have := le_of_mul_le_mul_left hh hq.pos
        omega
      exact fun r hr dr => avoid r hr (dvd_mul_of_dvd_right dr q)
    · intro j _
      simp [termQ2,mul_pow,mul_comm]
  rw [e,add_comm]
  exact Finset.sum_filter_add_sum_filter_not _ _ _

private theorem signSplit (p q k : ℕ) (hq : Odd q) (hk : Odd k) :
    sign4Q2 p k = sign4Q2 p (q*k) * sign4Q2 p q := by
  have h := Nat.odd_iff.mp hq
  have h' := Nat.odd_iff.mp hk
  rcases show q%4=1 ∨ q%4=3 by omega with a|a <;>
    rcases show k%4=1 ∨ k%4=3 by omega with b|b <;>
    norm_num [sign4Q2,Nat.mul_mod q k,a,b]

private theorem factorQ (p : ℕ) [Fact p.Prime]
    (base : ∀ m : ℕ, Odd m → partialSumQ2 p (m*p/4) = sign4Q2 p m * partialSumQ2 p (p/4))
    (s : Finset ℕ) (pr : ∀ q ∈ s, Nat.Prime q ∧ Odd q ∧ q ≠ p ∧
        (q : ZMod p)^2 ≠ sign4Q2 p q) :
    ∃ a : ZMod p, (a = 0 → partialSumQ2 p (p/4) = 0) ∧
      ∀ m : ℕ, Odd m → (∀ q ∈ s, q ∣ m) →
        screenedQ2 p (m*p) s = sign4Q2 p m * a := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨partialSumQ2 p (p/4),id,?_⟩
    intro m hm _
    simpa [partialSumQ2,screenedQ2] using base m hm
  | @insert q s hq ih =>
    have pq := pr q (Finset.mem_insert_self q s)
    have rest := fun r (hr : r ∈ s) => pr r (Finset.mem_insert_of_mem hr)
    obtain ⟨a,ha,eq⟩ := ih rest
    refine ⟨(1-termQ2 p q*sign4Q2 p q)*a,?_,?_⟩
    · have hp : p.Prime := Fact.out
      have nz : (q : ZMod p) ≠ 0 := fun h =>
        pq.2.2.1 ((Nat.prime_dvd_prime_iff_eq hp pq.1).mp ((ZMod.natCast_eq_zero_iff _ _).mp h)).symm
      intro h
      refine ha ((mul_eq_zero.mp h).resolve_left ?_)
      intro e
      have d := congrArg (fun x : ZMod p => x*q^2) (sub_eq_zero.mp e)
      apply pq.2.2.2
      simp only [one_mul,termQ2,inv_pow] at d
      rw [d,mul_comm _ ((q : ZMod p)^2),← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ nz),one_mul]
    intro m hm dm
    obtain ⟨k,rfl⟩ := dm q (Finset.mem_insert_self _ _)
    have hk : Odd k := (Nat.odd_mul.mp hm).2
    have sub : ∀ r ∈ s, r ∣ k := by
      intro r hr
      apply ((rest r hr).1.dvd_mul.mp (dm r (Finset.mem_insert_of_mem hr))).resolve_left
      exact fun d => hq (((Nat.prime_dvd_prime_iff_eq (rest r hr).1 pq.1).mp d) ▸ hr)
    have e := screenStep p q (k*p) s hq pq.1 (fun r hr => (rest r hr).1)
    rw [eq k hk sub, ← mul_assoc q k p,eq _ hm (fun r hr => dm r (Finset.mem_insert_of_mem hr)),
      signSplit p q k pq.2.1 hk] at e
    linear_combination e

private theorem projectQ (p n : ℕ) [Fact p.Prime] (hn : 0 < n) (dp : p ∣ n)
    (van : (∑ j ∈ (Finset.Icc 1 (n/4)).filter (fun j => j.Coprime n),
      ((j : ZMod n)⁻¹)^2) = 0) : screenedQ2 p n (n.primeFactors.erase p) = 0 := by
  let f := ZMod.castHom dp (ZMod p)
  let A := (Finset.Icc 1 (n/4)).filter (fun j => j.Coprime n)
  have eq : ∑ j ∈ A, termQ2 p j = 0 := by
    have v := congrArg f van
    rw [map_sum,map_zero] at v
    refine Eq.trans (Finset.sum_congr rfl ?_) v
    intro j hj
    have c := (Finset.mem_filter.mp hj).2
    have e := ZMod.coe_mul_inv_eq_one j c
    have e' := congrArg f e
    rw [map_mul,map_natCast,map_one] at e'
    rw [map_pow,eq_inv_of_mul_eq_one_right e']
    rfl
  let B := (Finset.range (n/4+1)).filter (fun j => ∀ q ∈ n.primeFactors.erase p, ¬q ∣ j)
  have inc : A ⊆ B := by
    intro j hj
    obtain ⟨lj,c⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp lj).2),?_⟩
    intro q hq dq
    have qu := Nat.mem_primeFactors.mp (Finset.mem_erase.mp hq).2
    exact qu.1.not_dvd_one (c.gcd_eq_one ▸ Nat.dvd_gcd dq qu.2.1)
  refine (Finset.sum_subset inc ?_).symm.trans eq
  intro j hj nj
  obtain ⟨lt,h⟩ := Finset.mem_filter.mp hj
  have pd : p ∣ j := by
    by_contra no
    have pos : 0 < j := Nat.pos_of_ne_zero fun z => no (z ▸ dvd_zero _)
    apply nj
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨pos, Nat.le_of_lt_succ (Finset.mem_range.mp lt)⟩,?_⟩
    by_contra nc
    obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd (show j.gcd n ≠ 1 from nc)
    obtain ⟨d1,d2⟩ := Nat.dvd_gcd_iff.mp dq
    exact h q (Finset.mem_erase.mpr ⟨fun e => no (e ▸ d1),Nat.mem_primeFactors.mpr ⟨hq,d2,hn.ne'⟩⟩) d1
  simp [termQ2,(ZMod.natCast_eq_zero_iff j p).mpr pd]

theorem OMA.solution : OMA.R_oeis_a198245_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  change ∀ p n : ℕ, p.Prime → 3 < p → Odd n → p ∣ n →
      (∀ m : ℕ, Odd m → partialSumQ2 p (m*p/4) = sign4Q2 p m * partialSumQ2 p (p/4)) →
      (∀ q : ℕ, q.Prime → q ∣ n → (q : ZMod p)^2 ≠ sign4Q2 p q) →
      (∑ j ∈ (Finset.Icc 1 (n / 4)).filter (fun j => j.Coprime n),
        ((j : ZMod n)⁻¹) ^ 2) = 0 → partialSumQ2 p (p/4) = 0
  intro p n hp _ hn dp base unob van
  let : Fact p.Prime := ⟨hp⟩
  have nz : 0 < n := by have := Nat.odd_iff.mp hn; omega
  have v := projectQ p n nz dp van
  have pr (q : ℕ) (hq : q ∈ n.primeFactors.erase p) : q.Prime ∧ Odd q ∧ q ≠ p ∧
      (q : ZMod p)^2 ≠ sign4Q2 p q := by
    obtain ⟨ne,m⟩ := Finset.mem_erase.mp hq
    obtain ⟨prime,d,_⟩ := Nat.mem_primeFactors.mp m
    exact ⟨prime,hn.of_dvd_nat d,ne,unob q prime d⟩
  obtain ⟨a,ha,eq⟩ := factorQ p base _ pr
  obtain ⟨m,em⟩ := dp
  rw [mul_comm] at em
  have hm := hn.of_dvd_nat (show m ∣ n by rw [em]; exact dvd_mul_right _ _)
  have div (q : ℕ) (hq : q ∈ n.primeFactors.erase p) : q ∣ m := by
    have d := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp hq).2).2.1
    rw [em] at d
    exact ((pr q hq).1.dvd_mul.mp d).resolve_right fun e =>
      (pr q hq).2.2.1 ((Nat.prime_dvd_prime_iff_eq (pr q hq).1 hp).mp e)
  have z := eq m hm div
  rw [← em,v] at z
  apply ha
  exact (mul_eq_zero.mp z.symm).resolve_left (by unfold sign4Q2; split <;> simp)

