import OMAReductions.R_oeis_a198245_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# A finite alternating formula for the even Euler numbers

The binomial transform defining the Euler table telescopes on the
symmetric interval centered at zero. The two endpoints are multiples
of p, which gives the recurrence in the prime field.
-/
open OMA.R_oeis_a198245_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1 OMA.S_oeis_a198245

private noncomputable def termQ3 (p j : ℕ) : ZMod p := ((j : ZMod p)⁻¹)^2

private noncomputable def partialSumQ3 (p k : ℕ) : ZMod p := ∑ j ∈ Finset.range (k+1), termQ3 p j

private theorem tabLen (k : ℕ) : (eulerTable k).length = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [eulerTable,List.length_append,ih,List.length_singleton]

private theorem tabStable (k j : ℕ) (h : j ≤ k) : (eulerTable k).getD j 0 = eulerE j := by
  induction k with
  | zero =>
    have : j = 0 := by omega
    subst j; rfl
  | succ k ih =>
    by_cases e : j = k+1
    · subst j; rfl
    have h' : j < (eulerTable k).length := by rw [tabLen];omega
    rw [← ih (by omega),eulerTable]
    simp [List.getD,List.getElem?_append,h']

private theorem tabRec (k : ℕ) :
    eulerE (k+1) = -(∑ j ∈ Finset.range (k+1), (Nat.choose (2*(k+1)) (2*j) : ℤ)*eulerE j) := by
  unfold eulerE
  rw [eulerTable]
  simp only [List.getD,List.getElem?_append,tabLen,lt_self_iff_false,if_false,
    Nat.sub_self,List.getElem?_cons_zero,Option.getD_some]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact congrArg (fun z : ℤ => (Nat.choose (2*(k+1)) (2*j) : ℤ)*z)
    (tabStable k j (by have := Finset.mem_range.mp hj;omega))

private theorem pairEven {p : ℕ} (g : ℕ → ZMod p) (n : ℕ) :
    (∑ i ∈ Finset.range n, g i) + (∑ i ∈ Finset.range n, (-1)^i * g i) =
      2 * ∑ i ∈ Finset.range ((n+1)/2), g (2*i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ (fun i => (-1 : ZMod p)^i * g i)]
    rcases Nat.even_or_odd n with e|o
    · obtain ⟨i,rfl⟩ := e
      rw [show (i+i+1+1)/2 = (i+i+1)/2+1 by omega,Finset.sum_range_succ, mul_add, ← ih,
        show 2*((i+i+1)/2) = i+i by omega,show i+i = 2*i by omega,
        pow_mul,neg_sq,one_pow]
      ring
    · rw [show (n+1+1)/2 = (n+1)/2 by have := Nat.odd_iff.mp o;omega,← ih,o.neg_one_pow]
      ring

private theorem symBin {p : ℕ} (k : ℕ) (x : ZMod p) :
    (x+1)^(2*k) + (x-1)^(2*k) =
      2 * ∑ i ∈ Finset.range (k+1), (Nat.choose (2*k) (2*i) : ZMod p)*x^(2*i) := by
  have e : (x-1)^(2*k) = (-x+1)^(2*k) := by
    rw [show -x+1 = -(x-1) by ring,Even.neg_pow (even_two_mul k)]
  rw [e,add_pow,add_pow]
  simp only [one_pow,mul_one,show -x = (-1)*x by ring,mul_pow]
  have z := pairEven (fun i => x^i * (Nat.choose (2*k) i : ZMod p)) (2*k+1)
  rw [show (2*k+1+1)/2 = k+1 by omega] at z
  simpa only [mul_assoc,mul_left_comm,mul_comm] using z

private theorem tele {p : ℕ} (k h : ℕ) :
    (∑ j ∈ Finset.range (h+1), (-1 : ZMod p)^j *
      (((2 : ZMod p)*j+1)^(2*k)+((2 : ZMod p)*j-1)^(2*k))) =
      (-1)^h * ((2 : ZMod p)*h+1)^(2*k) + 1 := by
  induction h with
  | zero => simp [Even.neg_one_pow (even_two_mul k)]
  | succ h ih =>
    rw [Finset.sum_range_succ,ih,pow_succ (-1 : ZMod p) h,Nat.cast_succ,
      show 2*((h : ZMod p)+1)-1 = 2*(h : ZMod p)+1 by ring]
    ring

private noncomputable def alt (p k : ℕ) : ZMod p :=
  (-1)^(p/2) * (2 * (∑ j ∈ Finset.range (p/2+1), (-1)^j * (2*(j : ZMod p))^(2*k)) - 0^(2*k))

private theorem transAlt (p : ℕ) (op : Odd p) (k : ℕ) :
    (∑ i ∈ Finset.range (k+1), (Nat.choose (2*k) (2*i) : ZMod p)*alt p i) =
      (0 : ZMod p)^(2*k) := by
  have t := tele (p := p) k (p/2)
  have e : (2 : ZMod p)*(p/2 : ℕ)+1 = 0 := by
    have := Nat.odd_iff.mp op
    have e : ((2*(p/2)+1 : ℕ) : ZMod p) = 0 := by rw [show 2*(p/2)+1 = p by omega,ZMod.natCast_self]
    push_cast at e
    exact e
  simp_rw [symBin] at t
  rw [e] at t
  simp_rw [Finset.mul_sum] at t
  rw [Finset.sum_comm] at t
  have corr : (∑ i ∈ Finset.range (k+1),
      (Nat.choose (2*k) (2*i) : ZMod p) * (0 : ZMod p)^(2*i)) = 1 := by
    rw [Finset.sum_range_succ']
    simp [zero_pow]
  have sx : ((-1 : ZMod p)^(p/2))^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  unfold alt
  simp_rw [mul_left_comm (↑_ : ZMod p) ((-1 : ZMod p)^(p/2)) _]
  rw [← Finset.mul_sum]
  simp_rw [mul_sub,Finset.sum_sub_distrib,corr]
  have sum : (∑ i ∈ Finset.range (k+1), (Nat.choose (2*k) (2*i) : ZMod p) *
      (2*(∑ j ∈ Finset.range (p/2+1), (-1)^j * (2*(j : ZMod p))^(2*i)))) =
      (-1)^(p/2)*(0 : ZMod p)^(2*k) + 1 := by
    rw [← t]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [sum,add_sub_cancel_right,← mul_assoc,← sq,sx,one_mul]

private theorem formula (p : ℕ) (op : Odd p) (k : ℕ) :
    (eulerE k : ZMod p) = alt p k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have recu := transAlt p op k
    cases k with
    | zero =>
      have ee : eulerE 0 = 1 := rfl
      rw [ee,Int.cast_one]
      simpa using recu.symm
    | succ k =>
      rw [Finset.sum_range_succ,Nat.choose_self,Nat.cast_one,one_mul,
        zero_pow (by omega : 2*(k+1) ≠ 0)] at recu
      rw [tabRec,Int.cast_neg,Int.cast_sum,eq_neg_of_add_eq_zero_right recu]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [Int.cast_mul,Int.cast_natCast,ih i (Finset.mem_range.mp hi)]

theorem OMA.solution : OMA.R_oeis_a198245_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  change ∀ p : ℕ, p.Prime → 3 < p → partialSumQ3 p (p/2) = 0 → partialSumQ3 p (p/4) = 0 →
      (p : ℤ) ∣ eulerE ((p-3)/2)
  intro p hp lp half zeroQ
  let : Fact p.Prime := ⟨hp⟩
  have op := hp.odd_of_ne_two (by omega)
  have odd := Nat.odd_iff.mp op
  have expo : 2*((p-3)/2) = p-3 := by omega
  have pos : p-3 ≠ 0 := by omega
  have ferm (x : ZMod p) : x^(p-3) = (x⁻¹)^2 := by
    by_cases h : x = 0
    · simp [h,zero_pow pos]
    rw [inv_pow]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add,show p-3+2 = p-1 by omega,ZMod.pow_card_sub_one_eq_one h]
  have altzero : (∑ j ∈ Finset.range (p/2+1), (-1 : ZMod p)^j * termQ3 p j) = 0 := by
    have a := pairEven (termQ3 p) (p/2+1)
    rw [show (p/2+1+1)/2 = p/4+1 by omega,show (∑ i ∈ Finset.range (p/2+1), termQ3 p i) = 0 from half,
      zero_add] at a
    rw [a]
    have single (i : ℕ) : termQ3 p (2*i) = termQ3 p 2 * termQ3 p i := by
      simp [termQ3,mul_pow,mul_comm]
    simp_rw [single,← Finset.mul_sum]
    rw [show (∑ j ∈ Finset.range (p/4+1), termQ3 p j) = 0 from zeroQ,mul_zero,mul_zero]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,formula p op,alt,expo,zero_pow pos,sub_zero]
  have single (j : ℕ) : (-1 : ZMod p)^j * (2*j : ZMod p)^(p-3) =
      termQ3 p 2 * ((-1)^j * termQ3 p j) := by
    rw [ferm]
    simp only [termQ3,Nat.cast_ofNat,mul_inv_rev,mul_pow]
    ring
  simp_rw [single,← Finset.mul_sum,altzero,mul_zero]

