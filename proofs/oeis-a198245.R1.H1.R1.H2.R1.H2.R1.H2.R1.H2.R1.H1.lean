import OMAReductions.R_oeis_a198245_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Reduction to complete periods and a reflected interval
-/
open OMA.R_oeis_a198245_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

private noncomputable def termQ1 (p j : ℕ) : ZMod p := ((j : ZMod p)⁻¹)^2

private noncomputable def partialSumQ1 (p k : ℕ) : ZMod p := ∑ j ∈ Finset.range (k+1), termQ1 p j

private def sign4Q1 (p m : ℕ) : ZMod p := if m % 4 = 1 then 1 else -1

private theorem period (p j : ℕ) : termQ1 p (j+p) = termQ1 p j := by
  simp [termQ1]

private theorem symmQ (p j : ℕ) [Fact p.Prime] (hj : j ≤ p) : termQ1 p (p-j) = termQ1 p j := by
  simp [termQ1,Nat.cast_sub hj]

private theorem total (p : ℕ) (hp : p.Prime) (lp : 3 < p) :
    (∑ j ∈ Finset.range p, termQ1 p j) = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let s := ∑ x : ZMod p, (x⁻¹)^2
  have e : (∑ j ∈ Finset.range p, termQ1 p j) = s := by
    unfold s termQ1
    exact Finset.sum_bij (fun j _ => (j : ZMod p)) (by simp)
      (by
        intro i hi j hj eq
        replace eq := congrArg ZMod.val eq
        simpa [ZMod.val_natCast,Nat.mod_eq_of_lt (Finset.mem_range.mp hi),
          Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] using eq)
      (fun x _ => ⟨x.val,Finset.mem_range.mpr x.val_lt,ZMod.natCast_zmod_val x⟩)
      (by simp)
  have h2 : (2 : ZMod p) ≠ 0 := by
    have h : (2 : ℕ) < p := by omega
    have l : ((2 : ℕ) : ZMod p) ≠ 0 := fun z => h.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp z))
    simpa using l
  have h3 : (3 : ZMod p) ≠ 0 := by
    have l : ((3 : ℕ) : ZMod p) ≠ 0 := fun z => lp.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp z))
    simpa using l
  have reindex : s = ∑ x : ZMod p, ((x/2)⁻¹)^2 := by
    symm
    exact Equiv.sum_comp (Equiv.divRight₀ (2 : ZMod p) h2) (fun x => (x⁻¹)^2)
  have relation : s = 2^2*s := by
    rw [reindex]
    conv => rhs; rw [← reindex]
    simp only [s,Finset.mul_sum,div_eq_mul_inv,mul_inv_rev,inv_inv,mul_pow]
  rw [e]
  apply (mul_eq_zero.mp (show (3 : ZMod p)*s = 0 by linear_combination -relation)).resolve_left h3

theorem OMA.solution : OMA.R_oeis_a198245_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  change ∀ p : ℕ, p.Prime → 3 < p → partialSumQ1 p (p/2) = 0 ∧
      ∀ m : ℕ, Odd m → partialSumQ1 p (m*p/4) = sign4Q1 p m * partialSumQ1 p (p/4)
  intro p hp lp
  let : Fact p.Prime := ⟨hp⟩
  have shift (k : ℕ) : partialSumQ1 p (k+p) = partialSumQ1 p k := by
    unfold partialSumQ1
    rw [show k+p+1 = p+(k+1) by omega,Finset.sum_range_add,total p hp lp, zero_add]
    apply Finset.sum_congr rfl
    intro j _
    rw [add_comm,period]
  have odd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have reflect (a b : ℕ) (ab : a+1+b = p) : partialSumQ1 p b = -partialSumQ1 p a := by
    have z := total p hp lp
    conv at z => lhs; arg 1; rw [← ab]
    rw [Finset.sum_range_add,← Finset.sum_range_reflect (fun j => termQ1 p (a+1+j)) b] at z
    have eq : (∑ j ∈ Finset.range b, termQ1 p (a+1+(b-1-j))) = partialSumQ1 p b := by
      unfold partialSumQ1
      rw [Finset.sum_range_succ']
      have zero : termQ1 p 0 = 0 := by simp [termQ1]
      rw [zero,add_zero]
      apply Finset.sum_congr rfl
      intro j hj
      have lt := Finset.mem_range.mp hj
      rw [show a+1+(b-1-j) = p-(j+1) by omega,symmQ p _ (by omega)]
    rw [eq] at z
    exact eq_neg_of_add_eq_zero_right z
  constructor
  · have e := reflect (p/2) (p/2) (by omega)
    have h2 : (2 : ZMod p) ≠ 0 := by
      have l : ((2 : ℕ) : ZMod p) ≠ 0 := fun z =>
        (show 2 < p by omega).not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp z))
      simpa using l
    exact (mul_eq_zero.mp (show (2 : ZMod p) * partialSumQ1 p (p/2) = 0 by
      rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp e)).resolve_left h2
  intro m hm
  have neg := reflect (p/4) (3*p/4) (by omega)
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have om := Nat.odd_iff.mp hm
    by_cases h : m < 4
    · rcases show m = 1 ∨ m = 3 by omega with rfl|rfl
      · simp [sign4Q1]
      · simpa [sign4Q1] using neg
    have hm' : Odd (m-4) := Nat.odd_iff.mpr (by omega)
    have index : m*p/4 = (m-4)*p/4 + p := by
      have : m*p = (m-4)*p+4*p := by rw [← add_mul,Nat.sub_add_cancel (by omega)]
      omega
    rw [index,shift,ih _ (by omega) hm']
    simp only [sign4Q1,show (m-4)%4 = m%4 by omega]
