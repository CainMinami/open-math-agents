import OMAStatements.S_oeis_a125312
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Stirling
-- oeis-a125312: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

/-! # Repeated partial sums after deleting the triangularly placed terms

The input is split into consecutive blocks of lengths 1,2,3,... .
At each stage the last surviving element of every block is circled
and removed before taking partial sums. The partial sums start from
the previous block's circled value at that stage. After t stages the
current block has length n-t.

The unit input gives row sums n!, and a larger input gives larger row sums.
-/

namespace Conjectures.Moessner
open Finset OMA.S_oeis_a125312

def cell (input boundary : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,j => input j
  | t+1,j => boundary (t+1)+∑ i∈range j,cell input boundary t (i+1)

/-- The circled entry number `t` of row `n`, or zero past the end of the row. -/
def block (s : ℕ → ℕ) (n t : ℕ) := (circled s n)[t]?.getD 0

theorem cell_mono {a b c d : ℕ → ℕ} (hab : a≤b) (hcd : c≤d) (t j : ℕ) :
    cell a c t j≤cell b d t j := by
  induction t generalizing j with
  | zero => exact hab j
  | succ t ih => exact Nat.add_le_add (hcd _) (sum_le_sum fun k _ => ih (k+1))

theorem passes_eq (input carry : ℕ → ℕ) (m t : ℕ) :
    passes ((List.range m).map fun i => input (i+1)) carry t =
      (List.range (m-t)).map fun i => cell input carry t (i+1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [passes,ih,List.length_dropLast,List.length_map,List.length_range,Nat.sub_sub]
    refine List.map_congr_left fun j hj => congrArg _ (sum_congr rfl fun i hi => ?_)
    simp at hi hj
    simp [show i<m-t-1 by omega]

theorem block_succ (s : ℕ → ℕ) {n t : ℕ} (h : t≤n) :
    block s (n+1) t=cell (fun j => s (tri n+j)) (block s n) t (n+1-t) := by
  simp [block,circled,Nat.lt_succ_of_le h]
  rw [passes_eq (fun j => s (tri n+j)),Nat.succ_sub h]
  simp
  rfl

theorem len_circled (s : ℕ → ℕ) (n : ℕ) : (circled s n).length=n := by
  cases n <;> simp [circled]

theorem block_out (s : ℕ → ℕ) {n t : ℕ} (h : n≤t) : block s n t=0 := by
  simp [block,len_circled,h]

theorem block_mono {s : ℕ → ℕ} (hs : 1≤s) (n t : ℕ) : block 1 n t≤block s n t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    obtain h | h := le_or_gt t n
    · rw [block_succ _ h,block_succ _ h]
      exact cell_mono (fun _ => hs _) ih _ _
    · simp [block_out 1 h]

theorem uniform_cell {b : ℕ → ℕ} (hb : b 0=1) (t j : ℕ) :
    cell 1 b t (j+1)=∑ i∈range (t+1),(j+(t-i)).choose (t-i)*b i := by
  induction t generalizing j with
  | zero => simp [cell,hb]
  | succ t ih =>
    simp only [cell,ih]
    rw [sum_comm,sum_range_succ _ (t+1),add_comm (b _)]
    simp only [Nat.sub_self,add_zero,Nat.choose_zero_right,one_mul]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    simp at hi
    simp [← sum_mul,Nat.sum_range_add_choose,Nat.succ_sub hi,add_assoc]

theorem transfer {n t : ℕ} (ht : t≤n+1) :
    block 1 (n+2) t=∑ i∈range (t+1),(n+1-i).choose (t-i)*block 1 (n+1) i := by
  rw [block_succ 1 ht,Nat.succ_sub ht]
  refine (uniform_cell (block_succ 1 n.zero_le) t _).trans (sum_congr rfl fun i hi => ?_)
  simp at hi
  rw [show n+1-t+(t-i)=n+1-i by omega]

/-- Weighting entry `t` by `x^(n+1-t)` turns the rows of the unit input into rising factorials. -/
theorem weighted (n x : ℕ) : ∑ t∈range (n+1),block 1 (n+1) t*x^(n+1-t)=x.ascFactorial (n+1) := by
  induction n generalizing x with
  | zero => simp [block_succ 1 le_rfl,cell,Nat.ascFactorial]
  | succ n ih =>
    have f := sum_range_diag_flip (n+2) fun i j => (n+1-i).choose j*block 1 (n+1) i*x^(n+1-i-j)
    have g : ∀ t∈range (n+2),block 1 (n+2) t*x^(n+2-t)=
        (∑ i∈range (t+1),(n+1-i).choose (t-i)*block 1 (n+1) i*x^(n+1-i-(t-i)))*x := by
      intro t ht
      simp at ht
      rw [transfer (by omega),sum_mul,sum_mul]
      refine sum_congr rfl fun i hi => ?_
      simp at hi
      rw [show n+2-t=n+1-i-(t-i)+1 by omega,pow_succ]
      ring
    have e : ∀ i∈range (n+2),∑ j∈range (n+2-i),(n+1-i).choose j*block 1 (n+1) i*x^(n+1-i-j)=
        block 1 (n+1) i*(1+x)^(n+1-i) := by
      intro i hi
      simp at hi
      rw [add_pow,mul_sum,show n+2-i=n+1-i+1 by omega]
      exact sum_congr rfl fun j _ => by simp;ring
    rw [sum_congr rfl g,← sum_mul,f,sum_congr rfl e,sum_range_succ,block_out _ le_rfl,zero_mul,
      add_zero,ih,mul_comm,add_comm 1]
    exact Nat.succ_ascFactorial x (n+1)

theorem sum_circled (s : ℕ → ℕ) (n : ℕ) : (circled s n).sum=∑ t∈range n,block s n t := by
  rw [show circled s n=(List.range n).map (block s n) from
    List.ext_getElem (by simp [len_circled]) fun i h _ => by simp [block,h]]
  rfl

end Conjectures.Moessner

open Conjectures.Moessner OMA.S_oeis_a125312 Filter Finset in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a125312.main) := by
  rintro ⟨c,_,_,h⟩
  refine not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono' _ ?_ tendsto_natCast_atTop_atTop) c h
  filter_upwards [(Real.summable_pow_div_factorial (Real.exp 3)).tendsto_atTop_zero.eventually_le_const
    one_pos,eventually_gt_atTop 0] with n hn h0
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  have low : (m+1).factorial≤(circled primes (m+1)).sum := by
    simp only [sum_circled,← Nat.one_ascFactorial,← weighted m 1,one_pow,mul_one]
    exact sum_le_sum fun t _ => block_mono (fun j => (Nat.prime_nth_prime _).one_lt.le) _ _
  rw [div_le_one (by positivity),← Real.exp_nat_mul] at hn
  have := Real.log_le_log (Real.exp_pos _) (hn.trans (Nat.cast_le.2 low))
  rw [Real.log_exp] at this
  linarith
