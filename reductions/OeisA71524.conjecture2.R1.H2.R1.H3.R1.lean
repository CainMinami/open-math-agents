import OMAReductions.R_OeisA71524_conjecture2_R1_H2_R1

/-!
A finite bounded-sum test for the newest column.

Round successive multiples of a relation of least sup norm N.
Each row sum is one of d integers, so if N exceeds d^d two rounded
vectors have the same row sums. Their difference and the complementary
difference are both smaller relations, a contradiction. Encode all
the rows in one integer with base 2*d*d^d+1. The remaining test is a
single bounded knapsack fiber, with no unbounded integer quantifier.
-/

namespace OMA.R_OeisA71524_conjecture2_R1_H2_R1_H3_R1

open Finset

def H1 : Prop :=
  ∀ N : ℕ, 0 < N → ∀ a : ℤ, |a| ≤ (N:ℤ) →
    ∀ t u : ℕ, t < u → u < N →
      let v := (u*a)/(N:ℤ) - (t*a)/(N:ℤ)
      |v| ≤ ((u-t:ℕ):ℤ) ∧ |a-v| ≤ ((N-(u-t):ℕ):ℤ)

def H2 : Prop :=
  ∀ d N : ℕ, 0 < d → d^d < N →
    ∀ R : Fin d → Finset (Fin d), ∀ w : Fin d → ℤ,
    (∀ i, ∑ j ∈ R i, w j = 0) →
    ∃ t u : ℕ, t < u ∧ u < N ∧ ∀ i,
      ∑ j ∈ R i, ((u*w j)/(N:ℤ) - (t*w j)/(N:ℤ)) = 0

def H3 : Prop :=
  ∀ m : ℕ, ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
    let d := k+1
    let L := d^d
    let b : ℤ := 2*(d:ℤ)*L+1
    let c (j : Fin d) : ℤ := ∑ i : Fin d,
      if ((2*i.val+3)^(2^m)+(2*j.val+2)^(2^m)).Prime then b^i.val else 0
    ∀ u : Fin d → Fin (2*L+1),
      (∑ j, c j * (u j).val) = (∑ j, c j) * L → (u (Fin.last k)).val = L

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → H3 → OMA.R_OeisA71524_conjecture2_R1_H2_R1.H3 := by
  classical
  intro rounding collide test m
  obtain ⟨N,hN⟩ := test m
  refine ⟨N,?_⟩
  intro k hk w hlast hpre hnew
  let d := k+1
  let L := d^d
  let R (i : Fin d) := univ.filter fun j : Fin d =>
    ((2*i.val+3)^(2^m)+(2*j.val+2)^(2^m)).Prime
  let bad (M : ℕ) := ∃ x : Fin d → ℤ, x (Fin.last k) ≠ 0 ∧
    (∀ j, |x j| ≤ (M:ℤ)) ∧ ∀ i, ∑ j ∈ R i, x j = 0
  have init : ∃ M, bad M := by
    refine ⟨univ.sup (fun j => (w j).natAbs),w,hlast,?_,?_⟩
    · intro j
      rw [Int.abs_eq_natAbs]
      exact_mod_cast le_sup (f := fun j => (w j).natAbs) (mem_univ j)
    · intro i
      unfold R
      rw [sum_filter]
      rcases lt_or_eq_of_le (show i.val ≤ k from Nat.le_of_lt_succ i.isLt) with e | e
      · exact hpre _ e
      · rw [e]
        exact hnew
  let M := Nat.find init
  obtain ⟨x,hx,bd,zero⟩ := (show bad M from Nat.find_spec init)
  have small : M ≤ L := by
    by_contra! large
    obtain ⟨t,u,tu,um,hv⟩ := collide d M (Nat.succ_pos _) large R x zero
    let v (j : Fin d) := (u*x j)/(M:ℤ) - (t*x j)/(M:ℤ)
    have sub (j : Fin d) := rounding M (by omega) (x j) (bd j) t u tu um
    by_cases hn : v (Fin.last k) = 0
    · apply Nat.find_min init (show M-(u-t) < M by omega)
      refine ⟨fun j => x j-v j,by simpa [hn] using hx,fun j => (sub j).2,?_⟩
      intro i
      rw [sum_sub_distrib,zero,show (∑ j ∈ R i, v j) = 0 from hv i,sub_zero]
    · exact Nat.find_min init (show u-t < M by omega) ⟨v,hn,fun j => (sub j).1,hv⟩
  let b : ℤ := 2*(d:ℤ)*L+1
  let c (j : Fin d) : ℤ := ∑ i : Fin d,
    if ((2*i.val+3)^(2^m)+(2*j.val+2)^(2^m)).Prime then b^i.val else 0
  have rel : ∑ j, c j * x j = 0 := by
    unfold c
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_eq_zero ?_
    intro i _
    have z := zero i
    unfold R at z
    rw [sum_filter] at z
    simpa only [mul_sum,mul_ite,ite_mul,mul_zero,zero_mul] using
      congrArg (fun a => b^i.val * a) z
  have rangeX (j : Fin d) : 0 ≤ x j + L ∧ x j + L ≤ 2*(L:ℤ) := by
    have := abs_le.mp (bd j)
    omega
  let u (j : Fin d) : Fin (2*L+1) := ⟨(x j + L).toNat,by have := rangeX j; omega⟩
  have val (j : Fin d) : ((u j).val:ℤ) = x j + L := Int.toNat_of_nonneg (rangeX j).1
  have eq : (∑ j, c j * (u j).val) = (∑ j, c j) * L := by
    simp only [val,mul_add,sum_add_distrib,rel,zero_add,sum_mul]
  have goal : (u (Fin.last k)).val = L := hN k hk u eq
  have line := val (Fin.last k)
  rw [goal] at line
  exact hx (by linarith only [line])

end OMA.R_OeisA71524_conjecture2_R1_H2_R1_H3_R1
