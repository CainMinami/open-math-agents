import OMAReductions.R_OeisA234694_conjecture_4_R1_H2_R1_H2_R1
import Mathlib

/-! Joint support of two polynomials over a dyadic interval.
The window equivalence uses the saved Offsets234694 checkpoint. -/

open Finset Polynomial

namespace OMA.R_OeisA234694_conjecture_4_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ((∃ k, 0 < k ∧ k < n ∧
      let m := k + Nat.nth Nat.Prime (n - k - 1)
      Nat.Prime (m - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (m - 1) - m)) ↔
    ∃ r ∈ Icc n (Nat.nth Nat.Prime (n-2)),
      (r.Prime ∧ (Nat.nth Nat.Prime r - (r+1)).Prime) ∧
      (Nat.nth (fun x : ℕ => ¬ x.Prime) (r+1-n) + 1).Prime)

def H2 : Prop :=
  ∀ (A B : Finset ℕ) (M L : ℕ),
    (∏ n ∈ Ico M (2*M), ((∑ r ∈ A, (X : ℕ[X])^r) *
      (∑ i ∈ B, (X : ℕ[X])^i)).coeff (n+L)) ≠ 0 ↔
    ∀ n ∈ Ico M (2*M), ∃ r ∈ A, ∃ i ∈ B, r+i=n+L

def H3 : Prop :=
  ∀ e : ℕ, 13 ≤ e →
    let M := 2^e
    let L := Nat.nth Nat.Prime (M-2)
    let A := (Icc M L).filter fun r : ℕ =>
      r.Prime ∧ (Nat.nth Nat.Prime r - (r+1)).Prime
    let B := (range (L+1)).filter fun i : ℕ =>
      (Nat.nth (fun x : ℕ => ¬ x.Prime) (L+1-i) + 1).Prime
    (∏ n ∈ Ico M (2*M), ((∑ r ∈ A, (X : ℕ[X])^r) *
      (∑ i ∈ B, (X : ℕ[X])^i)).coeff (n+L)) ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_OeisA234694_conjecture_4_R1_H2_R1_H2_R1.H2 := by
  intro window support band n hn
  let e := Nat.log 2 n
  let M := 2^e
  let L := Nat.nth Nat.Prime (M-2)
  have he : 13 ≤ e := Nat.le_log_of_pow_le (by decide) (by omega : 2^13 ≤ n)
  have hlo : M ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hhi : n < 2*M := by
    rw [mul_comm]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hw : n ∈ Ico M (2*M) := mem_Ico.mpr ⟨hlo,hhi⟩
  obtain ⟨r,hr,i,hi,hei⟩ := (support _ _ M L).mp (band e he) n hw
  obtain ⟨hrL,hg⟩ := mem_filter.mp hr
  obtain ⟨hil,hp⟩ := mem_filter.mp hi
  have hiL : i < L+1 := mem_range.mp hil
  have hrn : n ≤ r := by omega
  have hL : r ≤ L := (mem_Icc.mp hrL).2
  have hmax : L ≤ Nat.nth Nat.Prime (n-2) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega : M-2 ≤ n-2)
  apply (window n (by omega)).mpr
  refine ⟨r,mem_Icc.mpr ⟨hrn,hL.trans hmax⟩,hg,?_⟩
  rw [show r+1-n = L+1-i by omega]
  exact hp

end OMA.R_OeisA234694_conjecture_4_R1_H2_R1_H2_R1_H2_R1
