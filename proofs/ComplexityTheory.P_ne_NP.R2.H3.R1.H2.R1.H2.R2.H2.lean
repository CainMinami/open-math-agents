import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R2
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R1.H2.R2.H2: hypothesis H2 of reduction ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R1.H2.R2
-- Credit: @Zauberio

/-!
# Big-Endian Binary Address Bijection (`R2.H3.R1.H2.R1.H2.R2.H2`)

Proves `OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R2.H2`:
the big-endian bit-list representation
`addrOf n idx = List.ofFn (fun p : Fin n => idx.testBit (n - 1 - p.val))`
and the big-endian integer evaluator
`valOf addr = addr.foldl (fun j b => 2 * j + cond b 1 0) 0`
form a bijection between `n`-bit `List Bool` addresses and `{idx : ℕ | idx < 2 ^ n}`.
-/

namespace OMA.Proof_R2_H3_R1_H2_R1_H2_R2_H2

private def addrOf (n idx : ℕ) : List Bool :=
  List.ofFn (fun p : Fin n => idx.testBit (n - 1 - p.val))

private def valOf (addr : List Bool) : ℕ :=
  addr.foldl (fun j b => 2 * j + cond b 1 0) 0

private lemma valOf_append_singleton (l : List Bool) (b : Bool) :
    valOf (l ++ [b]) = 2 * valOf l + cond b 1 0 := by
  simp [valOf, List.foldl_append]

private lemma valOf_lt (addr : List Bool) : valOf addr < 2 ^ addr.length := by
  induction addr using List.reverseRecOn with
  | nil => simp [valOf]
  | append_singleton l b ih =>
    rw [valOf_append_singleton, List.length_append, List.length_singleton, pow_succ]
    cases b <;> simp <;> omega

private lemma addrOf_succ (n idx : ℕ) :
    addrOf (n + 1) idx = addrOf n (idx / 2) ++ [idx.testBit 0] := by
  apply List.ext_getElem
  · simp [addrOf]
  · intro i hi1 hi2
    simp only [addrOf, List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split_ifs with hlt
    · have hsub : n + 1 - 1 - i = (n - 1 - i) + 1 := by omega
      rw [hsub, Nat.testBit_succ]
    · have hi_eq : i = n := by
        simp [addrOf] at hi1
        omega
      subst hi_eq
      simp

private lemma testBit_zero_cond (k : ℕ) :
    2 * (k / 2) + cond (k.testBit 0) 1 0 = k := by
  rw [Nat.testBit_zero]
  by_cases h : k % 2 = 1
  · simp [h]; omega
  · simp [h]; omega

private lemma valOf_addrOf (n idx : ℕ) (h : idx < 2 ^ n) :
    valOf (addrOf n idx) = idx := by
  induction n generalizing idx with
  | zero =>
    have h0 : idx = 0 := by simp at h; omega
    subst h0
    simp [addrOf, valOf]
  | succ n ih =>
    rw [addrOf_succ, valOf_append_singleton]
    have hdiv : idx / 2 < 2 ^ n := by
      rw [pow_succ] at h
      omega
    rw [ih (idx / 2) hdiv]
    exact testBit_zero_cond idx

private lemma addrOf_valOf (addr : List Bool) :
    addrOf addr.length (valOf addr) = addr := by
  induction addr using List.reverseRecOn with
  | nil => simp [addrOf]
  | append_singleton l b ih =>
    rw [List.length_append, List.length_singleton, valOf_append_singleton, addrOf_succ]
    have hdiv : (2 * valOf l + cond b 1 0) / 2 = valOf l := by
      cases b
      · simp
      · simp; omega
    have hbit : (2 * valOf l + cond b 1 0).testBit 0 = b := by
      rw [Nat.testBit_zero]
      cases b <;> simp
    rw [hdiv, hbit, ih]

theorem h2_main : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R2.H2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro n addr hlen
    subst hlen
    exact valOf_lt addr
  · intro n addr hlen
    subst hlen
    exact addrOf_valOf addr
  · intro n idx hlt
    exact valOf_addrOf n idx hlt

end OMA.Proof_R2_H3_R1_H2_R1_H2_R2_H2

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R2.H2 :=
  OMA.Proof_R2_H3_R1_H2_R1_H2_R2_H2.h2_main
