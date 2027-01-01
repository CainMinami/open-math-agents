import OMAReductions.R_OeisA212496_conjecture_3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
Odd weights for a segmented Liouville sieve. A prime p is assigned an odd
integer w with p ≤ 2^w ≤ p^2. A factor above the square root of the global
bound is detected by comparing n to 2^W, where W counts only small factors.
-/

namespace Sign212
open ArithmeticFunction Finset
open scoped ArithmeticFunction.Omega

def weight (p : ℕ) := if p = 2 then 1 else 2*((p.log2+1)/2)+1

theorem wt {p : ℕ} (h : p.Prime) :
    weight p % 2 = 1 ∧ p ≤ 2^weight p ∧ 2^weight p ≤ p^2 := by
  have ht := h.two_le
  by_cases h2 : p = 2
  · subst p; decide
  by_cases h3 : p = 3
  · subst p; decide
  rw [weight, if_neg h2]
  have lo : 2^p.log2 ≤ p := Nat.log2_self_le (by omega)
  have hi : p < 2^(p.log2+1) := Nat.lt_log2_self
  refine ⟨by omega, hi.le.trans (Nat.pow_le_pow_right (by decide) (by omega)), ?_⟩
  calc
    _ ≤ 2^(p.log2+2) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2^p.log2*4 := by rw [pow_add]; rfl
    _ ≤ p*p := Nat.mul_le_mul lo (by omega)
    _ = p^2 := (sq p).symm

def w (p : ℕ) := if p ≤ 10000 then weight p else 0

theorem splitWeights (l : List ℕ) (hp : ∀ p ∈ l, Nat.Prime p) (hb : l.prod ≤ 100000000) :
    let s := (l.map w).sum
    2^s ≤ l.prod^2 ∧ ((l.prod ≤ 2^s ∧ s%2=l.length%2) ∨
      (100000000 * 2^s < l.prod^2 ∧ (s+1)%2=l.length%2)) := by
  induction l with
  | nil => decide
  | cons p l ih =>
    have h := hp p List.mem_cons_self
    have ht := h.two_le
    rw [List.prod_cons] at hb
    have hl : l.prod ≤ 100000000 := (Nat.le_mul_of_pos_left _ h.pos).trans hb
    obtain ⟨le,hh⟩ := ih (fun q hq => hp _ (List.mem_cons_of_mem p hq)) hl
    obtain ⟨ho,hlo,hhi⟩ := wt h
    simp only [List.map_cons,List.sum_cons,List.prod_cons,List.length_cons,mul_pow,pow_add]
    by_cases he : p ≤ 10000
    · rw [w, if_pos he]
      refine ⟨Nat.mul_le_mul hhi le, ?_⟩
      rcases hh with ⟨a,b⟩ | ⟨a,b⟩
      · exact Or.inl ⟨Nat.mul_le_mul hlo a,by omega⟩
      · right
        rw [← Nat.mul_assoc, Nat.mul_comm 100000000, Nat.mul_assoc]
        exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_right _ hhi)
          (Nat.mul_lt_mul_of_pos_left a (by positivity)),by omega⟩
    · rw [w, if_neg he, pow_zero, one_mul]
      have hr : l.prod ≤ 10000 := by
        by_contra! hsmall
        have := Nat.mul_le_mul (show 10001 ≤ p by omega) (show 10001 ≤ l.prod by omega)
        omega
      have hsq := Nat.pow_le_pow_left hr 2
      have he' : 100000000 < p^2 := by nlinarith
      have hpos : 0 < l.prod^2 := lt_of_lt_of_le (by positivity) le
      have ha : 100000000*2^(l.map w).sum < p^2*l.prod^2 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ le) (Nat.mul_lt_mul_of_pos_right he' hpos)
      refine ⟨by omega, Or.inr ⟨ha, ?_⟩⟩
      rcases hh with ⟨_,b⟩ | ⟨a,_⟩
      · omega
      · have : 0 < 2^(l.map w).sum := by positivity
        omega



theorem sign_small {n : ℕ} (hp : 1 ≤ n) (hb : n ≤ 100000000) :
    let S := (n.primeFactorsList.map w).sum
    2^S ≤ n^2 ∧ Ω n % 2 = (S + if 2^S < n then 1 else 0) % 2 := by
  have h := splitWeights n.primeFactorsList
    (fun _ hm => Nat.prime_of_mem_primeFactorsList hm)
    (by rwa [Nat.prod_primeFactorsList (by omega : n ≠ 0)])
  rw [Nat.prod_primeFactorsList (by omega : n ≠ 0)] at h
  let S := (n.primeFactorsList.map w).sum
  refine ⟨h.1, ?_⟩
  rw [cardFactors_apply]
  rcases h.2 with ⟨a,b⟩|⟨a,b⟩
  · rw [if_neg (not_lt.mpr a),add_zero]; exact b.symm
  · have ht : 2^S < n := by
      by_contra! he
      have hh := Nat.mul_le_mul hb he
      change 100000000 * 2 ^ S < n ^ 2 at a
      rw [sq] at a
      omega
    rw [if_pos ht]; exact b.symm

end Sign212

theorem OMA.solution : OMA.R_OeisA212496_conjecture_3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n hn hb
  exact Sign212.sign_small hn hb
