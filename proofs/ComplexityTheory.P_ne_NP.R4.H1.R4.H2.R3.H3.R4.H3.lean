import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R4
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3.R4.H3: hypothesis H3 of reduction ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3.R4
-- Credit: @Zauberio

/-!
# Algebraic `ZMod (2^d)` Kernel Equivalence and Ternary-Vector Invariance (`R4.H1.R4.H2.R3.H3.R4.H3`)

Proves `OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R4.H3`:
for any `2*n`-bit output `out`, letting `m = zipWith (· != ·) (out.take n) (out.drop n)` and
`p = zipWith (· && !·) (out.take n) (out.drop n)`:
1. `(m ++ p).length = 2 * n`.
2. Support containment: `p[i] = true → m[i] = true`.
3. Nonzeroness: `u ≠ v → ∃ i < 2*d, m[i] = true`.
4. Exact `ZMod (2^d)` linear kernel equivalence:
   `score d a u % 2^d = score d a v % 2^d` implies
   `∑ i ∈ range (2*d), (if m[i] then if p[i] then a_i else -a_i else 0) = 0` in `ZMod (2^d)`.
5. Exact coordinate correspondence: `m[i] = true ↔ u[i] ≠ v[i]` and
   `(if m[i] then some p[i] else none) = (if u[i] = v[i] then none else some u[i])`.
-/

namespace OMA.Proof_R4_H1_R4_H2_R3_H3_R4_H3

open Finset

private lemma two_d_le (n : ℕ) : 2 * (n.sqrt / 2) ≤ n := by
  have h1 : 2 * (n.sqrt / 2) ≤ n.sqrt := Nat.mul_div_le n.sqrt 2
  have h2 : n.sqrt ≤ n := Nat.sqrt_le_self n
  omega

private lemma bool_diff_zmod (d : ℕ) (x y : Bool) (c : ZMod (2 ^ d)) :
    ((x.toNat : ZMod (2 ^ d)) - (y.toNat : ZMod (2 ^ d))) * c =
      (if (x != y) then if (x && !y) then c else -c else 0) := by
  cases x <;> cases y <;> simp

theorem h3_main : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R4.H3 := by
  intro n a out hout
  dsimp only
  set d := n.sqrt / 2
  have h2d : 2 * d ≤ n := two_d_le n
  let uFull := out.take n
  let vFull := out.drop n
  have huFull : uFull.length = n := by simp [uFull, hout]; omega
  have hvFull : vFull.length = n := by simp [vFull, hout]; omega
  let mFull := List.zipWith (fun x y => x != y) uFull vFull
  let pFull := List.zipWith (fun x y => x && !y) uFull vFull
  have hmFull : mFull.length = n := by simp [mFull, huFull, hvFull]
  have hpFull : pFull.length = n := by simp [pFull, huFull, hvFull]
  have hout'_len : (mFull ++ pFull).length = 2 * n := by
    simp [List.length_append, hmFull, hpFull]; omega
  have hm_take : (mFull ++ pFull).take (2 * d) = mFull.take (2 * d) := by
    rw [List.take_append_of_le_length (by omega)]
  have hp_drop : ((mFull ++ pFull).drop n).take (2 * d) = pFull.take (2 * d) := by
    rw [List.drop_left' hmFull]
  have hcoord : ∀ i < 2 * d,
      ((mFull ++ pFull).take (2 * d))[i]?.getD false =
        ((out.take (2 * d))[i]?.getD false != ((out.drop n).take (2 * d))[i]?.getD false) ∧
      (((mFull ++ pFull).drop n).take (2 * d))[i]?.getD false =
        ((out.take (2 * d))[i]?.getD false && !((out.drop n).take (2 * d))[i]?.getD false) := by
    intro i hi
    rw [hm_take, hp_drop]
    have hi_n : i < n := by omega
    have h1 : i < (mFull.take (2 * d)).length := by simp [hmFull]; omega
    have h2 : i < (pFull.take (2 * d)).length := by simp [hpFull]; omega
    have h3 : i < (out.take (2 * d)).length := by simp [hout]; omega
    have h4 : i < ((out.drop n).take (2 * d)).length := by simp [hout]; omega
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
        List.getElem?_eq_getElem h3, List.getElem?_eq_getElem h4]
    simp only [Option.getD_some, List.getElem_take, mFull, pFull, uFull, vFull,
      List.getElem_zipWith]
    exact ⟨trivial, trivial⟩
  refine ⟨hout'_len, ?_, ?_, ?_, ?_⟩
  · -- Support containment
    intro i hp
    obtain ⟨hm_i, hp_i⟩ := hcoord i.val i.isLt
    rw [hm_i]
    rw [hp_i] at hp
    revert hp
    cases (out.take (2 * d))[i.val]?.getD false <;>
      cases ((out.drop n).take (2 * d))[i.val]?.getD false <;>
      decide
  · -- Nonzero support
    intro hne
    by_contra hall
    push Not at hall
    apply hne
    apply List.ext_getElem
    · simp [hout]; omega
    · intro i hi1 hi2
      have hi_2d : i < 2 * d := by simp [hout] at hi1; omega
      have hmf := hall ⟨i, hi_2d⟩
      obtain ⟨hm_i, _⟩ := hcoord i hi_2d
      rw [hm_i] at hmf
      rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hmf
      simp only [Option.getD_some] at hmf
      revert hmf
      cases (out.take (2 * d))[i] <;> cases ((out.drop n).take (2 * d))[i] <;> decide
  · -- ZMod (2^d) linear kernel equivalence
    intro hmod
    have hcast :
        ((∑ i ∈ range (2 * d),
            ((out.take (2 * d))[i]?.getD false).toNat *
              ∑ j ∈ range d, (a[i * d + j]?.getD false).toNat * 2 ^ j : ℕ) : ZMod (2 ^ d)) =
        ((∑ i ∈ range (2 * d),
            (((out.drop n).take (2 * d))[i]?.getD false).toNat *
              ∑ j ∈ range d, (a[i * d + j]?.getD false).toNat * 2 ^ j : ℕ) : ZMod (2 ^ d)) :=
      (ZMod.natCast_eq_natCast_iff' _ _ (2 ^ d)).mpr hmod
    rw [Nat.cast_sum, Nat.cast_sum] at hcast
    have hcast' :
        (∑ i ∈ range (2 * d),
            (((out.take (2 * d))[i]?.getD false).toNat : ZMod (2 ^ d)) *
              ((∑ j ∈ range d, (a[i * d + j]?.getD false).toNat * 2 ^ j : ℕ) : ZMod (2 ^ d))) =
        (∑ i ∈ range (2 * d),
            ((((out.drop n).take (2 * d))[i]?.getD false).toNat : ZMod (2 ^ d)) *
              ((∑ j ∈ range d, (a[i * d + j]?.getD false).toNat * 2 ^ j : ℕ) : ZMod (2 ^ d))) := by
      simpa only [Nat.cast_mul] using hcast
    have hsub :
        (∑ i ∈ range (2 * d),
          ((((out.take (2 * d))[i]?.getD false).toNat : ZMod (2 ^ d)) -
           ((((out.drop n).take (2 * d))[i]?.getD false).toNat : ZMod (2 ^ d))) *
          ((∑ j ∈ range d, (a[i * d + j]?.getD false).toNat * 2 ^ j : ℕ) : ZMod (2 ^ d))) = 0 := by
      have h1 :
          (∑ i ∈ range (2 * d),
            ((((out.take (2 * d))[i]?.getD false).toNat : ZMod (2 ^ d)) -
             ((((out.drop n).take (2 * d))[i]?.getD false).toNat : ZMod (2 ^ d))) *
            ((∑ j ∈ range d, (a[i * d + j]?.getD false).toNat * 2 ^ j : ℕ) : ZMod (2 ^ d))) =
          (∑ i ∈ range (2 * d),
            (((out.take (2 * d))[i]?.getD false).toNat : ZMod (2 ^ d)) *
            ((∑ j ∈ range d, (a[i * d + j]?.getD false).toNat * 2 ^ j : ℕ) : ZMod (2 ^ d))) -
          (∑ i ∈ range (2 * d),
            ((((out.drop n).take (2 * d))[i]?.getD false).toNat : ZMod (2 ^ d)) *
            ((∑ j ∈ range d, (a[i * d + j]?.getD false).toNat * 2 ^ j : ℕ) : ZMod (2 ^ d))) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [h1]
      exact sub_eq_zero.mpr hcast'
    refine Eq.trans ?_ hsub
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    obtain ⟨hm_i, hp_i⟩ := hcoord i hi
    rw [hm_i, hp_i]
    exact (bool_diff_zmod d _ _ _).symm
  · -- Coordinate correspondence
    intro i
    obtain ⟨hm_i, hp_i⟩ := hcoord i.val i.isLt
    rw [hm_i, hp_i]
    cases (out.take (2 * d))[i.val]?.getD false <;>
      cases ((out.drop n).take (2 * d))[i.val]?.getD false <;> simp

end OMA.Proof_R4_H1_R4_H2_R3_H3_R4_H3

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R4.H3 :=
  OMA.Proof_R4_H1_R4_H2_R3_H3_R4_H3.h3_main
