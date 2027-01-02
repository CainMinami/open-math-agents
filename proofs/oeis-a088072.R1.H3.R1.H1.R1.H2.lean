import OMAReductions.R_oeis_a088072_R1_H3_R1_H1_R1
import Mathlib

/-! A square lattice box gives a nonzero vector with norm strictly between minus twice the base and twice the base. -/

namespace UpperSquare

theorem generator (a b : ℕ) (ha : 1 < a) (hmod : a % 8 = 7)
    (hd : (a:ℤ) ∣ (b:ℤ)^2-2) :
    ∃ z : Zsqrtd 2, z.norm.natAbs = a ∧ z.re^2 ≤ a ∧ z.im^2 ≤ a ∧
      (a:ℤ) ∣ z.re - b*z.im := by
  let _ : NeZero a := ⟨by omega⟩
  let f (i : Fin (a.sqrt+1) × Fin (a.sqrt+1)) :=
    ((i.1.val : ZMod a) - b*i.2.val)
  have hcard : Fintype.card (ZMod a) <
      Fintype.card (Fin (a.sqrt+1) × Fin (a.sqrt+1)) := by
    simpa [pow_two] using Nat.lt_succ_sqrt' a
  obtain ⟨i,j,hne,hij⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let x : ℤ := i.1.val - (j.1.val:ℤ)
  let y : ℤ := i.2.val - (j.2.val:ℤ)
  let z : Zsqrtd 2 := ⟨x,y⟩
  have hdiv : (a:ℤ) ∣ x - b*y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold x y
    push_cast
    unfold f at hij
    linear_combination hij
  have hdN : (a:ℤ) ∣ z.norm := by
    change (a:ℤ) ∣ x*x-2*y*y
    rw [show x*x-2*y*y = (x-b*y)*(x+b*y)+((b:ℤ)^2-2)*y^2 by ring]
    exact dvd_add (dvd_mul_of_dvd_left hdiv _) (dvd_mul_of_dvd_left hd _)
  have hz : z.norm ≠ 0 := by
    intro hn
    have hns (k : ℤ) : (2:ℤ) ≠ k*k := by
      intro h
      rcases le_or_gt k 1 with hk|hk
      · rcases le_or_gt k (-2) with hh|hh
        · nlinarith
        · interval_cases k <;> norm_num at h
      · have : 2 ≤ k := by omega
        nlinarith
    have h0 := (Zsqrtd.norm_eq_zero hns z).mp hn
    have hx : x = 0 := congrArg Zsqrtd.re h0
    have hy : y = 0 := congrArg Zsqrtd.im h0
    unfold x at hx
    unfold y at hy
    exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have small (u v : Fin (a.sqrt+1)) : ((u.val:ℤ)-v.val)^2 < (a:ℤ) := by
    have hw : (a.sqrt:ℤ)^2 ≤ a := by exact_mod_cast Nat.sqrt_le' a
    have hb : (a.sqrt:ℤ)^2 < a := by
      by_contra! hh
      have he : a.sqrt^2 = a := by exact_mod_cast le_antisymm hw hh
      have hs : a.sqrt^2 % 8 ≠ 7 := by
        rw [Nat.pow_mod]
        have ht := Nat.mod_lt a.sqrt (by decide : 0 < 8)
        interval_cases a.sqrt % 8 <;> decide
      exact hs (by rwa [he])
    have h1 : -(a.sqrt:ℤ) ≤ (u.val:ℤ)-v.val := by omega
    have h2 : (u.val:ℤ)-v.val ≤ a.sqrt := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have hx : x^2 < a := small i.1 j.1
  have hy : y^2 < a := small i.2 j.2
  refine ⟨z, ?_, hx.le, hy.le, hdiv⟩
  obtain ⟨k,hk⟩ := hdN
  have he : x*x - 2*y*y = a*k := hk
  have hlow : -2 < k := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ (a:ℤ) by positivity)]
  have hhigh : k < 2 := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ (a:ℤ) by positivity)]
  rw [hk]
  interval_cases k
  · simp
  · exact (hz (by simpa using hk)).elim
  · simp

end UpperSquare

theorem OMA.solution : OMA.R_oeis_a088072_R1_H3_R1_H1_R1.H2 := UpperSquare.generator
