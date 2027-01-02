import OMAReductions.R_oeis_a191677_R1_H1_R2_H1_R1
import Mathlib

open Finset

private def allowedD (p : ℕ) : Prop := p%30 = 17 ∨ p%30 = 23 ∨ p%30 = 29

private theorem rankD (S : Finset ℕ) (hs : ∀ p ∈ S, allowedD p) (M : ℕ) (hmax : ∀ p ∈ S, p ≤ M) :
    29*S.card ≤ 3*M := by
  let f := fun p : ℕ => (p+1)/10
  have inj : Set.InjOn f S := by
    intro p hp q hq he
    have h1 := hs p hp
    have h2 := hs q hq
    unfold allowedD at h1 h2
    unfold f at he
    omega
  have hi : S.image f ⊆ Icc 1 ((3*M)/29) := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    have h := hs p hp
    have := hmax p hp
    unfold allowedD at h
    rw [mem_Icc]
    unfold f
    omega
  have := card_le_card hi
  rw [card_image_of_injOn inj,Nat.card_Icc] at this
  omega

private theorem reciprocalD (S : Finset ℕ) (hs : ∀ p ∈ S, allowedD p) :
    (∑ p ∈ S, (1:ℚ)/p) ≤ 3/29 * harmonic S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp [harmonic]
    let p := S.max' hne
    have hp : p ∈ S := S.max'_mem hne
    have hle := rankD S hs p (fun q hq => le_max' S q hq)
    have hc := card_erase_add_one hp
    have hlt := ih (S.erase p) (erase_ssubset hp) (fun q hq => hs _ (mem_of_mem_erase hq))
    have hpos : 0 < p := by omega
    have aux : (1:ℚ)/p ≤ 3/29 * (↑((S.erase p).card + 1) : ℚ)⁻¹ := by
      have hr : 29*((↑((S.erase p).card + 1) : ℚ)) ≤ 3*(p:ℚ) := by exact_mod_cast (by omega : 29*((S.erase p).card+1) ≤ 3*p)
      have hrp : (0:ℚ) < p := by positivity
      field_simp
      linarith
    rw [← add_sum_erase S (fun q => (1:ℚ)/q) hp, ← hc, harmonic_succ]
    linarith

private theorem boundD (S : Finset ℕ) (j : ℕ) (hj : 1 ≤ j)
    (hs : ∀ p ∈ S, allowedD p)
    (he : 2*(j:ℚ) < 1/3+1/5+∑ p ∈ S, (1:ℚ)/p) :
    2^(27*j-8) < S.card := by
  by_contra! hc
  have ht := reciprocalD S hs
  have hj' : (1:ℚ) ≤ j := by exact_mod_cast hj
  have hne : S.card ≠ 0 := by
    intro hz
    rw [card_eq_zero.mp hz,sum_empty] at he
    linarith
  have hlog := Real.log_le_log (by positivity : (0:ℝ) < S.card)
    (show (S.card:ℝ) ≤ (2:ℝ)^(27*j-8) by exact_mod_cast hc)
  rw [Real.log_pow] at hlog
  have hmean := harmonic_le_one_add_log S.card
  have hlow : 2*(j:ℝ) < 1/3+1/5+3/29 * (harmonic S.card:ℝ) := by
    have hq : 2*(j:ℚ) < 1/3+1/5+3/29 * harmonic S.card := by linarith
    have hcast : (↑(2*(j:ℚ)) : ℝ) < (↑(1/3+1/5+3/29 * harmonic S.card : ℚ) : ℝ) := Rat.cast_lt.mpr hq
    push_cast at hcast
    exact hcast
  have hh := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (show (0:ℝ) ≤ ↑(27*j-8) by positivity)
  have hje : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hsub : ((27*j-8:ℕ):ℝ) = 27*(j:ℝ)-8 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [hsub] at hlog hh
  linarith

theorem OMA.solution : OMA.R_oeis_a191677_R1_H1_R2_H1_R1.H2 := boundD
