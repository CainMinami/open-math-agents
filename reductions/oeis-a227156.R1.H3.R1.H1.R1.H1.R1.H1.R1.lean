import OMAReductions.R_oeis_a227156_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-!
Group inputs by their required admissible tuple sizes. The first group
uses size at most 59, and the next uses 62 and 63. For sizes 112, 117
and 145 we separate the explicit constructions from the lower bounds.
For the latter translate the minimum to zero and divide by two. At
each odd prime one nonzero residue is missing. The three remaining
upper bounds on the number of survivors are finite sieve problems.
-/

open Finset OMA.S_oeis_a227156
namespace OMA.R_oeis_a227156_R1_H3_R1_H1_R1_H1_R1_H1_R1

private theorem excluded (k d : ℕ) (he : Even d) (hk : 0 < k)
    (w : ∃ H : Finset ℤ, H.card = k ∧ Admissible H ∧ ∀ x ∈ H, ∀ y ∈ H, x-y ≤ d)
    (bound : ∀ a : ℕ → ℕ, (∀ p ∈ (Icc 3 k).filter Nat.Prime, 0 < a p ∧ a p < p) →
      ((range (d/2)).filter fun i =>
        ((Icc 3 k).filter Nat.Prime).toList.all (fun p => decide ((a p + 2*i)%p ≠ 0))).card < k) :
    s k = d := by
  apply le_antisymm (Nat.sInf_le w)
  by_contra! h
  obtain ⟨H,hc,ha,hb⟩ := Nat.sInf_mem
    (show {t : ℕ | ∃ H : Finset ℤ, H.card = k ∧ Admissible H ∧
      ∀ x ∈ H, ∀ y ∈ H, x-y ≤ t}.Nonempty from ⟨d,w⟩)
  have hne := card_pos.mp (by omega : 0 < H.card)
  let u := H.min' hne
  have hu : u ∈ H := min'_mem H hne
  obtain ⟨b,hb2⟩ := ha 2 (by decide)
  simp only [Nat.cast_ofNat,Int.dvd_iff_emod_eq_zero] at hb2
  let f (z : ℤ) := (z-u).toNat / 2
  have hf (z : ℤ) (hz : z ∈ H) : 2 * (f z : ℤ) = z-u := by
    have hzu : u ≤ z := min'_le H z hz
    have hz' := hb2 z hz
    have hu' := hb2 u hu
    unfold f
    omega
  choose! r hr using ha
  let a (p : ℕ) := ((u-r p) % p).toNat
  have ha' (p : ℕ) (hp : p.Prime) : (a p : ℤ) = (u-r p) % p := by
    have pp : (0:ℤ) < p := by exact_mod_cast hp.pos
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ pp.ne')
  have valid : ∀ p ∈ (Icc 3 k).filter Nat.Prime, 0 < a p ∧ a p < p := by
    intro p hp
    have pr := (mem_filter.mp hp).2
    have pp : (0:ℤ) < p := by exact_mod_cast pr.pos
    have hlim := Int.emod_lt_of_pos (u-r p) pp
    have nz := hr p pr u hu
    rw [Int.dvd_iff_emod_eq_zero] at nz
    have := ha' p pr
    omega
  apply (Nat.not_le.mpr (bound a valid))
  refine le_trans hc.ge ?_
  refine card_le_card_of_injOn f ?_ ?_
  · intro z hz
    refine mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩
    · have hl := hb z hz u hu
      have := hf z hz
      obtain ⟨t,ht⟩ := he
      omega
    · apply List.all_eq_true.mpr
      intro p hp
      apply decide_eq_true
      intro bad
      have pr := (mem_filter.mp (mem_toList.mp hp)).2
      have eq : ((a p : ℤ) + 2*(f z : ℤ)) % p = 0 := by exact_mod_cast bad
      rw [ha' p pr, Int.emod_add_emod, hf z hz, show u-r p+(z-u)=z-r p by ring] at eq
      exact hr p pr z hz (Int.dvd_iff_emod_eq_zero.mpr eq)
  · intro x hx y hy hxy
    have hfx := hf x hx
    have hfy := hf y hy
    omega


def H1 : Prop :=
  ∀ n : ℕ, 4 < n → n ≤ 79 → n ≠ 60 → n ≠ 66 → n ≠ 68 → n ≠ 69 → n ≠ 74 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x+y = n ∧ ∃ k : ℕ, x*y = s k

def H2 : Prop := s 62 = 320 ∧ s 63 = 324

def H3 : Prop := ∀ k d : ℕ, ((k = 112 ∧ d = 640) ∨ (k = 117 ∧ d = 672) ∨ (k = 145 ∧ d = 864)) →
  ∃ H : Finset ℤ, H.card = k ∧ Admissible H ∧ ∀ x ∈ H, ∀ y ∈ H, x-y ≤ d

def H4 : Prop := ∀ k d : ℕ, ((k = 112 ∧ d = 640) ∨ (k = 117 ∧ d = 672) ∨ (k = 145 ∧ d = 864)) →
  ∀ a : ℕ → ℕ, (∀ p ∈ (Icc 3 k).filter Nat.Prime, 0 < a p ∧ a p < p) →
    ((range (d/2)).filter fun i =>
      ((Icc 3 k).filter Nat.Prime).toList.all (fun p => decide ((a p + 2*i)%p ≠ 0))).card < k

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a227156_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro small pair upper lower n hlo hhi
  have opt (k d : ℕ) (h : (k = 112 ∧ d = 640) ∨ (k = 117 ∧ d = 672) ∨ (k = 145 ∧ d = 864)) :
      s k = d := by
    apply excluded k d _ (by omega) (upper k d h) (lower k d h)
    rw [Nat.even_iff]
    omega
  by_cases h60 : n = 60
  · exact ⟨6,54,by decide,by decide,by omega,63,pair.2.symm⟩
  by_cases h66 : n = 66
  · exact ⟨18,48,by decide,by decide,by omega,145,(opt 145 864 (by decide)).symm⟩
  by_cases h68 : n = 68
  · exact ⟨12,56,by decide,by decide,by omega,117,(opt 117 672 (by decide)).symm⟩
  by_cases h69 : n = 69
  · exact ⟨5,64,by decide,by decide,by omega,62,pair.1.symm⟩
  by_cases h74 : n = 74
  · exact ⟨10,64,by decide,by decide,by omega,112,(opt 112 640 (by decide)).symm⟩
  exact small n hlo hhi h60 h66 h68 h69 h74

end OMA.R_oeis_a227156_R1_H3_R1_H1_R1_H1_R1_H1_R1

