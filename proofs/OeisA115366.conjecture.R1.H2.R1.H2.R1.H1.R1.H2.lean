import OMAReductions.R_OeisA115366_conjecture_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! Partition the composite values into disjoint least-factor fibres. -/

open Filter Finset OeisA115366

theorem OMA.solution : OMA.R_OeisA115366_conjecture_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro n
  let s := Icc 1 (10^n : ℕ)
  let f := fun k : ℕ => k^2 + 3*k + 1
  let t := s.filter fun k => ¬ (f k).Prime
  have hiff (k : ℕ) (hk : k ∈ s) : ¬ (f k).Prime ↔ (f k).minFac ≤ k+1 := by
    have hk' := (mem_Icc.mp hk).1
    dsimp [f]
    constructor
    · intro h
      have hl := Nat.minFac_sq_le_self (by omega : 0 < k^2 + 3*k + 1) h
      by_contra! hgt
      nlinarith
    · intro h hp
      rw [Nat.prime_def_minFac.mp hp |>.2] at h
      nlinarith
  have hm : (t : Set ℕ).MapsTo (fun k => (f k).minFac) (range (10^n + 2)) := by
    intro k hk
    obtain ⟨hs,hn⟩ := mem_filter.mp hk
    have hl := (hiff k hs).mp hn
    have hu := (mem_Icc.mp hs).2
    exact mem_range.mpr (by dsimp; omega)
  have hsum := card_eq_sum_card_fiberwise hm
  have hc : a n + t.card = 10^n := by
    change (s.filter fun k => (f k).Prime).card + t.card = _
    rw [show t = s.filter (fun k => ¬ (f k).Prime) from rfl,
      card_filter_add_card_filter_not]
    simp [s]
  rw [hsum] at hc
  refine Eq.trans (congrArg (a n + ·) ?_) hc
  refine sum_congr rfl fun p _ => congrArg Finset.card ?_
  ext k
  simp only [t, mem_filter]
  change k ∈ s ∧ (f k).minFac = p ∧ p ≤ k+1 ↔ (k ∈ s ∧ ¬ (f k).Prime) ∧ (f k).minFac = p
  constructor
  · rintro ⟨hs,he,hp⟩
    exact ⟨⟨hs,(hiff k hs).mpr (he.symm ▸ hp)⟩,he⟩
  · rintro ⟨⟨hs,hn⟩,he⟩
    exact ⟨hs,he,he ▸ (hiff k hs).mp hn⟩
