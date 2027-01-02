import OMAReductions.R_OeisA238585_conjecture_2_R1_H2_R2_H2_R1
import Mathlib

/-! # Divisor count for each survivor -/

open Finset
open scoped Classical

private theorem sqOfPair {r s : ℕ} (hr : r.Prime) (hs : s.Prime) :
    IsSquare (r*s) ↔ r = s := by
  constructor
  · rintro ⟨z, hz⟩
    have hf : r ∣ z*z := hz ▸ dvd_mul_right r s
    obtain ⟨u,hu⟩ := (hr.dvd_mul.mp hf).elim id id
    have hsu : s = r * (u*u) := by
      apply Nat.eq_of_mul_eq_mul_left hr.pos
      rw [hz, hu]
      ring
    exact (Nat.prime_dvd_prime_iff_eq hr hs).mp ⟨u*u,hsu⟩
  · rintro rfl
    exact ⟨r,rfl⟩

private theorem countSmall {m a : ℕ} (hm : 1 < m) (hl : a^2 < m)
    (hu : m ≤ 2*a^2) (rough : m < m.minFac^3) :
    let Q := (Icc 2 (a^2)).filter Nat.Prime
    ((Q.filter fun q => q ∣ m).card + (if IsSquare m then 1 else 0)) =
      2 * (if ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ m = r*s then 1 else 0) := by
  intro Q
  by_cases hp : m.Prime
  · have he : (Q.filter fun q => q ∣ m) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro q hq
      obtain ⟨hi,hd⟩ := mem_filter.mp hq
      obtain ⟨hi,hq⟩ := mem_filter.mp hi
      have hqm := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      exact hl.not_ge (hqm ▸ (mem_Icc.mp hi).2)
    have hsq : ¬ IsSquare m := by
      rintro ⟨z,hz⟩
      have hdz : z ∣ m := ⟨z,hz⟩
      rcases (Nat.dvd_prime hp).mp hdz with h|h
      · simp [h] at hz
        omega
      · rw [h] at hz
        nlinarith
    have hn : ¬∃ r s : ℕ, r.Prime ∧ s.Prime ∧ m = r*s := by
      rintro ⟨r,s,hr,hs,heq⟩
      have h := (Nat.prime_dvd_prime_iff_eq hr hp).mp ⟨s,heq⟩
      nlinarith [hr.one_lt, hs.one_lt]
    rw [he, if_neg hsq, if_neg hn]
    simp
  · obtain ⟨r,s,hr,hs,he⟩ :=
      OMA.R_OeisA238585_conjecture_2_R1_H2_R2.product_of_rough hm rough hp
    have hsem : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ m = r*s := ⟨r,s,hr,hs,he⟩
    rw [if_pos hsem]
    have hrb : r ≤ a^2 := by nlinarith [hs.two_le]
    have hsb : s ≤ a^2 := by nlinarith [hr.two_le]
    have hQ : (Q.filter fun q => q ∣ m) = {r,s} := by
      ext q
      rw [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hq,hd⟩
        have hqp := (mem_filter.mp hq).2
        rw [he, hqp.dvd_mul, Nat.prime_dvd_prime_iff_eq hqp hr,
          Nat.prime_dvd_prime_iff_eq hqp hs] at hd
        exact hd
      · rintro (rfl|rfl)
        · exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hr.two_le,hrb⟩,hr⟩, ⟨s,he⟩⟩
        · exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hs.two_le,hsb⟩,hs⟩,
            ⟨r,he.trans (mul_comm _ _)⟩⟩
    rw [hQ, he]
    by_cases h : r = s
    · rw [if_pos ((sqOfPair hr hs).mpr h), h]
      simp
    · rw [if_neg (mt (sqOfPair hr hs).mp h)]
      simp [h]

/-- A nonsquare product contributes two distinct small factors. -/
theorem OMA.solution : OMA.R_OeisA238585_conjecture_2_R1_H2_R2_H2_R1.H2 := by
  intro m a
  exact countSmall (m:=m) (a:=a)
