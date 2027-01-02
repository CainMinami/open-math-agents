import OMAReductions.R_OeisA238585_conjecture_2_R1_H2_R1_H2_R1
import Mathlib

/-! Prime index conversion and a lower-bound sieve for a sum of two squares. -/

open Finset

private theorem lowerSieveD : ∀ (S R : Finset ℕ) (f : ℕ → ℕ) (w : Finset ℕ → ℤ),
    (w ∅ = 1 ∧
    (∀ T ⊆ R, T.Nonempty → (∑ d ∈ T.powerset, w d) ≤ 0)) →
    (∑ d ∈ R.powerset, w d * ((S.filter (fun q => ∀ r ∈ d, r ∣ f q)).card:ℤ)) ≤
      ((S.filter (fun q => ∀ r ∈ R, ¬ r ∣ f q)).card:ℤ) := by
  intro S R f w hw
  have hsum (d : Finset ℕ) :
      w d * ((S.filter (fun q => ∀ r ∈ d, r ∣ f q)).card:ℤ) =
        ∑ q ∈ S, if ∀ r ∈ d, r ∣ f q then w d else 0 := by
    rw [← sum_boole,Finset.mul_sum]
    simp only [mul_ite,mul_one,mul_zero]
  simp_rw [hsum]
  rw [sum_comm,← sum_boole]
  apply sum_le_sum
  intro q _
  let T := R.filter (fun r => r ∣ f q)
  have hT : (R.powerset.filter (fun d => ∀ r ∈ d, r ∣ f q)) = T.powerset := by
    ext d
    rw [mem_filter,mem_powerset,mem_powerset]
    exact ⟨fun h r hr => mem_filter.mpr ⟨h.1 hr,h.2 r hr⟩,
      fun h => ⟨fun _ hr => (mem_filter.mp (h hr)).1,fun _ hr => (mem_filter.mp (h hr)).2⟩⟩
  rw [← sum_filter,hT]
  split_ifs with h
  · have he : T = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun r hr => h r (mem_filter.mp hr).1 (mem_filter.mp hr).2)
    simp [he,hw.1]
  · push Not at h
    obtain ⟨r,hr,hd⟩ := h
    exact hw.2 T (filter_subset _ _) ⟨r,mem_filter.mpr ⟨hr,hd⟩⟩

theorem OMA.solution : OMA.R_OeisA238585_conjecture_2_R1_H2_R1_H2_R1.H3 := lowerSieveD
