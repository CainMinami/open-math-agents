import OMAReductions.R_oeis_a016742_R2_H1_R1_H1_R1_H1_R1
import Mathlib

open Finset Matrix OMA.S_oeis_a016742

private lemma gram_energy {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) :
    (∑ j, (∑ i, H i j)^2) = ∑ i, ∑ k, ∑ j, H i j * H k j := by
  calc
    _ = ∑ j, ∑ i, ∑ k, H i j * H k j := by
      apply sum_congr rfl
      intro j _
      rw [sq, sum_mul_sum]
    _ = ∑ i, ∑ j, ∑ k, H i j * H k j := sum_comm
    _ = _ := sum_congr rfl fun i _ => sum_comm

private lemma sharp {n : ℕ} {s : ℤ} (hs : 0 < s) (he : s^2 = n)
    (r c : Fin n → ℤ) (hr : ∀ i, s ≤ r i)
    (ht : ∑ i, r i = ∑ i, c i) (hc : ∑ i, (c i)^2 ≤ (n : ℤ) * n) :
    (∀ i, r i = s) ∧ (∀ i, c i = s) ∧ ∑ i, (c i)^2 = (n : ℤ) * n := by
  have hsum : (n : ℤ) * s ≤ ∑ i, c i := by
    rw [← ht]
    simpa using (sum_le_sum (s := univ) (fun i _ => hr i))
  have hv : (∑ i, (c i - s)^2) = ∑ i, (c i)^2 - 2*s*(∑ i, c i) + (n : ℤ)*n := by
    simp only [show ∀ i, (c i - s)^2 = (c i)^2 - 2*s*c i + s^2 by intro i; ring,
      sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, he]
  have hv0 : (∑ i, (c i - s)^2) = 0 := by
    apply le_antisymm _ (sum_nonneg fun _ _ => sq_nonneg _)
    nlinarith only [hv, hc, mul_le_mul_of_nonneg_left hsum hs.le,
      congrArg (fun z : ℤ => (n : ℤ) * z) he]
  have heq : ∀ i, c i = s := by
    intro i
    have hi := (sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (c j - s)).mp hv0 i (mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
  refine ⟨?_, heq, ?_⟩
  · have h0 : (∑ i, (r i - s)) = 0 := by
      rw [sum_sub_distrib, ht]
      simp [heq]
    intro i
    exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
      (fun j _ => sub_nonneg.mpr (hr j))).mp h0 i (mem_univ _))
  · simp [heq, he]

theorem OMA.solution : OMA.R_oeis_a016742_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro n s hs he H hpm hr hdot
  let G := fun i k => ∑ j, H i j * H k j
  let D := fun i k : Fin n => if i = k then (n : ℤ) else 0
  have hle : ∀ i k, G i k ≤ D i k := by
    intro i k
    by_cases hik : i = k
    · subst k
      have t : ∀ j, H i j * H i j = 1 := by
        intro j
        rcases hpm i j with h | h <;> simp [h]
      simp [G,D,t]
    · simpa only [D, if_neg hik] using hdot i k hik
  have hd : ∑ i, ∑ k, D i k = (n : ℤ) * n := by simp [D]
  have hbound : (∑ i, (∑ j, H j i)^2) ≤ (n : ℤ) * n := by
    rw [gram_energy, ← hd]
    exact sum_le_sum fun i _ => sum_le_sum fun k _ => hle i k
  obtain ⟨hra,hca,hfull⟩ := sharp hs he (fun i => ∑ j, H i j)
    (fun j => ∑ i, H i j) hr sum_comm hbound
  have hz : ∑ i, ∑ k, (D i k - G i k) = 0 := by
    rw [gram_energy] at hfull
    simp only [sum_sub_distrib, hd]
    exact sub_eq_zero.mpr hfull.symm
  refine ⟨hpm, ?_, s, hra, hca⟩
  ext i k
  have hrow := (sum_eq_zero_iff_of_nonneg
    (fun a _ => sum_nonneg fun b _ => sub_nonneg.mpr (hle a b))).mp hz i (mem_univ _)
  have h := sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun b _ => sub_nonneg.mpr (hle i b))).mp hrow k (mem_univ _))
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  change G i k = _
  rw [← h]
  by_cases h' : i = k <;> simp [D,h']
