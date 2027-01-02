import OMAReductions.R_oeis_a357595_R1_H2_R2_H1_R1
import Mathlib

open Finset OMA.S_oeis_a357595 OMA.R_oeis_a357595_R1

private theorem holesD : ∀ (N : ℕ) (S : Finset ℕ) (f : ℕ → ℕ),
    (∀ z ∈ S, 2 ≤ z ∧ z ≤ N ∧ ¬ z.Prime ∧ f z.minFac = 0) →
    N.sqrt * S.card ≤ ∑ d ∈ N.sqrt.primesLE, (N/d - 4*f d)^2 := by
  intro N S f hS
  let F := fun d : ℕ => S.filter (fun z => z.minFac = d)
  have hcov : S ⊆ N.sqrt.primesLE.biUnion F := by
    intro z hz
    obtain ⟨hl,hu,hp,_⟩ := hS z hz
    have hd := Nat.minFac_prime (by omega : z ≠ 1)
    have hs : z.minFac ≤ N.sqrt := Nat.le_sqrt.mpr (by
      rw [← pow_two]
      exact (Nat.minFac_sq_le_self (by omega) hp).trans hu)
    exact mem_biUnion.mpr ⟨z.minFac, Nat.mem_primesLE.mpr ⟨hs,hd⟩,mem_filter.mpr ⟨hz,rfl⟩⟩
  refine (Nat.mul_le_mul_left N.sqrt ((card_le_card hcov).trans card_biUnion_le)).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  obtain ⟨hs,hp⟩ := Nat.mem_primesLE.mp hd
  rcases (F d).eq_empty_or_nonempty with he|⟨x,hx⟩
  · simp [he]
  obtain ⟨hxS,he⟩ := mem_filter.mp hx
  have hf : f d = 0 := he ▸ (hS x hxS).2.2.2
  have hc : (F d).card ≤ N/d := by
    have hsub : F d ⊆ (Icc 1 (N/d)).image (fun t => t*d) := by
      intro z hz
      obtain ⟨hzS,hez⟩ := mem_filter.mp hz
      obtain ⟨hl,hu,_,_⟩ := hS z hzS
      have hdz : d ∣ z := hez ▸ Nat.minFac_dvd z
      have heq := Nat.div_mul_cancel hdz
      refine mem_image.mpr ⟨z/d,mem_Icc.mpr ⟨?_, Nat.div_le_div_right hu⟩,heq⟩
      by_contra! hlt
      rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hlt),zero_mul] at heq
      omega
    simpa [Nat.card_Icc] using (card_le_card hsub).trans card_image_le
  have hle : N.sqrt ≤ N/d := (Nat.le_div_iff_mul_le hp.pos).mpr
    ((Nat.mul_le_mul_left _ hs).trans (Nat.sqrt_le N))
  rw [hf,mul_zero,Nat.sub_zero,pow_two]
  exact Nat.mul_le_mul hle hc

theorem OMA.solution : OMA.R_oeis_a357595_R1_H2_R2_H1_R1.H2 := holesD
