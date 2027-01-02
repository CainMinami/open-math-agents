import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H2_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R2_H2_R1.H2 := by
  intro N k hk B hB hfree
  have inj : Function.Injective fun p : ℕ × ℕ => (p.1 + p.2, p.1) := fun p q h => by
    simp only [Prod.ext_iff] at h ⊢
    omega
  refine ⟨(Finset.Icc 1 N ×ˢ B).image fun p => (p.1 + p.2, p.1), ?_, ?_, fun x y d hd arms => ?_⟩
  · intro p hp
    obtain ⟨⟨t,b⟩, htb, rfl⟩ := Finset.mem_image.mp hp
    rw [Finset.mem_product] at htb
    have := Finset.mem_Icc.mp (hB htb.2)
    have := Finset.mem_Icc.mp htb.1
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.2 (by omega), Finset.mem_Icc.2 (by omega)⟩
  · simp [Finset.card_image_of_injective _ inj]
  have offset (u v) (h : (u, v) ∈ (Finset.Icc 1 N ×ˢ B).image fun p => (p.1 + p.2, p.1)) :
      ∃ b ∈ B, u = v + b := by
    obtain ⟨⟨t,b⟩, htb, he⟩ := Finset.mem_image.mp h
    cases he
    exact ⟨b, (Finset.mem_product.mp htb).2, rfl⟩
  obtain ⟨a, -, ha⟩ := offset _ _ (arms (k / 2) le_rfl).2
  have key : ∀ i < k, a + i * d ∈ B := by
    intro i hi
    rcases le_total i (k / 2) with h | h <;> obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    · obtain ⟨b, hb, he⟩ := offset _ _ (arms j (by omega)).2
      rw [hj, add_mul] at ha
      rwa [show a + i * d = b by omega]
    · obtain ⟨b, hb, he⟩ := offset _ _ (arms j (by omega)).1
      rw [hj, add_mul]
      rwa [show a + (k / 2 * d + j * d) = b by omega]
  have := hfree ((fun i => a + i * d) '' Set.Iio k) (Set.image_subset_iff.2 key)
    ⟨a, d, show Set.encard _ = _ by
      rw [Set.InjOn.encard_image fun i _ j _ h => Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h),
        ← Finset.coe_range, Set.encard_coe_eq_coe_finsetCard, Finset.card_range],
      by ext; simp⟩
  norm_cast at this
  omega
