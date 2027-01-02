import OMAStatements.S_mo_264814_c2

open scoped Pointwise
open Finset OMA.S_mo_264814_c2

private lemma initial_card {X : ℕ → ℤ} (hX : StrictMono X) (n : ℕ) :
    (initial X n).card = n := by
  rw [initial, card_image_of_injective _ hX.injective, card_range]

private lemma growth (A : Finset ℤ) (ha : A.Nonempty) (k : ℕ)
    (hk : (A + A).card ≤ k * A.card) :
    ((A - A + (A - A)) + A).card ≤ k ^ 5 * A.card := by
  have hr : ((A + A).card : ℚ≥0) / A.card ≤ k := by
    apply (div_le_iff₀ (by positivity : (0 : ℚ≥0) < A.card)).2
    exact_mod_cast hk
  have he : (A - A + (A - A)) + A = 3 • A - 2 • A := by
    rw [show 3 • A = 2 • A + A from succ_nsmul A 2, two_nsmul]
    simp only [sub_eq_add_neg, neg_add_rev]
    ac_rfl
  rw [he]
  have hb := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add ha A 3 2
  have h := hb.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (by positivity) hr (3 + 2)) (by positivity))
  norm_num at h
  exact_mod_cast h

theorem OMA.solution : type_of% @OMA.S_mo_264814_c2.main := by
  intro X hX
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k ^ 5, ?_⟩
    intro n m hn hnm
    have hm := hn.trans_le hnm
    have hs : initial X n ⊆ initial X m :=
      image_subset_image (range_mono hnm)
    have hn' : (initial X n).Nonempty := card_pos.mp (by rwa [initial_card hX])
    have hb : ((differences X m + differences X m) + initial X n).card ≤ k ^ 5 * m := by
      apply (card_le_card (add_subset_add (Finset.Subset.refl _) hs)).trans
      have hg := growth (initial X m) (hn'.mono hs) k (by
        rw [initial_card hX]
        exact (hk m hm).le)
      rwa [initial_card hX] at hg
    have hc : (((differences X m + differences X m) + initial X n).card : ℝ) ≤
        ((k ^ 5 * m : ℕ) : ℝ) / n * (initial X n).card := by
      rw [initial_card hX, div_mul_cancel₀ _ (by positivity)]
      exact_mod_cast hb
    obtain ⟨F, -, hf, hcov⟩ := ruzsa_covering_add hn' hc
    refine ⟨F, ?_, hcov⟩
    exact_mod_cast (le_div_iff₀ (by positivity : (0 : ℝ) < n)).mp hf
  · rintro ⟨C, hc⟩
    refine ⟨C + 1, ?_⟩
    intro m hm
    obtain ⟨F, hf, hcov⟩ := hc 1 m (by decide) hm
    rw [mul_one] at hf
    have h1 : differences X 1 = 0 := by
      simp [differences, initial, range_one, ← Finset.singleton_zero]
    rw [h1, add_zero] at hcov
    have hx : X 0 ∈ initial X m := mem_image_of_mem X (mem_range.mpr hm)
    let f : ℤ → ℤ := fun z => z - (X 0 + X 0)
    have hi : Function.Injective f := by
      intro a b h
      unfold f at h
      omega
    have hs : (initial X m + initial X m).image f ⊆ F := by
      intro z hz
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hz
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hs
      apply hcov
      change a + b - (X 0 + X 0) ∈ _
      rw [show a + b - (X 0 + X 0) = a - X 0 + (b - X 0) by ring]
      exact add_mem_add (sub_mem_sub ha hx) (sub_mem_sub hb hx)
    have h := (card_le_card hs).trans hf
    rw [card_image_of_injective _ hi] at h
    rw [Nat.add_mul, one_mul]
    omega
