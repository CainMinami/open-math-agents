import OMAReductions.R_antichain_shadow_bounded_vc_dimension_c2_R2

-- Reduction antichain-shadow-bounded-vc-dimension-c2.R2.H3.R1 of step H3 of reduction R2 (Shadows of antichains with bounded VC-dimension)
-- Credit: @romanturtle3126
-- Each H becomes its own step once this file is accepted. Proving both of them proves step H3.

/-!
# Step H3 of reduction R2: the LYM profile

Step H3 asks for the strict inequality `|𝒜| < |shadow|` for antichains with two different member
sizes, VC dimension at most `d`, `d ≥ 3`, outside the regime settled in R2.

Write `m` for the number of points of the union of the family. The LYM inequality for shadows
(Mathlib, `Finset.le_card_falling_div_choose`) gives, for every antichain whose members have at
least `d` points and with no hypothesis on the VC dimension,

  `∑ A ∈ 𝒜, (m choose d) / (m choose |A|) ≤ |shadow|`.

This is proved here (`profile_main`). So the strict inequality holds whenever the left side,
the LYM profile of the family, exceeds `|𝒜|`. The regime of R2 is the special case in which every
term of the sum is at least one.

What is left is the case in which the profile is at most `|𝒜|`: the members with more than `d`
missing points outweigh the others. It is split by the dimension: `H1` is `d = 3`, the first
dimension not settled (dimensions 1 and 2 are step H2 of R2), and `H2` is `d ≥ 4`.

The problem is Conjecture 4.1 of Xiaochen Zhao and Gennian Ge, arXiv 2611.24505. Nothing here
uses the first reduction of the problem.
-/

namespace OMA.R_antichain_shadow_bounded_vc_dimension_c2_R2_H3_R1
open OMA.S_antichain_shadow_bounded_vc_dimension_c2

section Slices

variable {α : Type*} [Fintype α]

/-- The sum of `1 / (m choose |A|)` over the family, grouped by the size of the member. -/
private theorem profile_sum (d : ℕ) (𝒜 : Finset (Finset α)) (hsize : ∀ A ∈ 𝒜, d ≤ A.card) :
    ∑ A ∈ 𝒜, (1 : ℚ) / ((Fintype.card α).choose A.card : ℚ) =
      ∑ r ∈ Finset.range (Fintype.card α - d + 1),
        ((𝒜.slice (Fintype.card α - r)).card : ℚ) /
          ((Fintype.card α).choose (Fintype.card α - r) : ℚ) := by
  have hmaps : ∀ A ∈ 𝒜, Fintype.card α - A.card ∈ Finset.range (Fintype.card α - d + 1) := by
    intro A hA
    have h1 := hsize A hA
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  have hr' := Finset.mem_range.mp hr
  have hfib : 𝒜.filter (fun A => Fintype.card α - A.card = r) =
      𝒜.slice (Fintype.card α - r) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_slice]
    have hA := Finset.card_le_univ A
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega⟩
  rw [hfib]
  have hconst : ∀ A ∈ 𝒜.slice (Fintype.card α - r),
      (1 : ℚ) / ((Fintype.card α).choose A.card : ℚ) =
        1 / ((Fintype.card α).choose (Fintype.card α - r) : ℚ) := by
    intro A hA
    rw [(Finset.mem_slice.mp hA).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one_div]

end Slices

section General

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The LYM inequality for the `d`-shadow, member by member. No VC hypothesis. -/
private theorem profile_le_falling (d : ℕ) (𝒜 : Finset (Finset α))
    (hanti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset α)))
    (hsize : ∀ A ∈ 𝒜, d ≤ A.card) (hd : d ≤ Fintype.card α) :
    ∑ A ∈ 𝒜, ((Fintype.card α).choose d : ℚ) / ((Fintype.card α).choose A.card : ℚ) ≤
      ((Finset.falling d 𝒜).card : ℚ) := by
  have h := Finset.le_card_falling_div_choose (𝕜 := ℚ) (Nat.sub_le (Fintype.card α) d) hanti
  rw [Nat.sub_sub_self hd, ← profile_sum d 𝒜 hsize] at h
  have hpos : (0 : ℚ) < ((Fintype.card α).choose d : ℚ) := by
    exact_mod_cast Nat.choose_pos hd
  have h2 := (le_div_iff₀ hpos).mp h
  have h3 : ∑ A ∈ 𝒜, ((Fintype.card α).choose d : ℚ) / ((Fintype.card α).choose A.card : ℚ) =
      (∑ A ∈ 𝒜, (1 : ℚ) / ((Fintype.card α).choose A.card : ℚ)) *
        ((Fintype.card α).choose d : ℚ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    ring
  rw [h3]
  exact h2

end General

/-- Transfer from `Fin n` to a ground set of exactly the points of `U`. -/
private theorem transfer_profile {α : Type*} [Fintype α] [DecidableEq α] (n d : ℕ)
    (e : α ↪ Fin n) (f : Finset (Fin n) → Finset α) (U : Finset (Fin n))
    (hgf : ∀ A, A ⊆ U → (f A).map e = A) (hmono : ∀ A B, A ⊆ B → f A ⊆ f B)
    (hcardα : Fintype.card α = U.card)
    (𝒜 : Finset (Finset (Fin n))) (hAU : ∀ A ∈ 𝒜, A ⊆ U)
    (hanti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n))))
    (hsize : ∀ A ∈ 𝒜, d ≤ A.card) (hd : d ≤ U.card) :
    ∑ A ∈ 𝒜, ((U.card.choose d : ℕ) : ℚ) / ((U.card.choose A.card : ℕ) : ℚ) ≤
      ((shadow n d 𝒜).card : ℚ) := by
  have hcardf : ∀ A, A ⊆ U → (f A).card = A.card := fun A hA => by
    rw [← Finset.card_map e, hgf A hA]
  have hinj : Set.InjOn f (𝒜 : Set (Finset (Fin n))) := by
    intro A hA B hB hAB
    have h1 := hgf A (hAU A (Finset.mem_coe.mp hA))
    rw [hAB, hgf B (hAU B (Finset.mem_coe.mp hB))] at h1
    exact h1.symm
  have hanti' : IsAntichain (· ⊆ ·) ((𝒜.image f : Finset (Finset α)) : Set (Finset α)) := by
    intro S hS T hT hne' hST
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS)
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hT)
    have h1 : (f A).map e ⊆ (f B).map e := Finset.map_subset_map.mpr hST
    rw [hgf A (hAU A hA), hgf B (hAU B hB)] at h1
    exact hanti (Finset.mem_coe.mpr hA) (Finset.mem_coe.mpr hB) (fun h => hne' (by rw [h])) h1
  have hsize' : ∀ S ∈ 𝒜.image f, d ≤ S.card := by
    intro S hS
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hS
    rw [hcardf A (hAU A hA)]
    exact hsize A hA
  have hshadow : shadow n d 𝒜 = (Finset.falling d (𝒜.image f)).image (fun S => S.map e) := by
    ext T
    simp only [shadow, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_image,
      Finset.mem_falling]
    constructor
    · rintro ⟨A, hA, hTA, hT⟩
      have hTU : T ⊆ U := hTA.trans (hAU A hA)
      refine ⟨f T, ⟨⟨f A, ⟨A, hA, rfl⟩, hmono T A hTA⟩, ?_⟩, hgf T hTU⟩
      rw [hcardf T hTU]
      exact hT
    · rintro ⟨S, ⟨⟨S', ⟨A, hA, rfl⟩, hSS'⟩, hS⟩, rfl⟩
      refine ⟨A, hA, ?_, ?_⟩
      · have h1 : S.map e ⊆ (f A).map e := Finset.map_subset_map.mpr hSS'
        rw [hgf A (hAU A hA)] at h1
        exact h1
      · rw [Finset.card_map]
        exact hS
  have hshcard : (shadow n d 𝒜).card = (Finset.falling d (𝒜.image f)).card := by
    rw [hshadow]
    exact Finset.card_image_of_injective _ (Finset.map_injective e)
  have h := profile_le_falling d (𝒜.image f) hanti' hsize' (by rw [hcardα]; exact hd)
  rw [Finset.sum_image hinj] at h
  rw [hshcard]
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl (fun A hA => ?_)
  rw [hcardf A (hAU A hA), hcardα]

/-- The LYM profile of an antichain is at most the size of its `d`-shadow. Here `m` is the number
of points of the union of the family, and there is no VC hypothesis. -/
private theorem profile_main (n d : ℕ) (𝒜 : Finset (Finset (Fin n))) (hne : 𝒜.Nonempty)
    (hanti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n))))
    (hsize : ∀ A ∈ 𝒜, d ≤ A.card) :
    ∑ A ∈ 𝒜, (((𝒜.biUnion id).card.choose d : ℕ) : ℚ) /
        (((𝒜.biUnion id).card.choose A.card : ℕ) : ℚ) ≤ ((shadow n d 𝒜).card : ℚ) := by
  have hAU : ∀ A ∈ 𝒜, A ⊆ 𝒜.biUnion id := fun A hA => Finset.subset_biUnion_of_mem id hA
  obtain ⟨A0, hA0⟩ := hne
  have hd : d ≤ (𝒜.biUnion id).card :=
    le_trans (hsize A0 hA0) (Finset.card_le_card (hAU A0 hA0))
  exact transfer_profile n d
    (Function.Embedding.subtype (fun x => x ∈ 𝒜.biUnion id))
    (fun A => A.subtype (fun x => x ∈ 𝒜.biUnion id)) (𝒜.biUnion id)
    (fun A hA => Finset.subtype_map_of_mem hA) (fun A B h => Finset.subtype_mono h)
    (Fintype.card_coe _) 𝒜 hAU hanti hsize hd

/-- Dimension 3 with an LYM profile of at most `|𝒜|`: two different member sizes, some member
misses more than 3 points of the union, and the profile does not exceed the size of the family. -/
def H1 : Prop :=
  ∀ (n : ℕ) (𝒜 : Finset (Finset (Fin n))),
    𝒜.Nonempty → IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n))) → 𝒜.vcDim ≤ 3 →
    (∀ A ∈ 𝒜, 3 + 1 ≤ A.card) →
    (∃ A ∈ 𝒜, A.card + 3 < (𝒜.biUnion id).card) →
    (∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A.card ≠ B.card) →
    (∑ A ∈ 𝒜, (((𝒜.biUnion id).card.choose 3 : ℕ) : ℚ) /
        (((𝒜.biUnion id).card.choose A.card : ℕ) : ℚ) ≤ (𝒜.card : ℚ)) →
    𝒜.card < (shadow n 3 𝒜).card

/-- Dimension at least 4 with an LYM profile of at most `|𝒜|`. -/
def H2 : Prop :=
  ∀ (n d : ℕ), 4 ≤ d → ∀ 𝒜 : Finset (Finset (Fin n)),
    𝒜.Nonempty → IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n))) → 𝒜.vcDim ≤ d →
    (∀ A ∈ 𝒜, d + 1 ≤ A.card) →
    (∃ A ∈ 𝒜, A.card + d < (𝒜.biUnion id).card) →
    (∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A.card ≠ B.card) →
    (∑ A ∈ 𝒜, (((𝒜.biUnion id).card.choose d : ℕ) : ℚ) /
        (((𝒜.biUnion id).card.choose A.card : ℕ) : ℚ) ≤ (𝒜.card : ℚ)) →
    𝒜.card < (shadow n d 𝒜).card

theorem main : H1 → H2 → OMA.R_antichain_shadow_bounded_vc_dimension_c2_R2.H3 := by
  intro h1 h2 n d hd 𝒜 hne hanti hvc hsize hout hnon
  by_cases hprof : (∑ A ∈ 𝒜, (((𝒜.biUnion id).card.choose d : ℕ) : ℚ) /
      (((𝒜.biUnion id).card.choose A.card : ℕ) : ℚ)) ≤ (𝒜.card : ℚ)
  · rcases Nat.lt_or_ge 3 d with h4 | h3
    · exact h2 n d h4 𝒜 hne hanti hvc hsize hout hnon hprof
    · have hd3 : d = 3 := by omega
      subst hd3
      exact h1 n 𝒜 hne hanti hvc hsize hout hnon hprof
  · have hlt := not_le.mp hprof
    have hle := profile_main n d 𝒜 hne hanti (fun A hA => by have := hsize A hA; omega)
    exact_mod_cast lt_of_lt_of_le hlt hle

end OMA.R_antichain_shadow_bounded_vc_dimension_c2_R2_H3_R1
