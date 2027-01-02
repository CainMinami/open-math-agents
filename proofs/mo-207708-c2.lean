import OMAStatements.S_mo_207708_c2
import Mathlib

namespace SymmDiffGroup
open OMA.S_mo_207708_c2 MonoidAlgebra

variable {G : Type} [Group G] [DecidableEq G]

private lemma mem_tr (x z : G) (B : Finset G) : z ∈ B.image (x * ·) ↔ x⁻¹ * z ∈ B := by
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩; simpa using hb
  · intro h; exact ⟨_, h, by simp⟩

private lemma iff_mem (x y : G) (B : Finset G) :
    IsSymmDiff x y B ↔ ∀ z, z ∈ B ↔ (x⁻¹ * z ∈ B ∧ y⁻¹ * z ∉ B ∨ y⁻¹ * z ∈ B ∧ x⁻¹ * z ∉ B) := by
  rw [IsSymmDiff, Finset.ext_iff]
  simp only [Finset.mem_symmDiff, mem_tr]

private lemma coeff_eq (x y z : G) (b : MonoidAlgebra (ZMod 2) G) :
    ((1 + single x 1 + single y 1) * b).coeff z = b.coeff z + b.coeff (x⁻¹ * z) + b.coeff (y⁻¹ * z) := by
  simp [add_mul, coeff_add, coeff_single_mul_apply]

private lemma zm (a b c : ZMod 2) : a + b + c = 0 ↔ (a ≠ 0 ↔ (b ≠ 0 ∧ ¬ c ≠ 0 ∨ c ≠ 0 ∧ ¬ b ≠ 0)) := by
  revert a b c; decide

private lemma zero_iff (x y : G) (b : MonoidAlgebra (ZMod 2) G) :
    (1 + single x 1 + single y 1) * b = 0 ↔ IsSymmDiff x y b.coeff.support := by
  rw [iff_mem, ← coeff_inj, Finsupp.ext_iff]
  refine forall_congr' fun z => ?_
  rw [coeff_eq]
  simpa only [Finsupp.mem_support_iff, coeff_zero, Finsupp.zero_apply] using zm _ _ _

private lemma equivalence (x y : G) : (∃ B : Finset G, B.Nonempty ∧ IsSymmDiff x y B) ↔
    ∃ b : MonoidAlgebra (ZMod 2) G, b ≠ 0 ∧ (1 + single x 1 + single y 1) * b = 0 := by
  constructor
  · rintro ⟨B, ⟨g, hg⟩, hB⟩
    let b : MonoidAlgebra (ZMod 2) G := ofCoeff (Finsupp.indicator B fun _ _ => 1)
    have hs : b.coeff.support = B := by
      ext z; simp [b, Finsupp.indicator_apply]
    refine ⟨b, ?_, (zero_iff x y b).2 (hs.symm ▸ hB)⟩
    intro h0
    rw [← hs, h0] at hg
    simp at hg
  · rintro ⟨b, h0, hb⟩
    refine ⟨b.coeff.support, ?_, (zero_iff x y b).1 hb⟩
    rw [Finsupp.support_nonempty_iff]
    exact fun h => h0 (coeff_injective h)

private lemma even_card (x y : G) (B : Finset G) (h : IsSymmDiff x y B) : Even B.card := by
  have hx : (B.image (x * ·)).card = B.card := Finset.card_image_of_injective _ (mul_right_injective x)
  have hy : (B.image (y * ·)).card = B.card := Finset.card_image_of_injective _ (mul_right_injective y)
  have h1 := Finset.card_sdiff_add_card_inter (B.image (x * ·)) (B.image (y * ·))
  have h2 := Finset.card_sdiff_add_card_inter (B.image (y * ·)) (B.image (x * ·))
  have h3 : B.card = (B.image (x * ·) \ B.image (y * ·)).card + (B.image (y * ·) \ B.image (x * ·)).card := by
    conv_lhs => rw [h]
    exact Finset.card_union_of_disjoint disjoint_sdiff_sdiff
  rw [Finset.inter_comm] at h2
  exact ⟨(B.image (x * ·) \ B.image (y * ·)).card, by omega⟩

private lemma unique_prod (hG : UniqueProds G) (x y : G) (B : Finset G) (h : IsSymmDiff x y B) : B = ∅ := by
  rw [iff_mem] at h
  by_contra hne
  obtain ⟨g, hg⟩ := Finset.nonempty_iff_ne_empty.2 hne
  have hxy : x ≠ y := by
    rintro rfl
    have := (h g).1 hg
    tauto
  have hx : x ≠ 1 := by
    rintro rfl
    have := h (y * g)
    simp only [inv_one, one_mul, inv_mul_cancel_left] at this
    tauto
  have hy : y ≠ 1 := by
    rintro rfl
    have := h (x * g)
    simp only [inv_one, one_mul, inv_mul_cancel_left] at this
    tauto
  obtain ⟨a, ha, b, hb, hu⟩ := hG.uniqueMul_of_nonempty (A := {1, x, y}) (B := B) (by simp) ⟨g, hg⟩
  have k : ∀ c ∈ ({1, x, y} : Finset G), c⁻¹ * (a * b) ∈ B → c = a := fun c hc hm => (hu hc hm (by simp)).1
  have ka : a⁻¹ * (a * b) ∈ B := by simpa using hb
  have k1 := k 1 (by simp)
  have kx := k x (by simp)
  have ky := k y (by simp)
  have hz := h (a * b)
  rw [inv_one, one_mul] at k1
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · rw [inv_one, one_mul] at ka
    have n1 := fun h => hx (kx h)
    have n2 := fun h => hy (ky h)
    tauto
  · have n1 := fun h => hx (k1 h).symm
    have n2 := fun h => hxy (ky h).symm
    tauto
  · have n1 := fun h => hy (k1 h).symm
    have n2 := fun h => hxy (kx h)
    tauto

private lemma ordered (hG : ∃ _ : LinearOrder G, ∀ a b c : G, a ≤ b → c * a ≤ c * b) : UniqueProds G := by
  obtain ⟨_, h⟩ := hG
  have : MulLeftMono G := ⟨fun c a b hab => h a b c hab⟩
  have : MulLeftStrictMono G := ⟨fun c a b hab => lt_of_le_of_ne (h a b c hab.le) fun e => hab.ne (mul_left_cancel e)⟩
  infer_instance

private lemma order3 (g : G) (hg : orderOf g = 3) : IsSymmDiff g (g ^ 2) {1, g} := by
  have h3 : g ^ 3 = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
  have h1 : g ≠ 1 := by rintro rfl; simp at hg
  have h2 : g ^ 2 ≠ 1 := fun h => by
    have := orderOf_dvd_of_pow_eq_one h
    rw [hg] at this; omega
  have h4 : g ^ 2 ≠ g := fun h => h1 (by rw [pow_two] at h; exact mul_eq_left.1 h)
  have e1 : ({1, g} : Finset G).image (g * ·) = {g, g ^ 2} := by simp [Finset.image_insert, pow_two]
  have e2 : ({1, g} : Finset G).image (g ^ 2 * ·) = {g ^ 2, 1} := by
    simp [Finset.image_insert, ← pow_succ, h3]
  rw [IsSymmDiff, e1, e2]
  ext z
  simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · right; exact ⟨Or.inr rfl, by rintro (h | h); exacts [h1 h.symm, h2 h.symm]⟩
    · left; exact ⟨Or.inl rfl, by rintro (h | h); exacts [h4 h.symm, h1 h]⟩
  · tauto

end SymmDiffGroup

open SymmDiffGroup in
theorem OMA.solution : type_of% @OMA.S_mo_207708_c2.main := by
  intro G _ _
  exact ⟨equivalence, even_card, unique_prod, fun h => unique_prod (ordered h), order3⟩
