import OMAStatements.S_mo_451943_c2
import Mathlib

/-!
Dedekind-finite `A`: `[A]^A = {A}`, so `A` is monochromatic for every colouring. Dedekind-infinite `A`: removing one
point from `B` stays in `[A]^A` and flips the parity of the distance to the representative.
-/

namespace NonMono451943

open OMA.S_mo_451943_c2

/-- Removing one point from a set in `[A]^A` stays in `[A]^A`. -/
lemma erase_big {α : Type} {A B : Set α} (hA : DedekindInfinite A) (hB : B ∈ Big A) {b : α} (hb : b ∈ B) :
    B \ {b} ∈ Big A := by
  obtain ⟨C, hC, ⟨e⟩⟩ := hA
  obtain ⟨hBA, ⟨g⟩⟩ := hB
  have hinf : Infinite B := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    have hAf : A.Finite := Set.finite_coe_iff.mp (Finite.of_equiv B g)
    have h1 : C.ncard = A.ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_congr e
    exact absurd h1 (Set.ncard_lt_ncard hC hAf).ne
  refine ⟨Set.sdiff_subset.trans hBA, ?_⟩
  have h2 : Cardinal.mk (B \ {b} : Set α) = Cardinal.mk B := by
    have hi : B.Infinite := Set.infinite_coe_iff.mp hinf
    have hi' : (B \ {b}).Infinite := hi.sdiff (Set.finite_singleton b)
    have h3 : Cardinal.mk (insert b (B \ {b}) : Set α) = Cardinal.mk (B \ {b} : Set α) + 1 :=
      Cardinal.mk_insert (by simp)
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hb] at h3
    rw [h3, Cardinal.add_one_eq (Cardinal.infinite_iff.mp (Set.infinite_coe_iff.mpr hi'))]
  obtain ⟨k⟩ := Cardinal.eq.mp h2
  exact ⟨k.trans g⟩

/-- Removing one point changes the parity of the distance to a fixed set. -/
lemma parity_flip {α : Type} {B R : Set α} {b : α} (hb : b ∈ B) (hf : (symmDiff B R).Finite) :
    (Even (symmDiff (B \ {b}) R).ncard ↔ ¬ Even (symmDiff B R).ncard) := by
  by_cases hR : b ∈ R
  · have h : symmDiff (B \ {b}) R = insert b (symmDiff B R) := by
      ext x
      by_cases hx : x = b
      · subst hx; simp [Set.mem_symmDiff, hb, hR]
      · simp [Set.mem_symmDiff, hx]
    have hn : b ∉ symmDiff B R := by simp [Set.mem_symmDiff, hb, hR]
    rw [h, Set.ncard_insert_of_notMem hn hf, Nat.even_add_one]
  · have h : symmDiff B R = insert b (symmDiff (B \ {b}) R) := by
      ext x
      by_cases hx : x = b
      · subst hx; simp [Set.mem_symmDiff, hb, hR]
      · simp [Set.mem_symmDiff, hx]
    have hn : b ∉ symmDiff (B \ {b}) R := by simp [Set.mem_symmDiff, hR]
    have hf' : (symmDiff (B \ {b}) R).Finite := hf.subset (by rw [h]; exact Set.subset_insert _ _)
    rw [h, Set.ncard_insert_of_notMem hn hf', Nat.even_add_one, not_not]

lemma parity_witness {α : Type} (A : Set α) (r : Set α → Set α) (hA : DedekindInfinite A)
    (h1 : ∀ B, (symmDiff B (r B)).Finite) (h2 : ∀ B C, (symmDiff B C).Finite → r B = r C) :
    Witness A (parityColouring A r) := by
  refine ⟨fun B hB => hB.1, fun B hB hM => ?_⟩
  have hne : B.Nonempty := by
    obtain ⟨C, hC, _⟩ := hA
    obtain ⟨a, ha, _⟩ := Set.exists_of_ssubset hC
    obtain ⟨-, ⟨g⟩⟩ := hB
    exact ⟨_, (g.symm ⟨a, ha⟩).2⟩
  obtain ⟨b, hb⟩ := hne
  have hB' := erase_big hA hB hb
  have hr : r (B \ {b}) = r B := by
    apply h2
    refine (Set.finite_singleton b).subset ?_
    intro x hx
    rw [Set.mem_symmDiff] at hx
    rcases hx with ⟨hx, hx'⟩ | ⟨hx, hx'⟩
    · exact absurd hx.1 hx'
    · by_contra hxb
      exact hx' ⟨hx, hxb⟩
  have hflip := parity_flip (R := r B) hb (h1 B)
  have hsub : B \ {b} ⊆ B := Set.sdiff_subset
  rcases hM with hM | hM
  · by_cases he : Even (symmDiff B (r B)).ncard
    · have : B ∈ 𝒫 B ∩ parityColouring A r := ⟨Set.Subset.refl B, hB, he⟩
      rw [hM] at this; exact this
    · have : B \ {b} ∈ 𝒫 B ∩ parityColouring A r := ⟨hsub, hB', by rw [hr]; exact hflip.mpr he⟩
      rw [hM] at this; exact this
  · have hb1 := (hM ⟨Set.Subset.refl B, hB⟩).2
    have hb2 := (hM ⟨hsub, hB'⟩).2
    rw [hr] at hb2
    exact hflip.mp hb2 hb1

/-- A choice of representatives modulo finite symmetric difference. -/
lemma exists_repr (α : Type) : ∃ r : Set α → Set α,
    (∀ B, (symmDiff B (r B)).Finite) ∧ (∀ B C, (symmDiff B C).Finite → r B = r C) := by
  let s : Setoid (Set α) :=
    { r := fun B C => (symmDiff B C).Finite
      iseqv := ⟨fun B => by simp, fun {B C} h => by rwa [symmDiff_comm], fun {B C D} h h' =>
        (h.union h').subset (symmDiff_triangle B C D)⟩ }
  refine ⟨fun B => (Quotient.mk s B).out, fun B => ?_, fun B C h => ?_⟩
  · have : s.r (Quotient.mk s B).out B := Quotient.exact (Quotient.out_eq (Quotient.mk s B))
    change (symmDiff (Quotient.mk s B).out B).Finite at this
    rwa [symmDiff_comm]
  · have : Quotient.mk s B = Quotient.mk s C := Quotient.sound h
    simp only [this]

/-- If `A` is its only equipotent subset, then `A` is monochromatic for every colouring. -/
lemma dedekind_of_witness {α : Type} (A : Set α) (S : Set (Set α)) (h : Witness A S) : DedekindInfinite A := by
  by_contra hA
  have huniq : ∀ B ∈ Big A, B = A := by
    intro B hB
    by_contra hne
    exact hA ⟨B, hB.1.ssubset_of_ne hne, hB.2⟩
  have hAA : A ∈ Big A := ⟨subset_rfl, ⟨Equiv.refl _⟩⟩
  apply h.2 A hAA
  by_cases hS : A ∈ S
  · right
    rintro B ⟨-, hB⟩
    rwa [huniq B hB]
  · left
    ext B
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hB
    rw [huniq B (h.1 hB)] at hB
    exact hS hB

end NonMono451943

open NonMono451943 in
theorem OMA.solution : type_of% @OMA.S_mo_451943_c2.main := by
  refine ⟨fun α A => ⟨fun ⟨S, hS⟩ => dedekind_of_witness A S hS, fun hA => ?_⟩,
    fun α A r hA h1 h2 => parity_witness A r hA h1 h2⟩
  obtain ⟨r, h1, h2⟩ := exists_repr α
  exact ⟨_, parity_witness A r hA h1 h2⟩
