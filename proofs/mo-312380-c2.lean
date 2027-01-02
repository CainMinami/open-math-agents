import OMAStatements.S_mo_312380_c2
import Mathlib

namespace W3hPlane
open OMA.S_mo_312380_c2 Finset

variable {n k : ℕ} {S : Finset (Finset (Fin n))}

lemma uniq (h : IsSystem n k S) {A B : Finset (Fin n)} (hA : A ∈ S) (hB : B ∈ S) {x y : Fin n}
    (hxy : x ≠ y) (h1 : x ∈ A) (h2 : y ∈ A) (h3 : x ∈ B) (h4 : y ∈ B) : A = B := by
  by_contra hne
  exact hxy (card_le_one.mp (h.2.2 A hA B hB hne) x (mem_inter.mpr ⟨h1, h3⟩) y
    (mem_inter.mpr ⟨h2, h4⟩))

lemma points (h : IsSystem n k S) :
    (uncovered S).card + n * (k * (k - 1)) = n * (n - 1) := by
  have hU : uncovered S = (univ : Finset (Fin n)).offDiag \ S.biUnion offDiag := by
    ext ⟨x, y⟩
    simp only [uncovered, mem_filter, mem_univ, true_and, mem_sdiff, mem_offDiag, mem_biUnion,
      not_exists, not_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun A hA hx hy => absurd hy (h2 A hA hx)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun A hA hx hy => h2 A hA hx hy h1⟩
  have hc : (S.biUnion offDiag).card = n * (k * (k - 1)) := by
    rw [card_biUnion]
    · rw [sum_congr rfl (g := fun _ => k * (k - 1)), sum_const, h.1, smul_eq_mul]
      intro A hA
      rw [offDiag_card, h.2.1 A hA, Nat.mul_sub_one]
    · intro A hA B hB hne
      rw [Function.onFun, disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      rw [mem_offDiag] at h1 h2
      exact hne (uniq h hA hB h1.2.2 h1.1 h1.2.1 h2.1 h2.2.1)
  have hsub : S.biUnion offDiag ⊆ (univ : Finset (Fin n)).offDiag := by
    intro p hp
    obtain ⟨A, -, hA⟩ := mem_biUnion.mp hp
    rw [mem_offDiag] at hA ⊢
    exact ⟨mem_univ _, mem_univ _, hA.2.2⟩
  rw [hU, ← hc, card_sdiff_add_card_eq_card hsub, offDiag_card, card_univ, Fintype.card_fin,
    Nat.mul_sub_one]

/-- The number of members through a point. -/
def deg (S : Finset (Finset (Fin n))) (x : Fin n) : ℕ := (S.filter fun A => x ∈ A).card

lemma sum_deg (h : IsSystem n k S) : ∑ x, deg S x = n * k := by
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (univ : Finset (Fin n))) (t := S) (fun x A => x ∈ A)
  unfold deg
  simp only [bipartiteAbove, bipartiteBelow] at this
  rw [this, sum_congr rfl (g := fun _ => k), sum_const, h.1, smul_eq_mul]
  intro A hA
  rw [← h.2.1 A hA]
  congr 1
  ext; simp

lemma lines (h : IsSystem n k S) :
    (parallel S).card + ∑ x, (deg S x * deg S x - deg S x) = n * (n - 1) := by
  have e1 : ∑ x, (deg S x * deg S x - deg S x) = ∑ p ∈ S.offDiag, (p.1 ∩ p.2).card := by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := (univ : Finset (Fin n))) (t := S.offDiag) (fun x p => x ∈ p.1 ∩ p.2)
    simp only [bipartiteAbove, bipartiteBelow] at this
    rw [sum_congr rfl (fun p _ => by congr 1; ext; simp :
      ∀ p ∈ S.offDiag, (p.1 ∩ p.2).card = (univ.filter fun x => x ∈ p.1 ∩ p.2).card), ← this]
    refine sum_congr rfl fun x _ => ?_
    unfold deg
    rw [← offDiag_card]
    congr 1
    ext ⟨A, B⟩
    simp only [mem_offDiag, mem_filter, mem_inter]
    tauto
  have e2 : (parallel S).card = ∑ p ∈ S.offDiag, if p.1 ∩ p.2 = ∅ then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext ⟨A, B⟩
    simp only [parallel, mem_offDiag, mem_filter, mem_product]
    tauto
  rw [e1, e2, ← sum_add_distrib, sum_congr rfl (g := fun _ => 1), sum_const, offDiag_card, h.1,
    Nat.mul_sub_one, smul_eq_mul, mul_one]
  rintro ⟨A, B⟩ hp
  rw [mem_offDiag] at hp
  have h1 := h.2.2 A hp.1 B hp.2.1 hp.2.2
  simp only
  split_ifs with h0
  · rw [h0, card_empty]
  · have := card_pos.mpr (nonempty_iff_ne_empty.mpr h0)
    omega

lemma cauchy (h : IsSystem n k S) (hn : 0 < n) :
    n * (k * (k - 1)) ≤ ∑ x, (deg S x * deg S x - deg S x) := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := deg S)
  rw [sum_deg h, card_univ, Fintype.card_fin] at h1
  have h2 : ∑ x, (deg S x * deg S x - deg S x) + n * k = ∑ x, deg S x ^ 2 := by
    rw [← sum_deg h, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [sq, Nat.sub_add_cancel (Nat.le_mul_self _)]
  have h3 : n * k ^ 2 ≤ ∑ x, deg S x ^ 2 := by
    refine Nat.le_of_mul_le_mul_left ?_ hn
    calc n * (n * k ^ 2) = (n * k) ^ 2 := by ring
      _ ≤ _ := h1
  have h4 : n * (k * (k - 1)) + n * k = n * k ^ 2 := by
    rw [← mul_add]
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]; ring
  omega

end W3hPlane

open OMA.S_mo_312380_c2 W3hPlane Finset in
theorem OMA.solution : type_of% @OMA.S_mo_312380_c2.main := by
  intro n k S hn h
  have h1 := points h
  have h2 := lines h
  have h3 := cauchy h hn
  have hb : k * (k - 1) ≤ n - 1 :=
    Nat.le_of_mul_le_mul_left (by omega : n * (k * (k - 1)) ≤ n * (n - 1)) hn
  have hU : (uncovered S).card = n * (n - 1 - k * (k - 1)) := by
    rw [Nat.mul_sub]; omega
  have hP : (parallel S).card ≤ n * (n - 1 - k * (k - 1)) := by
    rw [Nat.mul_sub]; omega
  refine ⟨hb, hU, hP, fun he => ?_⟩
  rw [he, Nat.sub_self, mul_zero] at hU hP
  constructor
  · intro x y hxy
    have h4 : (x, y) ∉ uncovered S := by rw [card_eq_zero.mp hU]; exact notMem_empty _
    simp only [uncovered, mem_filter, mem_univ, true_and, not_and, not_forall, not_not] at h4
    obtain ⟨A, hA, hx, hy⟩ := h4 hxy
    exact ⟨A, ⟨hA, hx, hy⟩, fun B hB => uniq h hB.1 hA hxy hB.2.1 hB.2.2 hx hy⟩
  · intro A hA B hB hne
    have h4 : (A, B) ∉ parallel S := by
      rw [card_eq_zero.mp (Nat.le_zero.mp hP)]; exact notMem_empty _
    have h5 : (A ∩ B).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro h0
      exact h4 (mem_filter.mpr ⟨mem_product.mpr ⟨hA, hB⟩, hne, h0⟩)
    obtain ⟨x, hx⟩ := h5
    exact ⟨x, mem_inter.mp hx, fun y hy =>
      card_le_one.mp (h.2.2 A hA B hB hne) y (mem_inter.mpr hy) x hx⟩
