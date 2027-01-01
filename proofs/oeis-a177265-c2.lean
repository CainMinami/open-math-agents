import OMAStatements.S_oeis_a177265_c2
import Mathlib

/-
Proof of the completing edition oeis-a177265-c2. Part (2) is the parent's proof (from the upstream
default branch), copied with credit into the namespace Parent below as rec_a. Part (1) is new: a
permutation has one string of fixed points exactly when its fixed set is an interval [i, j]
(good_iff); the permutations with a given fixed set S are the derangements of the complement
(card_fiber); summing numDerangements (n - (j + 1 - i)) over i ≤ j gives the sum over i < n of
the sums of d(m) for i ≤ m < n (sum_pairs), and that sum satisfies the parent's recurrence (G_succ).
-/

namespace OMA.P_oeis_a177265_c2.Parent

open OMA.S_oeis_a177265_c2 in
theorem rec_a : ∀ n : ℕ, 5 ≤ n →
      a n - ((n : ℤ) - 1) * a (n - 1) - ((n : ℤ) - 1) * a (n - 2) + ((n : ℤ) - 1) * a (n - 3) +
        ((n : ℤ) - 2) * a (n - 4) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  simp [OMA.S_oeis_a177265_c2.a, numDerangements_add_two]
  ring

end OMA.P_oeis_a177265_c2.Parent

namespace OMA.P_oeis_a177265_c2
open Finset OMA.S_oeis_a177265_c2 Equiv

variable {n : ℕ}

/-- The fixed points of a permutation. -/
def Fix (σ : Perm (Fin n)) : Finset (Fin n) := univ.filter (fun i => σ i = i)

lemma card_fiber (S : Finset (Fin n)) :
    #(univ.filter (fun σ : Perm (Fin n) => Fix σ = S)) = numDerangements (n - #S) := by
  have e := derangements.subtypeEquiv (fun a : Fin n => a ∉ S)
  have h1 : Fintype.card (derangements {a : Fin n // a ∉ S}) =
      #(univ.filter (fun σ : Perm (Fin n) => Fix σ = S)) := by
    rw [Fintype.card_congr e, Fintype.card_subtype]
    congr 1
    refine filter_congr fun σ _ => ?_
    simp only [not_not, Function.mem_fixedPoints, Function.IsFixedPt, Fix, Finset.ext_iff,
      mem_filter, mem_univ, true_and]
    exact ⟨fun h a => (h a).symm, fun h a => (h a).symm⟩
  rw [← h1, card_derangements_eq_numDerangements, Fintype.card_subtype_compl, Fintype.card_fin,
    Fintype.card_coe]

/-- The pairs `i ≤ j`. -/
def Pairs (n : ℕ) : Finset (Fin n × Fin n) := univ.filter (fun p => p.1 ≤ p.2)

/-- The intervals [i, j] with `i ≤ j`. -/
def C (n : ℕ) : Finset (Finset (Fin n)) := (Pairs n).image (fun p => Icc p.1 p.2)

lemma good_iff (σ : Perm (Fin n)) : ((∃ i, σ i = i) ∧
    ∀ i j k : Fin n, i ≤ j → j ≤ k → σ i = i → σ k = k → σ j = j) ↔ Fix σ ∈ C n := by
  simp only [C, Pairs, mem_image, mem_filter, mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨⟨i0, h0⟩, hc⟩
    have hne : (Fix σ).Nonempty := ⟨i0, by simp [Fix, h0]⟩
    have hlo : σ ((Fix σ).min' hne) = (Fix σ).min' hne := by
      have := (Fix σ).min'_mem hne; simpa [Fix] using this
    have hhi : σ ((Fix σ).max' hne) = (Fix σ).max' hne := by
      have := (Fix σ).max'_mem hne; simpa [Fix] using this
    refine ⟨(Fix σ).min' hne, (Fix σ).max' hne, (Fix σ).min'_le _ ((Fix σ).max'_mem hne), ?_⟩
    ext x
    simp only [mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      have := hc _ x _ h1 h2 hlo hhi
      simp [Fix, this]
    · intro hx
      exact ⟨(Fix σ).min'_le x hx, (Fix σ).le_max' x hx⟩
  · rintro ⟨i, j, hij, he⟩
    have mem : ∀ x, σ x = x ↔ i ≤ x ∧ x ≤ j := by
      intro x
      have := congrArg (x ∈ ·) he
      simp only [mem_Icc, Fix, mem_filter, mem_univ, true_and, eq_iff_iff] at this
      exact this.symm
    refine ⟨⟨i, (mem i).2 ⟨le_rfl, hij⟩⟩, fun a b c hab hbc ha hc => ?_⟩
    have h1 := (mem a).1 ha
    have h2 := (mem c).1 hc
    exact (mem b).2 ⟨h1.1.trans hab, hbc.trans h2.2⟩

lemma count_eq_sum (n : ℕ) :
    count n = ∑ p ∈ Pairs n, numDerangements (n - (p.2 + 1 - p.1 : ℕ)) := by
  rw [count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [good_iff]
  rw [card_eq_sum_card_fiberwise (f := Fix) (t := C n) (fun σ hσ => by
    simpa using hσ)]
  rw [C, sum_image]
  · refine sum_congr rfl fun p hp => ?_
    rw [filter_filter]
    have : (univ.filter fun σ : Perm (Fin n) => Fix σ ∈ (Pairs n).image (fun p => Icc p.1 p.2) ∧
        Fix σ = Icc p.1 p.2) = univ.filter (fun σ => Fix σ = Icc p.1 p.2) := by
      refine filter_congr fun σ _ => ⟨fun h => h.2, fun h => ⟨by rw [h]; exact mem_image_of_mem _ hp, h⟩⟩
    rw [this, card_fiber, Fin.card_Icc]
  · intro p hp q hq h
    simp only [Pairs, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
    have h' : Icc p.1 p.2 = Icc q.1 q.2 := h
    have a1 : p.1 ∈ Icc q.1 q.2 := h' ▸ mem_Icc.2 ⟨le_rfl, hp⟩
    have a2 : q.1 ∈ Icc p.1 p.2 := h'.symm ▸ mem_Icc.2 ⟨le_rfl, hq⟩
    have a3 : p.2 ∈ Icc q.1 q.2 := h' ▸ mem_Icc.2 ⟨hp, le_rfl⟩
    have a4 : q.2 ∈ Icc p.1 p.2 := h'.symm ▸ mem_Icc.2 ⟨hq, le_rfl⟩
    rw [mem_Icc] at a1 a2 a3 a4
    exact Prod.ext (le_antisymm a2.1 a1.1) (le_antisymm a3.2 a4.2)

/-- The sum over `i < n` of the derangement numbers `d m`, `i ≤ m < n`. -/
def G (n : ℕ) : ℕ := ∑ i ∈ range n, ∑ m ∈ Ico i n, numDerangements m

lemma sum_pairs (n : ℕ) :
    ∑ p ∈ Pairs n, numDerangements (n - (p.2 + 1 - p.1 : ℕ)) = G n := by
  rw [Pairs, sum_filter, Fintype.sum_prod_type]
  have key : (∑ i : Fin n, ∑ j : Fin n, if i ≤ j then numDerangements (n - (j + 1 - i : ℕ)) else 0)
      = ∑ i ∈ range n, ∑ j ∈ range n,
          if i ≤ j then numDerangements (n - (j + 1 - i)) else 0 := by
    simp only [Finset.sum_range, Fin.le_iff_val_le_val]
  rw [key, G]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [← sum_filter]
  have hf : (range n).filter (fun j => i ≤ j) = Ico i n := by
    ext j; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [hf]
  have hr := Finset.sum_Ico_reflect numDerangements i (show n ≤ n - 1 + i + 1 by omega)
  rw [show n - 1 + i + 1 - n = i by omega, show n - 1 + i + 1 - i = n by omega] at hr
  rw [← hr]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_Ico] at hj
  congr 1; omega

lemma G_succ (n : ℕ) : G (n + 1) = G n + (n + 1) * numDerangements n := by
  rw [G, G]
  have h : ∀ i ∈ range (n + 1), ∑ m ∈ Ico i (n + 1), numDerangements m =
      ∑ m ∈ Ico i n, numDerangements m + numDerangements n := by
    intro i hi
    rw [mem_range] at hi
    exact sum_Ico_succ_top (by omega) _
  rw [sum_congr rfl h, sum_add_distrib, sum_range_succ, Ico_self, sum_empty, add_zero, sum_const,
    card_range, smul_eq_mul]

lemma G_eq_a : ∀ n : ℕ, (G n : ℤ) = a n
  | 0 => by simp [G, a]
  | 1 => by simp [G, a]
  | n + 2 => by
    rw [G_succ, a, ← G_eq_a (n + 1)]
    push_cast; ring

theorem count_eq_a (n : ℕ) : (count n : ℤ) = a n := by
  rw [count_eq_sum, sum_pairs, G_eq_a]

end OMA.P_oeis_a177265_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a177265_c2.main :=
  ⟨OMA.P_oeis_a177265_c2.count_eq_a, OMA.P_oeis_a177265_c2.Parent.rec_a⟩
