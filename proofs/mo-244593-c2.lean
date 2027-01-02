import OMAStatements.S_mo_244593_c2
import Mathlib

namespace P244593
open OMA.S_mo_244593_c2 Finset

def H (A : Finset Cell) : Finset Cell := {c ∈ A | (c.1 + 1, c.2) ∈ A}
def V (A : Finset Cell) : Finset Cell := {c ∈ A | (c.1, c.2 + 1) ∈ A}
/-- horizontal edges that are not the top edge of a square -/
def K (A : Finset Cell) : Finset Cell := {c ∈ H A | ¬ ((c.1, c.2 - 1) ∈ A ∧ (c.1 + 1, c.2 - 1) ∈ A)}

lemma shift_card (A B : Finset Cell) (v : Cell) (h : ∀ c, c ∈ A ↔ c + v ∈ B) : #A = #B := by
  refine card_bij (fun c _ => c + v) (fun c hc => (h c).1 hc) (fun c _ d _ h => add_right_cancel h) fun d hd => ?_
  exact ⟨d - v, (h _).2 (by simpa using hd), by simp⟩

lemma K_card (A : Finset Cell) : #(K A) + squares A = #(H A) := by
  have h1 : squares A = #{c ∈ H A | (c.1, c.2 - 1) ∈ A ∧ (c.1 + 1, c.2 - 1) ∈ A} := by
    refine shift_card _ _ (0, 1) ?_
    rintro ⟨x, y⟩
    simp only [H, mem_filter, Prod.mk_add_mk, add_zero, add_sub_cancel_right]
    tauto
  rw [h1, K, add_comm]
  exact card_filter_add_card_filter_not _

lemma per (A : Finset Cell) : perimeter A + 2 * #(H A) + 2 * #(V A) = 4 * #A := by
  have hl : #(H A) = #{c ∈ A | (c.1 - 1, c.2) ∈ A} := by
    refine shift_card _ _ (1, 0) ?_
    rintro ⟨x, y⟩
    simp only [H, mem_filter, Prod.mk_add_mk, add_zero, add_sub_cancel_right]
    tauto
  have hd : #(V A) = #{c ∈ A | (c.1, c.2 - 1) ∈ A} := by
    refine shift_card _ _ (0, 1) ?_
    rintro ⟨x, y⟩
    simp only [V, mem_filter, Prod.mk_add_mk, add_zero, add_sub_cancel_right]
    tauto
  have key : ∀ c : Cell, #{d ∈ nbrs c | d ∉ A} + ((if (c.1 + 1, c.2) ∈ A then 1 else 0) +
      (if (c.1 - 1, c.2) ∈ A then 1 else 0) + (if (c.1, c.2 + 1) ∈ A then 1 else 0) +
      (if (c.1, c.2 - 1) ∈ A then 1 else 0)) = 4 := by
    rintro ⟨x, y⟩
    rw [card_filter, nbrs, sum_insert (by simp; omega), sum_insert (by simp), sum_insert (by simp; omega),
      sum_singleton]
    simp only
    split_ifs <;> simp_all
  have h := sum_congr (rfl : A = A) fun c _ => key c
  simp only [sum_add_distrib, ← card_filter, sum_const, smul_eq_mul] at h
  rw [← hl, ← hd] at h
  change perimeter A + (#(H A) + #(H A) + #(V A) + #(V A)) = _ at h
  omega

/-- the lattice graph on `A` without the top edges of squares -/
def G (A : Finset Cell) : SimpleGraph (A : Set Cell) := SimpleGraph.fromRel fun c d =>
  (c.1 ∈ V A ∧ d.1 = (c.1.1, c.1.2 + 1)) ∨ (c.1 ∈ K A ∧ d.1 = (c.1.1 + 1, c.1.2))

lemma up (A : Finset Cell) (x y : ℤ) (h : (x, y) ∈ A) (h' : (x, y + 1) ∈ A) :
    (G A).Reachable ⟨(x, y), h⟩ ⟨(x, y + 1), h'⟩ := by
  apply SimpleGraph.Adj.reachable
  rw [G, SimpleGraph.fromRel_adj]
  refine ⟨fun h => by simp at h, Or.inl (Or.inl ⟨?_, rfl⟩)⟩
  simp [V, h, h']

lemma right (A : Finset Cell) : ∀ (N : ℕ) (x y : ℤ), #{c ∈ A | c.2 < y} ≤ N →
    ∀ (h : (x, y) ∈ A) (h' : (x + 1, y) ∈ A), (G A).Reachable ⟨(x, y), h⟩ ⟨(x + 1, y), h'⟩ := by
  intro N
  induction N with
  | zero =>
    intro x y hN h h'
    have hno : ∀ c ∈ A, ¬ c.2 < y := by simpa [filter_eq_empty_iff] using hN
    apply SimpleGraph.Adj.reachable
    rw [G, SimpleGraph.fromRel_adj]
    refine ⟨fun h => by simp at h, Or.inl (Or.inr ⟨?_, rfl⟩)⟩
    simp only [K, H, mem_filter]
    exact ⟨⟨h, h'⟩, fun hh => hno _ hh.1 (by simp)⟩
  | succ N ih =>
    intro x y hN h h'
    by_cases hb : (x, y - 1) ∈ A ∧ (x + 1, y - 1) ∈ A
    · have hlt : #{c ∈ A | c.2 < y - 1} < #{c ∈ A | c.2 < y} := by
        refine card_lt_card ⟨fun c hc => ?_, fun hs => ?_⟩
        · simp only [mem_filter] at hc ⊢; exact ⟨hc.1, by omega⟩
        · have := hs (mem_filter.2 ⟨hb.1, by simp⟩ : (x, y - 1) ∈ _)
          simp at this
      have r := ih x (y - 1) (by omega) hb.1 hb.2
      have u1 := up A x (y - 1) hb.1 (by simpa using h)
      have u2 := up A (x + 1) (y - 1) hb.2 (by simpa using h')
      have r' := (u1.symm.trans r).trans u2
      simpa using r'
    · apply SimpleGraph.Adj.reachable
      rw [G, SimpleGraph.fromRel_adj]
      refine ⟨fun h => by simp at h, Or.inl (Or.inr ⟨?_, rfl⟩)⟩
      simp only [K, H, mem_filter]
      exact ⟨⟨h, h'⟩, hb⟩

lemma conn (A : Finset Cell) (hA : IsPolyomino A) : (G A).Connected := by
  have hne := hA.nonempty
  have step : ∀ c d : (A : Set Cell), d.1 ∈ nbrs c.1 → (G A).Reachable c d := by
    rintro ⟨⟨x, y⟩, hc⟩ ⟨⟨x', y'⟩, hd⟩ h
    simp only [nbrs, mem_insert, mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact right A _ x _ le_rfl hc hd
    · have := (right A _ (x - 1) _ le_rfl hd (by simpa using hc)).symm
      simpa using this
    · exact up A _ y hc hd
    · have := (up A _ (y - 1) hd (by simpa using hc)).symm
      simpa using this
  have adj : ∀ c d : (A : Set Cell), (grid.induce (A : Set Cell)).Adj c d → (G A).Reachable c d := by
    intro c d h
    simp only [SimpleGraph.comap_adj, grid, SimpleGraph.fromRel_adj] at h
    rcases h.2 with h | h
    · exact step c d h
    · exact (step d c h).symm
  refine SimpleGraph.Connected.mk fun c d => ?_
  obtain ⟨p⟩ := hA.preconnected c d
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons h _ ih => exact (adj _ _ h).trans ih

lemma edges (A : Finset Cell) : Nat.card (G A).edgeSet ≤ #(V A) + #(K A) := by
  classical
  let f : Cell → Cell → Sym2 Cell := fun c v => s(c, c + v)
  let T : Finset (Sym2 Cell) := (V A).image (fun c => f c (0, 1)) ∪ (K A).image fun c => f c (1, 0)
  have hT : #T ≤ #(V A) + #(K A) := (card_union_le _ _).trans (add_le_add card_image_le card_image_le)
  refine le_trans ?_ hT
  have hinj : Function.Injective (Sym2.map (Subtype.val : ↥(A : Set Cell) → Cell)) :=
    Sym2.map.injective (f := (Subtype.val : ↥(A : Set Cell) → Cell)) Subtype.val_injective
  rw [Nat.card_coe_set_eq, ← Set.ncard_image_of_injective _ hinj, ← Set.ncard_coe_finset T]
  refine Set.ncard_le_ncard ?_ T.finite_toSet
  rintro _ ⟨e, he, rfl⟩
  induction e using Sym2.ind with
  | _ c d =>
    have key : ∀ c d : (A : Set Cell), ((c.1 ∈ V A ∧ d.1 = (c.1.1, c.1.2 + 1)) ∨
        (c.1 ∈ K A ∧ d.1 = (c.1.1 + 1, c.1.2))) → s(c.1, d.1) ∈ T := by
      rintro c d (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine mem_union_left _ (mem_image.2 ⟨c.1, h1, ?_⟩)
        simp only [f, h2]; congr 2; ext <;> simp
      · refine mem_union_right _ (mem_image.2 ⟨c.1, h1, ?_⟩)
        simp only [f, h2]; congr 2; ext <;> simp
    rw [SimpleGraph.mem_edgeSet, G, SimpleGraph.fromRel_adj] at he
    rw [Sym2.map_mk]
    rcases he.2 with h | h
    · exact key c d h
    · have := key d c h
      rw [Sym2.eq_swap] at this
      exact this

lemma bound (A : Finset Cell) (hA : IsPolyomino A) : 2 * squares A + perimeter A ≤ 2 * #A + 2 := by
  have h1 := (conn A hA).card_vert_le_card_edgeSet_add_one
  have h2 := edges A
  have h3 := K_card A
  have h4 := per A
  have h5 : Nat.card (A : Set Cell) = #A := by simp
  rw [h5] at h1
  omega

lemma rect (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (A : Finset Cell) (hA : A = Ico (0 : ℤ) a ×ˢ Ico (0 : ℤ) b) :
    2 * squares A + perimeter A = 2 * #A + 2 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hb
  have h4 := per A
  have hs : squares A = a * b := by
    have : squares A = #(Ico (0 : ℤ) a ×ˢ Ico (0 : ℤ) b) := by
      rw [squares]; congr 1; ext ⟨x, y⟩; simp [hA]; omega
    rw [this, card_product]; simp
  have hH : #(H A) = a * (b + 1) := by
    have : H A = Ico (0 : ℤ) a ×ˢ Ico (0 : ℤ) ((b + 1 : ℕ) : ℤ) := by
      ext ⟨x, y⟩; simp [H, hA]; omega
    rw [this, card_product]; simp
  have hV : #(V A) = (a + 1) * b := by
    have : V A = Ico (0 : ℤ) ((a + 1 : ℕ) : ℤ) ×ˢ Ico (0 : ℤ) b := by
      ext ⟨x, y⟩; simp [V, hA]; omega
    rw [this, card_product]; simp
  have hn : #A = (a + 1) * (b + 1) := by rw [hA, card_product]; simp
  rw [hH, hV, hn] at h4
  rw [hs, hn]
  nlinarith

lemma row (n : ℕ) (hn : 1 ≤ n) : (fixed n).Nonempty := by
  classical
  let A : Finset Cell := Ico (0 : ℤ) n ×ˢ {0}
  have hmem : ∀ x y : ℤ, (x, y) ∈ A ↔ (0 ≤ x ∧ x < n) ∧ y = 0 := by intro x y; simp [A, eq_comm]
  have h0 : ((0 : ℤ), (0 : ℤ)) ∈ A := (hmem _ _).2 (by omega)
  refine ⟨A, mem_filter.2 ⟨mem_powersetCard.2 ⟨?_, by simp [A]⟩, ?_, ⟨_, h0, rfl⟩, ⟨_, h0, rfl⟩⟩⟩
  · rintro ⟨x, y⟩ h
    have := (hmem _ _).1 h
    simp only [mem_product, mem_Ico]
    omega
  · have key : ∀ k : ℕ, ∀ h : ((k : ℤ), (0 : ℤ)) ∈ A,
        (grid.induce (A : Set Cell)).Reachable ⟨(0, 0), h0⟩ ⟨((k : ℤ), 0), h⟩ := by
      intro k
      induction k with
      | zero => intro h; exact SimpleGraph.Reachable.refl _
      | succ k ih =>
        intro h
        have h' := (hmem _ _).1 h
        have hk : ((k : ℤ), (0 : ℤ)) ∈ A := (hmem _ _).2 (by push_cast at h'; omega)
        refine (ih hk).trans (SimpleGraph.Adj.reachable ?_)
        simp only [SimpleGraph.comap_adj, grid, SimpleGraph.fromRel_adj]
        refine ⟨by simp, Or.inl (by simp [nbrs])⟩
    have all : ∀ c : (A : Set Cell), (grid.induce (A : Set Cell)).Reachable ⟨(0, 0), h0⟩ c := by
      rintro ⟨⟨x, y⟩, h⟩
      obtain ⟨⟨h1, h2⟩, rfl⟩ := (hmem _ _).1 h
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h1
      exact key k h
    have : Nonempty (A : Set Cell) := ⟨⟨_, h0⟩⟩
    exact SimpleGraph.Connected.mk fun c d => (all c).symm.trans (all d)

open Classical in
lemma avg (n : ℕ) (F : Finset (Finset Cell)) (hF : F ⊆ fixed n) (hne : F.Nonempty) :
    mean F squares ≤ n + 1 - mean F perimeter / 2 := by
  have hc : (0 : ℚ) < #F := by exact_mod_cast hne.card_pos
  have h : ∑ A ∈ F, (2 * (squares A : ℚ) + perimeter A) ≤ ∑ A ∈ F, (2 * (n : ℚ) + 2) := by
    refine sum_le_sum fun A hA => ?_
    have h1 := hF hA
    rw [fixed, mem_filter, mem_powersetCard] at h1
    have h2 := bound A h1.2.1
    rw [h1.1.2] at h2
    exact_mod_cast h2
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h
  have e : (n : ℚ) + 1 - mean F perimeter / 2 = ((#F : ℚ) * (n + 1) - (∑ A ∈ F, (perimeter A : ℚ)) / 2) / #F := by
    rw [mean]; field_simp
  rw [e, mean]
  gcongr
  linarith

end P244593

theorem OMA.solution : type_of% @OMA.S_mo_244593_c2.main :=
  ⟨P244593.bound, P244593.rect, fun n hn => ⟨P244593.row n hn, P244593.avg n⟩⟩
