import OMAStatements.S_arxiv_2603_08542_c2
import Mathlib

namespace P260308542

open OMA.S_arxiv_2603_08542_c2

/-- Net count of two set differences. -/
noncomputable def D (X Y : Set ℤ) : ℤ := ((X \ Y).ncard : ℤ) - ((Y \ X).ncard : ℤ)

theorem ins_left (X Y : Set ℤ) (x : ℤ) (hx : x ∉ X) (h1 : (X \ Y).Finite) (h2 : (Y \ X).Finite) :
    D (insert x X) Y = D X Y + 1 := by
  unfold D
  by_cases hy : x ∈ Y
  · have e1 : insert x X \ Y = X \ Y := by
      ext i
      simp only [Set.mem_sdiff, Set.mem_insert_iff]
      constructor
      · rintro ⟨rfl | h, h'⟩
        · exact absurd hy h'
        · exact ⟨h, h'⟩
      · rintro ⟨h, h'⟩; exact ⟨Or.inr h, h'⟩
    have e2 : Y \ insert x X = (Y \ X) \ {x} := by
      ext i
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    have hm : x ∈ Y \ X := ⟨hy, hx⟩
    have := Set.ncard_sdiff_singleton_add_one hm h2
    rw [e1, e2]
    omega
  · have e1 : insert x X \ Y = insert x (X \ Y) := by
      ext i
      simp only [Set.mem_sdiff, Set.mem_insert_iff]
      constructor
      · rintro ⟨rfl | h, h'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h'⟩
      · rintro (rfl | ⟨h, h'⟩)
        · exact ⟨Or.inl rfl, hy⟩
        · exact ⟨Or.inr h, h'⟩
    have e2 : Y \ insert x X = Y \ X := by
      ext i
      simp only [Set.mem_sdiff, Set.mem_insert_iff]
      constructor
      · rintro ⟨h, h'⟩; exact ⟨h, fun h'' => h' (Or.inr h'')⟩
      · rintro ⟨h, h'⟩
        refine ⟨h, ?_⟩
        rintro (rfl | h'')
        · exact hy h
        · exact h' h''
    have hn : x ∉ X \ Y := fun h => hx h.1
    rw [e1, e2, Set.ncard_insert_of_notMem hn h1]
    push_cast
    ring

theorem ins_right (X Y : Set ℤ) (y : ℤ) (hy : y ∉ Y) (h1 : (X \ Y).Finite) (h2 : (Y \ X).Finite) :
    D X (insert y Y) = D X Y - 1 := by
  have := ins_left Y X y hy h2 h1
  unfold D at this ⊢
  linarith

theorem step (π : ℤ → ℤ) (hπ : Function.Bijective π) (a : ℤ) :
    (((leftSet π a).Finite ∧ (rightSet π a).Finite) ↔
      ((leftSet π (a + 1)).Finite ∧ (rightSet π (a + 1)).Finite)) ∧
    ((leftSet π a).Finite → (rightSet π a).Finite →
      (L π (a + 1) : ℤ) - (R π (a + 1) : ℤ) = (L π a : ℤ) - (R π a : ℤ)) := by
  obtain ⟨c, hc⟩ := hπ.2 (a + 1)
  have hinj := hπ.1
  have key : ∀ i, i = c ↔ π i = a + 1 := fun i =>
    ⟨fun h => h ▸ hc, fun h => hinj (h.trans hc.symm)⟩
  set X : Set ℤ := {i | i ≤ a}
  set Y : Set ℤ := {i | π i ≤ a}
  have hl : leftSet π a = X \ Y := by
    ext i; simp only [leftSet, X, Y, Set.mem_sdiff, Set.mem_ofPred_eq, not_le]
  have hr : rightSet π a = Y \ X := by
    ext i; simp only [rightSet, X, Y, Set.mem_sdiff, Set.mem_ofPred_eq, not_le]; tauto
  have hl' : leftSet π (a + 1) = insert (a + 1) X \ insert c Y := by
    ext i
    simp only [leftSet, X, Y, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff, key]
    omega
  have hr' : rightSet π (a + 1) = insert c Y \ insert (a + 1) X := by
    ext i
    simp only [rightSet, X, Y, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff, key]
    omega
  have hxX : a + 1 ∉ X := by simp [X]
  have hcY : c ∉ Y := by simp [Y, hc]
  refine ⟨⟨fun ⟨f1, f2⟩ => ⟨?_, ?_⟩, fun ⟨f1, f2⟩ => ⟨?_, ?_⟩⟩, fun f1 f2 => ?_⟩
  · rw [hl']
    refine (f1.insert (a + 1)).subset ?_
    rw [hl]
    intro i hi
    simp only [Set.mem_sdiff, Set.mem_insert_iff] at hi ⊢
    tauto
  · rw [hr']
    refine (f2.insert c).subset ?_
    rw [hr]
    intro i hi
    simp only [Set.mem_sdiff, Set.mem_insert_iff] at hi ⊢
    tauto
  · rw [hl]
    refine (f1.insert c).subset ?_
    rw [hl']
    intro i hi
    simp only [X, Y, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_ofPred_eq, key] at hi ⊢
    omega
  · rw [hr]
    refine (f2.insert (a + 1)).subset ?_
    rw [hr']
    intro i hi
    simp only [X, Y, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_ofPred_eq, key] at hi ⊢
    omega
  · rw [hl] at f1
    rw [hr] at f2
    have f3 : (insert (a + 1) X \ Y).Finite := by
      refine (f1.insert (a + 1)).subset ?_
      intro i hi
      simp only [Set.mem_sdiff, Set.mem_insert_iff] at hi ⊢
      tauto
    have f4 : (Y \ insert (a + 1) X).Finite := f2.subset (fun i hi => ⟨hi.1, fun h => hi.2 (Or.inr h)⟩)
    have e1 := ins_left X Y (a + 1) hxX f1 f2
    have e2 := ins_right (insert (a + 1) X) Y c hcY f3 f4
    have : (L π (a + 1) : ℤ) - (R π (a + 1) : ℤ) = D (insert (a + 1) X) (insert c Y) := by
      simp only [L, R, D, hl', hr']
    rw [this, e2, e1]
    simp only [D, L, R, hl, hr]
    ring

end P260308542

open OMA.S_arxiv_2603_08542_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2603_08542_c2.main := by
  intro π hπ a h1 h2 b
  induction b using Int.inductionOn' (b := a) with
  | zero => exact ⟨⟨h1, h2⟩, rfl⟩
  | succ k _ ih =>
    obtain ⟨⟨f1, f2⟩, e⟩ := ih
    have s := P260308542.step π hπ k
    exact ⟨s.1.mp ⟨f1, f2⟩, (s.2 f1 f2).trans e⟩
  | pred k _ ih =>
    obtain ⟨⟨f1, f2⟩, e⟩ := ih
    have s := P260308542.step π hπ (k - 1)
    rw [sub_add_cancel] at s
    obtain ⟨g1, g2⟩ := s.1.mpr ⟨f1, f2⟩
    exact ⟨⟨g1, g2⟩, (s.2 g1 g2).symm.trans e⟩
