import OMAStatements.S_arxiv_1910_06843_c2
import Mathlib

namespace OMA.P_arxiv_1910_06843_c2

open MulAction Pointwise OMA.S_arxiv_1910_06843_c2

/-- A permutation preserving fibres, whose inverse also preserves fibres, maps a fibre onto
a fibre. -/
lemma image_fibre {A B : Type} (g : Equiv.Perm (A × B)) (hg : PreservesFibres g)
    (hgi : PreservesFibres g⁻¹) (a : A) (b0 : B) :
    (fun x => g x) '' {p : A × B | p.1 = a} = {p : A × B | p.1 = (g (a, b0)).1} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨q1, q2⟩ := q
    simp only [Set.mem_setOf_eq] at hq ⊢
    subst hq
    exact hg q1 q2 b0
  · intro hp
    simp only [Set.mem_setOf_eq] at hp
    refine ⟨g⁻¹ p, ?_, by simp⟩
    simp only [Set.mem_setOf_eq]
    have h1 : g⁻¹ (g (a, b0)) = (a, b0) := by simp
    have e1 : p = ((g (a, b0)).1, p.2) := by
      ext
      · exact hp
      · rfl
    have e2 : g (a, b0) = ((g (a, b0)).1, (g (a, b0)).2) := rfl
    have h2 := hgi (g (a, b0)).1 p.2 (g (a, b0)).2
    rw [← e1, ← e2, h1] at h2
    exact h2

lemma smul_fibre {A B : Type} (G : Subgroup (Equiv.Perm (A × B)))
    (hG : ∀ g ∈ G, PreservesFibres g) (g : G) (a : A) (b0 : B) :
    g • {p : A × B | p.1 = a} = {p : A × B | p.1 = ((g : Equiv.Perm (A × B)) (a, b0)).1} := by
  rw [← image_fibre (g : Equiv.Perm (A × B)) (hG _ g.2) (hG _ (G.inv_mem g.2)) a b0]
  rfl

lemma isBlock_fibre {A B : Type} (G : Subgroup (Equiv.Perm (A × B)))
    (hG : ∀ g ∈ G, PreservesFibres g) (a : A) (b0 : B) :
    IsBlock G {p : A × B | p.1 = a} := by
  rw [isBlock_iff_smul_eq_smul_or_disjoint]
  intro g₁ g₂
  rw [smul_fibre G hG g₁ a b0, smul_fibre G hG g₂ a b0]
  by_cases h : ((g₁ : Equiv.Perm (A × B)) (a, b0)).1 = ((g₂ : Equiv.Perm (A × B)) (a, b0)).1
  · left
    rw [h]
  · right
    rw [Set.disjoint_left]
    intro p hp1 hp2
    simp only [Set.mem_setOf_eq] at hp1 hp2
    exact h (hp1.symm.trans hp2)

lemma not_trivial_fibre {A B : Type} (a : A) (a' : A) (haa : a' ≠ a) (b1 b2 : B)
    (hb : b1 ≠ b2) : ¬ IsTrivialBlock {p : A × B | p.1 = a} := by
  rintro (h | h)
  · have := h (show (a, b1) ∈ {p : A × B | p.1 = a} from rfl)
      (show (a, b2) ∈ {p : A × B | p.1 = a} from rfl)
    exact hb (Prod.ext_iff.mp this).2
  · have : (a', b1) ∈ {p : A × B | p.1 = a} := by rw [h]; exact Set.mem_univ _
    exact haa this

end OMA.P_arxiv_1910_06843_c2

open MulAction OMA.S_arxiv_1910_06843_c2 OMA.P_arxiv_1910_06843_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_06843_c2.main := by
  refine ⟨?_, ?_⟩
  · intro A B _ _ G hG hA hB
    have hA' : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    have hB' : Nontrivial B := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨b1, b2, hb⟩ := exists_pair_ne B
    have key : ∀ a : A, IsBlock G {p : A × B | p.1 = a} ∧
        ¬ IsTrivialBlock {p : A × B | p.1 = a} := by
      intro a
      obtain ⟨a', ha'⟩ := exists_ne a
      exact ⟨isBlock_fibre G hG a b1, not_trivial_fibre a a' ha' b1 b2 hb⟩
    refine ⟨key, ?_⟩
    intro hprim
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    exact (key a).2 (hprim.isTrivialBlock_of_isBlock (key a).1)
  · intro A B _ _ _ hB
    have : Subsingleton B := by
      rw [Nat.card_eq_one_iff_unique] at hB
      exact hB.1
    refine ⟨?_, inferInstance⟩
    intro g a b b'
    rw [Subsingleton.elim b b']
