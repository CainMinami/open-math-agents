import OMAStatements.S_mo_86859_c2
import Mathlib

namespace P86859
open OMA.S_mo_86859_c2

private def splitNe {V : Type} (H : SimpleGraph V) (u v : V) (k : ℕ) (huv : u ≠ v) :
    {c : H.Coloring (Fin k) // c u ≠ c v} ≃ (H ⊔ SimpleGraph.edge u v).Coloring (Fin k) where
  toFun c := SimpleGraph.Coloring.mk (fun w => c.1 w) (by
    intro a b hab
    rcases hab with h | h
    · exact c.1.valid h
    · rw [SimpleGraph.edge_adj] at h
      rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact c.2
      · exact c.2.symm)
  invFun c := ⟨SimpleGraph.Coloring.mk (fun w => c w) (fun {a b} hab => c.valid (Or.inl hab)),
    c.valid (Or.inr (by rw [SimpleGraph.edge_adj]; exact ⟨Or.inl ⟨rfl, rfl⟩, huv⟩))⟩
  left_inv c := by ext; rfl
  right_inv c := by ext; rfl

open Classical in
private noncomputable def splitEq {V : Type} (H : SimpleGraph V) (u v : V) (k : ℕ) (huv : u ≠ v)
    (hn : ¬ H.Adj u v) :
    {c : H.Coloring (Fin k) // ¬ c u ≠ c v} ≃ (identify H u v).Coloring (Fin k) where
  toFun c := SimpleGraph.Coloring.mk (fun w => c.1 w.1) (by
    have hc : c.1 u = c.1 v := not_not.mp c.2
    intro a b hab
    rcases hab.2 with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact c.1.valid h
    · rw [h1, hc]; exact c.1.valid h2
    · rw [h1, hc]; exact (c.1.valid h2).symm)
  invFun c := ⟨SimpleGraph.Coloring.mk
      (fun w => if h : w = v then c ⟨u, huv⟩ else c ⟨w, h⟩) (by
        intro a b hab
        by_cases ha : a = v
        · have hb : b ≠ v := fun hb => hab.ne (ha.trans hb.symm)
          subst ha
          simp only [dif_pos, dif_neg hb]
          refine c.valid ⟨fun h => ?_, Or.inr (Or.inl ⟨rfl, hab⟩)⟩
          have : u = b := congrArg Subtype.val h
          subst this
          exact hn hab.symm
        · by_cases hb : b = v
          · subst hb
            simp only [dif_pos, dif_neg ha]
            refine c.valid ⟨fun h => ?_, Or.inr (Or.inr ⟨rfl, hab.symm⟩)⟩
            have : a = u := congrArg Subtype.val h
            subst this
            exact hn hab
          · simp only [dif_neg ha, dif_neg hb]
            exact c.valid ⟨fun h => hab.ne (congrArg Subtype.val h), Or.inl hab⟩),
    by
      intro h
      apply h
      show (if h : u = v then c ⟨u, huv⟩ else c ⟨u, h⟩) = if h : v = v then c ⟨u, huv⟩ else c ⟨v, h⟩
      rw [dif_neg huv, dif_pos rfl]⟩
  left_inv c := by
    have hc : c.1 u = c.1 v := not_not.mp c.2
    apply Subtype.ext
    apply DFunLike.ext
    intro w
    show (if h : w = v then c.1 u else c.1 w) = c.1 w
    split_ifs with h
    · rw [h, hc]
    · rfl
  right_inv c := by
    apply DFunLike.ext
    intro w
    show (if h : w.1 = v then c ⟨u, huv⟩ else c ⟨w.1, h⟩) = c w
    rw [dif_neg w.2]

private lemma core {V : Type} [Finite V] (H : SimpleGraph V) (u v : V) (k : ℕ) (huv : u ≠ v)
    (hn : ¬ H.Adj u v) :
    numColorings H k = numColorings (H ⊔ SimpleGraph.edge u v) k + numColorings (identify H u v) k := by
  classical
  haveI : Finite (H.Coloring (Fin k)) := DFunLike.finite _
  unfold numColorings
  rw [← Nat.card_congr (Equiv.sumCompl (fun c : H.Coloring (Fin k) => c u ≠ c v)), Nat.card_sum,
    Nat.card_congr (splitNe H u v k huv), Nat.card_congr (splitEq H u v k huv hn)]

private lemma identify_delete {V : Type} (G : SimpleGraph V) (u v : V) :
    identify (G.deleteEdges {s(u, v)}) u v = identify G u v := by
  ext a b
  have ha := a.2
  have hb := b.2
  simp only [identify, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro ⟨h0, h | h | h⟩
    · exact ⟨h0, Or.inl h.1⟩
    · exact ⟨h0, Or.inr (Or.inl ⟨h.1, h.2.1⟩)⟩
    · exact ⟨h0, Or.inr (Or.inr ⟨h.1, h.2.1⟩)⟩
  · rintro ⟨h0, h | h | h⟩
    · exact ⟨h0, Or.inl ⟨h, by tauto⟩⟩
    · refine ⟨h0, Or.inr (Or.inl ⟨h.1, h.2, ?_⟩)⟩
      rintro (⟨_, h3⟩ | ⟨_, h3⟩)
      · exact hb h3
      · exact h0 (Subtype.ext (h.1.trans h3.symm))
    · refine ⟨h0, Or.inr (Or.inr ⟨h.1, h.2, ?_⟩)⟩
      rintro (⟨_, h3⟩ | ⟨_, h3⟩)
      · exact ha h3
      · exact h0 (Subtype.ext (h3.trans h.1.symm))

private lemma delete_sup {V : Type} (G : SimpleGraph V) (u v : V) (h : G.Adj u v) :
    G.deleteEdges {s(u, v)} ⊔ SimpleGraph.edge u v = G := by
  ext a b
  simp only [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
    SimpleGraph.edge_adj]
  constructor
  · rintro (h1 | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩)
    · exact h1.1
    · exact h
    · exact h.symm
  · intro h1
    have := h1.ne
    tauto

private def bip (n k : ℕ) : (completeBipartiteGraph (Fin 2) (Fin n)).Coloring (Fin k) ≃
    Σ p : Fin k × Fin k, (Fin n → {x : Fin k // x ≠ p.1 ∧ x ≠ p.2}) where
  toFun c := ⟨(c (Sum.inl 0), c (Sum.inl 1)), fun i => ⟨c (Sum.inr i),
    c.valid (by simp [completeBipartiteGraph]), c.valid (by simp [completeBipartiteGraph])⟩⟩
  invFun q := SimpleGraph.Coloring.mk
    (Sum.elim (fun j => if j = 0 then q.1.1 else q.1.2) (fun i => (q.2 i).1)) (by
      have key : ∀ (j : Fin 2) (i : Fin n), (q.2 i).1 ≠ if j = 0 then q.1.1 else q.1.2 := by
        intro j i
        split_ifs
        · exact (q.2 i).2.1
        · exact (q.2 i).2.2
      rintro (a | a) (b | b) hab
      · simp [completeBipartiteGraph] at hab
      · exact (key a b).symm
      · exact key b a
      · simp [completeBipartiteGraph] at hab)
  left_inv c := by
    apply DFunLike.ext
    rintro (a | a)
    · fin_cases a <;> rfl
    · rfl
  right_inv q := by rfl

private lemma card_avoid (k : ℕ) (a b : Fin k) :
    Fintype.card {x : Fin k // x ≠ a ∧ x ≠ b} = if a = b then k - 1 else k - 2 := by
  rw [Fintype.card_subtype]
  have : (Finset.univ.filter fun x : Fin k => x ≠ a ∧ x ≠ b) = Finset.univ \ {a, b} := by
    ext x; simp
  rw [this, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  split_ifs with h
  · subst h; simp
  · rw [Finset.card_pair h]

private lemma count_bip (n k : ℕ) : numColorings (completeBipartiteGraph (Fin 2) (Fin n)) k =
    k * (k - 1) ^ n + k * (k - 1) * (k - 2) ^ n := by
  unfold numColorings
  rw [Nat.card_congr (bip n k), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fun, card_avoid, Fintype.card_fin]
  rw [Fintype.sum_prod_type]
  have h : ∀ a : Fin k, ∑ b : Fin k, (if a = b then k - 1 else k - 2) ^ n =
      (k - 1) ^ n + (k - 1) * (k - 2) ^ n := by
    intro a
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), if_pos rfl]
    congr 1
    rw [Finset.sum_congr rfl (g := fun _ => (k - 2) ^ n)]
    · simp [Finset.card_erase_of_mem]
    · intro b hb
      rw [if_neg (Finset.ne_of_mem_erase hb).symm]
  simp only [h]
  simp [mul_add, mul_assoc]

end P86859

open P86859 OMA.S_mo_86859_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_86859_c2.main := by
  refine ⟨?_, ?_, count_bip⟩
  · intro V _ G u v k h
    rw [core (G.deleteEdges {s(u, v)}) u v k h.ne (by simp), delete_sup G u v h, identify_delete]
  · intro V _ G u v k huv h
    exact core G u v k huv h
