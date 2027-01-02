import OMAReductions.R_arxiv_2007_06066_R2
import Mathlib

namespace OMA.P_arxiv_2007_06066_R2

open OMA.S_arxiv_2007_06066 SimpleGraph

def Linear {V : Type} (G : SimpleGraph V) : Prop :=
  G.IsAcyclic ∧ ∀ v, (G.neighborSet v).ncard ≤ 2

lemma linear_add {V : Type} [Finite V] (G : SimpleGraph V) (x y : V) (hl : Linear G) (hne : x ≠ y)
    (h : (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤ 1) : Linear (G ⊔ edge x y) := by
  refine ⟨hl.1.sup_edge_of_not_reachable fun r => ?_, fun z => ?_⟩
  · have := (r.nonempty_neighborSet_left hne).ncard_pos
    have := (r.symm.nonempty_neighborSet_left hne.symm).ncard_pos
    omega
  rw [neighborSet_sup]
  refine (Set.ncard_union_le _ _).trans ?_
  have : ((edge x y).neighborSet z).ncard ≤ 1 := (Set.ncard_le_one (Set.toFinite _)).2 fun a ha b hb => by
    simp [edge_adj] at ha hb
    grind
  by_cases hz : z = x ∨ z = y
  · obtain rfl | rfl := hz <;> omega
  rw [show (edge x y).neighborSet z = ∅ by ext; simp [edge_adj]; tauto]
  simpa using hl.2 z

lemma split {n : ℕ} (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hdeg : IsDegenerate G 2)
    (hm : G.maxDegree ≤ 3) (hH : H ≤ G) : ∃ A ≤ H, Linear A ∧ Linear (H \ A) := by
  classical
  induction H using WellFoundedLT.induction with
  | _ H ih =>
    obtain rfl | hne := eq_or_ne H ⊥
    · exact ⟨⊥, le_rfl, by simp [Linear], by simp [Linear]⟩
    obtain ⟨a, b, hab⟩ := ne_bot_iff_exists_adj.1 hne
    obtain ⟨v, hv, hd⟩ := hdeg {u | ∃ w, H.Adj u w}.toFinset ⟨a, by simpa using ⟨b, hab⟩⟩
    obtain ⟨x, hx⟩ : ∃ x, H.Adj v x := by simpa using hv
    have hv2 : (H.neighborSet v).ncard ≤ 2 := by
      refine le_trans ?_ hd
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard fun w hw => ?_
      simpa using ⟨⟨v, hw.symm⟩, hH hw⟩
    have hx3 : (H.neighborSet x).ncard ≤ 3 := by
      refine (Set.ncard_le_ncard (t := G.neighborSet x) fun w hw => hH hw).trans ?_
      rw [Set.ncard_eq_toFinset_card']
      exact (G.degree_le_maxDegree x).trans hm
    have he : edge v x ≤ H := (edge_le_iff _).2 (Or.inr hx)
    have h1 : ((H \ edge v x).neighborSet v).ncard < (H.neighborSet v).ncard :=
      Set.ncard_lt_ncard ⟨fun w hw => hw.1, fun h => (h hx).2 (by simp [edge_adj, hx.ne])⟩
    have h2 : ((H \ edge v x).neighborSet x).ncard < (H.neighborSet x).ncard :=
      Set.ncard_lt_ncard ⟨fun w hw => hw.1, fun h => (h hx.symm).2 (by simp [edge_adj, hx.ne'])⟩
    obtain ⟨A, hA, hl, hr⟩ := ih _ (sdiff_lt he fun h => by simp [h] at h1) (sdiff_le.trans hH)
    have key : ∀ C ≤ H \ edge v x, Linear C → Linear ((H \ edge v x) \ C) →
        (C.neighborSet v).ncard + (C.neighborSet x).ncard ≤ 1 → ∃ A ≤ H, Linear A ∧ Linear (H \ A) :=
      fun C hC hl hr h => ⟨C ⊔ edge v x, sup_le (hC.trans sdiff_le) he, linear_add C v x hl hx.ne h,
        by rwa [sup_comm, ← sdiff_sdiff]⟩
    have cap z : (((H \ edge v x) \ A).neighborSet z).ncard + (A.neighborSet z).ncard =
        ((H \ edge v x).neighborSet z).ncard := Set.ncard_sdiff_add_ncard_of_subset fun _ h => hA h
    have := cap v
    have := cap x
    obtain h | h : (A.neighborSet v).ncard + (A.neighborSet x).ncard ≤ 1 ∨
        (((H \ edge v x) \ A).neighborSet v).ncard + (((H \ edge v x) \ A).neighborSet x).ncard ≤ 1 := by
      omega
    · exact key A hA hl hr h
    · exact key _ sdiff_le hr (by rwa [sdiff_sdiff_eq_self hA]) h

end OMA.P_arxiv_2007_06066_R2

open OMA.S_arxiv_2007_06066 OMA.P_arxiv_2007_06066_R2 in
theorem OMA.solution : OMA.R_arxiv_2007_06066_R2.H1 := by
  intro n G _ hdeg hmax _ _ _
  classical
  obtain ⟨A, hA, hl, hr⟩ := split G G hdeg hmax.le le_rfl
  refine ⟨fun e => if e ∈ A.edgeSet then 0 else 1, fun i => ?_⟩
  fin_cases i
  · show Linear (colorClass G _ 0)
    convert hl
    ext x y
    simp [colorClass]
    exact @hA x y
  · show Linear (colorClass G _ 1)
    convert hr
    ext x y
    simp [colorClass]
    exact fun h _ => h.ne
