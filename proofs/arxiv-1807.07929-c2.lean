import OMAStatements.S_arxiv_1807_07929_c2
import Mathlib

namespace WB03B

lemma fin_inter {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (Γ : Subgroup G) (hd : DiscreteTopology Γ) (K : Set G) (hK : IsCompact K) :
    ((Γ : Set G) ∩ K).Finite := by
  have hc : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discrete
  have hcomp : IsCompact ((Γ : Set G) ∩ K) := hK.inter_left hc
  have : DiscreteTopology (((Γ : Set G) ∩ K : Set G)) :=
    DiscreteTopology.of_subset hd Set.inter_subset_left
  exact hcomp.finite (isDiscrete_iff_discreteTopology.mpr this)

end WB03B

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_07929_c2.main := by
  intro G _ _ _ _ Γ hd
  refine ⟨fun K hK => WB03B.fin_inter Γ hd K hK, fun H hH => ?_⟩
  have hf : ((Γ : Set G) ∩ (H : Set G)).Finite := WB03B.fin_inter Γ hd _ hH
  have hfin : Finite (Γ ⊓ H : Subgroup G) := by
    have : ((Γ ⊓ H : Subgroup G) : Set G) = (Γ : Set G) ∩ (H : Set G) := Subgroup.coe_inf Γ H
    exact (this ▸ hf).to_subtype
  refine ⟨hfin, fun g hg => ?_⟩
  have h1 : IsOfFinOrder (⟨g, hg⟩ : (Γ ⊓ H : Subgroup G)) := isOfFinOrder_of_finite _
  obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp h1
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by simpa using congrArg Subtype.val hp⟩
