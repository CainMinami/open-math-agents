import OMAReductions.R_mo_196154_R1
import Mathlib

namespace OMA.P_mo_196154_R1_H2

lemma eq_of_le {F : ℕ → Type} [∀ i, Group (F i)] (bond : ∀ i, F (i + 1) →* F i)
    {x y : ∀ i, F i} (hx : ∀ i, bond i (x (i + 1)) = x i) (hy : ∀ i, bond i (y (i + 1)) = y i) :
    ∀ {N i : ℕ}, i ≤ N → x N = y N → x i = y i
  | 0, i, hi, h0 => by
    obtain rfl := Nat.le_zero.mp hi
    exact h0
  | N + 1, i, hi, hN1 => by
    rcases Nat.of_le_succ hi with hle | rfl
    · exact eq_of_le bond hx hy hle (by rw [← hx N, ← hy N, hN1])
    · exact hN1

end OMA.P_mo_196154_R1_H2

open OMA.P_mo_196154_R1_H2 in
theorem OMA.solution : OMA.R_mo_196154_R1.H2 := by
  unfold OMA.R_mo_196154_R1.H2
  intro F _ _ bond d s _ hcompat hgenerate
  letI : ∀ i, TopologicalSpace (F i) := fun _ => ⊥
  haveI : ∀ i, DiscreteTopology (F i) := fun _ => ⟨rfl⟩
  haveI : ∀ i, IsTopologicalGroup (F i) := fun _ =>
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  let G_sub : Subgroup (∀ i, F i) :=
    { carrier := {x | ∀ i, bond i (x (i + 1)) = x i}
      mul_mem' := fun {x y} hx hy i => by simp [hx i, hy i]
      one_mem' := fun i => by simp
      inv_mem' := fun {x} hx i => by simp [hx i] }
  have hClosed : IsClosed (G_sub : Set (∀ i, F i)) := by
    have hset : (G_sub : Set (∀ i, F i)) = ⋂ i, {x | bond i (x (i + 1)) = x i} := by
      ext x
      simp [G_sub]
    rw [hset]
    refine isClosed_iInter fun i => isClosed_eq ?_ (continuous_apply i)
    exact continuous_of_discreteTopology.comp (continuous_apply (i + 1))
  haveI : CompactSpace G_sub := isCompact_iff_compactSpace.mp hClosed.isCompact
  let π : ∀ i, G_sub →* F i := fun i => (Pi.evalMonoidHom F i).comp G_sub.subtype
  letI : DecidableEq G_sub := Classical.decEq G_sub
  let gen : Fin d → G_sub := fun j => ⟨fun i => s i j, fun i => hcompat i j⟩
  let S : Finset G_sub := Finset.univ.image gen
  have hS_coe : (S : Set G_sub) = Set.range gen := by
    simp [S]
  have hmap_top : ∀ N, (Subgroup.closure (S : Set G_sub)).map (π N) = ⊤ := fun N => by
    rw [MonoidHom.map_closure, hS_coe, ← Set.range_comp]
    have hcomp : π N ∘ gen = s N := by
      ext j
      rfl
    rw [hcomp]
    exact hgenerate N
  have hH_surj : ∀ N (y : F N), ∃ h ∈ Subgroup.closure (S : Set G_sub), π N h = y := fun N y => by
    have hy : y ∈ (Subgroup.closure (S : Set G_sub)).map (π N) := by
      rw [hmap_top N]
      trivial
    exact Subgroup.mem_map.mp hy
  refine ⟨G_sub, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨S, ?_⟩, π, ?_, ?_, ?_⟩
  · rw [eq_top_iff]
    intro g _
    change g ∈ closure (Subgroup.closure (S : Set G_sub) : Set G_sub)
    rw [mem_closure_iff]
    intro U hU hgU
    rw [isOpen_induced_iff] at hU
    obtain ⟨V, hV, rfl⟩ := hU
    rw [isOpen_pi_iff] at hV
    obtain ⟨I, u, hu, hIu⟩ := hV g.1 hgU
    let N : ℕ := I.sup id
    obtain ⟨h, hhH, hhN⟩ := hH_surj N (g.1 N)
    refine ⟨h, ?_, hhH⟩
    apply hIu
    intro i hi
    have hiN : i ≤ N := Finset.le_sup (f := id) hi
    have hhi : h.1 i = g.1 i := eq_of_le bond h.2 g.2 hiN hhN
    rw [hhi]
    exact (hu i hi).2
  · exact fun i y => let ⟨h, _, hh⟩ := hH_surj i y; ⟨h, hh⟩
  · exact fun i g => g.2 i
  · exact fun i => (continuous_apply i).comp continuous_subtype_val
