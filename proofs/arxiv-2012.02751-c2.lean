import OMAStatements.S_arxiv_2012_02751_c2
import Mathlib

namespace C2Proof_2012_02751

open Filter Topology Cardinal

theorem card_le {X : Type} [TopologicalSpace X] [T2Space X] [FrechetUrysohnSpace X]
    [TopologicalSpace.SeparableSpace X] : Cardinal.mk X ≤ 𝔠 := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense X
  have hx : ∀ x : X, ∃ u : ℕ → D, Tendsto (fun n => (u n : X)) atTop (𝓝 x) := by
    intro x
    have : x ∈ seqClosure D := by
      rw [seqClosure_eq_closure, hDd.closure_eq]; trivial
    obtain ⟨u, hu, hlim⟩ := this
    exact ⟨fun n => ⟨u n, hu n⟩, hlim⟩
  choose g hg using hx
  have hinj : Function.Injective g := by
    intro x y hxy
    have h1 := hg x
    have h2 := hg y
    rw [hxy] at h1
    exact tendsto_nhds_unique h1 h2
  have hD : Cardinal.mk D ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr hDc.to_subtype
  calc Cardinal.mk X ≤ Cardinal.mk (ℕ → D) := Cardinal.mk_le_of_injective hinj
    _ = Cardinal.mk D ^ Cardinal.mk ℕ := by rw [Cardinal.power_def]
    _ ≤ ℵ₀ ^ ℵ₀ := by
        rw [Cardinal.mk_nat]; exact Cardinal.power_le_power_right hD
    _ = 𝔠 := Cardinal.aleph0_power_aleph0

theorem pseudo {X : Type} [TopologicalSpace X] [T2Space X] [FrechetUrysohnSpace X] :
    OMA.S_arxiv_2012_02751_c2.Pseudoradial X := by
  intro A hA
  rcases finite_or_infinite X with hfin | hinf
  · exact isClosed_discrete A
  · rw [← closure_subset_iff_isClosed, ← seqClosure_eq_closure]
    rintro x ⟨u, hu, hlim⟩
    have hk : ℵ₀ ≤ Cardinal.mk X := Cardinal.aleph0_le_mk X
    have htype : @Ordinal.type ℕ (· < ·) _ =
        @Ordinal.type (Ordinal.ToType (Cardinal.ord ℵ₀)) (· < ·) _ := by
      rw [Ordinal.type_toType, Cardinal.ord_aleph0, Ordinal.type_nat_lt]
    obtain ⟨r⟩ := Ordinal.type_eq.1 htype
    let e : ℕ ≃o Ordinal.ToType (Cardinal.ord ℵ₀) := OrderIso.ofRelIsoLT r
    have : Nonempty (Ordinal.ToType (Cardinal.ord ℵ₀)) := ⟨e 0⟩
    refine hA ℵ₀ hk (fun i => u (e.symm i)) x (fun i => hu _) ?_
    have : Tendsto e.symm atTop atTop := e.symm.tendsto_atTop
    exact hlim.comp this

end C2Proof_2012_02751

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_02751_c2.main := by
  intro X _ _ _ _
  exact ⟨C2Proof_2012_02751.pseudo, C2Proof_2012_02751.card_le⟩
