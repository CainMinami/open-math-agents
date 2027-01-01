import OMAStatements.S_arxiv_2105_15155_c2
import Mathlib

namespace MoMArx210515155

open Module OMA.S_arxiv_2105_15155_c2

lemma pow_decomp {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (c : K) (i : ℕ) (w : V) :
    ∃ u : V, (T ^ i) w = c ^ i • w + (T - c • LinearMap.id : V →ₗ[K] V) u := by
  induction i with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨c ^ i • w + T u, ?_⟩
    rw [pow_succ', Module.End.mul_apply, hu]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, map_sub,
      map_smul]
    rw [pow_succ, mul_smul]
    module

lemma bound {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (T : V →ₗ[K] V) (m d : ℕ) (W : Submodule K V) (h : IsSplitting T m d W) (c : K) :
    finrank K (LinearMap.ker (T - c • LinearMap.id)) ≤ m := by
  obtain ⟨hdim, -, hsup⟩ := h
  set S := T - c • LinearMap.id with hS
  have hle : (⊤ : Submodule K V) ≤ W ⊔ LinearMap.range S := by
    rw [← hsup]
    refine iSup_le fun i => ?_
    rintro x hx
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨u, hu⟩ := pow_decomp T c i.val w
    rw [hu]
    exact Submodule.add_mem_sup (W.smul_mem _ hw) (LinearMap.mem_range_self S u)
  have htop : W ⊔ LinearMap.range S = ⊤ := top_le_iff.mp hle
  have h1 := Submodule.finrank_add_le_finrank_add_finrank W (LinearMap.range S)
  rw [htop, finrank_top] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker S
  omega

end MoMArx210515155

open MoMArx210515155 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2105_15155_c2.main := by
  intro K V _ _ _ _ _ T m d _
  refine ⟨fun W hW c => bound T m d W hW c, ?_⟩
  rintro ⟨c, hc⟩
  have : IsEmpty {W : Submodule K V // OMA.S_arxiv_2105_15155_c2.IsSplitting T m d W} :=
    ⟨fun ⟨W, hW⟩ => by have := bound T m d W hW c; omega⟩
  exact Nat.card_of_isEmpty
