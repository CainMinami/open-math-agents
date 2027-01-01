import OMAStatements.S_mo_49500_c2
import Mathlib

open OMA.S_mo_49500_c2 Set

namespace MinAux

section group
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

lemma clos (g : G) :
    closure (range fun n : ℕ => g ^ n) = ((Subgroup.zpowers g).topologicalClosure : Set G) := by
  rw [Subgroup.topologicalClosure_coe, Subgroup.coe_zpowers]
  exact (closure_range_zpow_eq_pow g).symm

lemma orbit_sub (g : G) {F : Set G} (hF : IsClosed F) (hi : MapsTo (fun x => g * x) F F) {y : G}
    (hy : y ∈ F) : ∀ h ∈ (Subgroup.zpowers g).topologicalClosure, h * y ∈ F := by
  intro h hh
  have h1 : h ∈ closure (range fun n : ℕ => g ^ n) := by rw [clos]; exact hh
  have h2 : closure (range fun n : ℕ => g ^ n) ⊆ (fun h => h * y) ⁻¹' F := by
    refine closure_minimal ?_ (hF.preimage (continuous_mul_const y))
    rintro _ ⟨n, rfl⟩
    change g ^ n * y ∈ F
    induction n with
    | zero => simpa using hy
    | succ n ih => rw [pow_succ', mul_assoc]; exact hi ih
  exact h2 h1

lemma coset (g x : G) : IsMinimalSet (fun x => g * x)
    ((fun h => h * x) '' ((Subgroup.zpowers g).topologicalClosure : Set G)) := by
  have hg : g ∈ (Subgroup.zpowers g).topologicalClosure :=
    Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers g)
  refine ⟨⟨_, 1, one_mem _, rfl⟩, (Homeomorph.mulRight x).isClosedMap _
    (Subgroup.isClosed_topologicalClosure _), ?_, ?_⟩
  · rintro _ ⟨h, hh, rfl⟩
    exact ⟨g * h, mul_mem hg hh, mul_assoc _ _ _⟩
  · rintro F hF ⟨y, hy⟩ hc hi
    refine hF.antisymm ?_
    obtain ⟨h, hh, rfl⟩ := hF hy
    rintro _ ⟨k, hk, rfl⟩
    have := orbit_sub g hc hi hy (k * h⁻¹) (mul_mem hk (inv_mem hh))
    simpa [mul_assoc] using this

end group

section order
variable {X : Type} [CompleteLinearOrder X] [TopologicalSpace X] [OrderTopology X] (f : X →o X)

lemma single {p : X} (hp : f p = p) : IsMinimalSet f {p} := by
  refine ⟨singleton_nonempty p, isClosed_singleton, fun x hx => ?_, fun F hF hn _ _ => ?_⟩
  · rw [mem_singleton_iff] at hx ⊢
    rw [hx, hp]
  · exact (subset_singleton_iff_eq.1 hF).resolve_left hn.ne_empty

lemma fixed {M : Set X} (hn : M.Nonempty) (hc : IsClosed M) (hi : MapsTo f M M) :
    ∃ p ∈ M, f p = p := by
  have hS : (M ∩ {x | x ≤ f x}).Nonempty :=
    ⟨sInf M, hc.isCompact.sInf_mem hn, sInf_le (hi (hc.isCompact.sInf_mem hn))⟩
  have hs : sSup (M ∩ {x | x ≤ f x}) ∈ M :=
    closure_minimal inter_subset_left hc (sSup_mem_closure hS)
  have h1 : sSup (M ∩ {x | x ≤ f x}) ≤ f (sSup (M ∩ {x | x ≤ f x})) :=
    sSup_le fun x hx => le_trans hx.2 (f.monotone (le_sSup hx))
  exact ⟨_, hs, le_antisymm (le_sSup ⟨hi hs, f.monotone h1⟩) h1⟩

end order

end MinAux

open MinAux in
theorem OMA.solution : type_of% @OMA.S_mo_49500_c2.main := by
  refine ⟨fun G _ _ _ _ g => ⟨clos g, ?_, ?_⟩, fun X _ _ _ f => ⟨fun M => ⟨?_, ?_⟩, ?_⟩⟩
  · intro M
    rw [clos]
    constructor
    · rintro ⟨⟨x, hx⟩, hc, hi, hmin⟩
      refine ⟨x, (hmin _ ?_ (coset g x).1 (coset g x).2.1 (coset g x).2.2.1).symm⟩
      rintro _ ⟨h, hh, rfl⟩
      exact orbit_sub g hc hi hx h hh
    · rintro ⟨x, rfl⟩
      exact coset g x
  · exact fun x => ⟨_, Set.mem_image_of_mem (fun h => h * x) (one_mem (Subgroup.zpowers g).topologicalClosure) |> fun h => by simpa only [one_mul] using h, coset g x⟩
  · rintro ⟨hn, hc, hi, hmin⟩
    obtain ⟨p, hp, hfp⟩ := fixed f hn hc hi
    exact ⟨p, hfp, (hmin {p} (singleton_subset_iff.2 hp) (single f hfp).1 (single f hfp).2.1
      (single f hfp).2.2.1).symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact single f hp
  · exact single f (OrderHom.map_lfp f)
