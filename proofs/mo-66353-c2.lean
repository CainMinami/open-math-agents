import OMAStatements.S_mo_66353_c2
import Mathlib

open OMA.S_mo_66353_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_66353_c2.main := by
  intro G N _ _ V h cl hV hamp hfin
  refine ⟨?_, ?_, ?_⟩
  · intro L
    obtain ⟨m, hm⟩ := hamp L
    obtain ⟨m', hm'⟩ := hamp 0
    refine ⟨_, hm (max m m') (le_max_left _ _), _, hm' (max m m') (le_max_right _ _), ?_⟩
    abel
  · intro d g hg
    choose m hm using hamp
    have : Fintype cl.ker := Fintype.ofFinite _
    refine ⟨(∑ t : cl.ker, m t) + ∑ i, m (g i), fun n hn => ⟨?_, ?_, ?_⟩⟩
    · rintro x ((rfl | ⟨t, ht, rfl⟩) | ⟨i, rfl⟩)
      · exact hV
      · apply hm
        have := Finset.single_le_sum (f := fun t : cl.ker => m t) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ ⟨t, ht⟩)
        change m t ≤ _ at this
        omega
      · apply hm
        have := Finset.single_le_sum (f := fun i => m (g i)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
        omega
    · refine ((Set.finite_singleton h).union ?_).union ?_
      · refine (Set.finite_range fun t : cl.ker => (t : G) + n • h).subset ?_
        rintro x ⟨t, ht, rfl⟩
        exact ⟨⟨t, ht⟩, rfl⟩
      · refine (Set.finite_range fun i => g i + n • h).subset ?_
        rintro x ⟨i, rfl⟩
        exact ⟨i, rfl⟩
    · set H := AddSubgroup.closure (gens cl h g n) with hH
      have h1 : h ∈ H := AddSubgroup.subset_closure (Or.inl (Or.inl rfl))
      have h2 : ∀ t ∈ cl.ker, t ∈ H := fun t ht => by
        have : t + n • h ∈ H := AddSubgroup.subset_closure (Or.inl (Or.inr ⟨t, ht, rfl⟩))
        simpa using H.sub_mem this (H.nsmul_mem h1 n)
      have h3 : ∀ i, g i ∈ H := fun i => by
        have : g i + n • h ∈ H := AddSubgroup.subset_closure (Or.inr ⟨i, rfl⟩)
        simpa using H.sub_mem this (H.nsmul_mem h1 n)
      rw [eq_top_iff]
      intro x _
      have hx : cl x ∈ H.map cl := by
        have hle : cl.range ≤ H.map cl := by
          rw [← hg, AddSubgroup.closure_le]
          rintro _ ⟨i, rfl⟩
          exact ⟨g i, h3 i, rfl⟩
        exact hle ⟨x, rfl⟩
      obtain ⟨y, hy, hxy⟩ := hx
      have hk : x - y ∈ cl.ker := by
        rw [AddMonoidHom.mem_ker, map_sub, hxy, sub_self]
      simpa using H.add_mem (h2 _ hk) hy
  · intro hc L hL
    apply hc
    refine ⟨⟨L, fun x => ?_⟩⟩
    have : x ∈ AddSubgroup.closure {L} := hL ▸ AddSubgroup.mem_top x
    rwa [← AddSubgroup.zmultiples_eq_closure] at this
