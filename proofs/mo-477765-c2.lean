import OMAStatements.S_mo_477765_c2
open OMA.S_mo_477765_c2 Subgroup

private theorem transportPower {G : Type} [Group G] (a : MulAut G)
    {x y : G} (h : x ∈ zpowers y) : a x ∈ zpowers (a y) := by
  obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp h
  rw [map_zpow]
  exact (zpowers (a y)).zpow_mem (mem_zpowers _) n

theorem OMA.solution : type_of% @OMA.S_mo_477765_c2.main := by
  intro G _ _ A
  constructor
  · intro criterion R _ cover f
    apply criterion
    intro x
    let S : Set G := {y | zpowers x ≤ zpowers y}
    obtain ⟨y, hy, hm⟩ := Set.Finite.exists_maximalFor
      (fun z : G => zpowers z) S (Set.toFinite S) ⟨x, show zpowers x ≤ zpowers x from le_rfl⟩
    change zpowers x ≤ zpowers y at hy
    have maximal : MaxCyclicGen y := by
      intro z hz
      exact hm (show z ∈ S from hy.trans hz) hz
    obtain ⟨r, hr, a, ha⟩ := cover y maximal
    let t : R := ⟨r, hr⟩
    refine ⟨f t * a, ?_⟩
    have hx : a.val x ∈ zpowers t.val := by
      change a.val x ∈ zpowers r
      rw [← ha]
      exact transportPower a.val (hy (mem_zpowers x))
    have hgen : (f t).val t.val ∈ closure (Set.range fun u : R => (f u).val u.val) :=
      subset_closure ⟨t, rfl⟩
    exact (zpowers_le.mpr hgen) (transportPower (f t).val hx)
  · intro criterion H dense
    let R := {x : G | MaxCyclicGen x}
    choose a ha using dense
    have htop := criterion R (fun _ h => h)
      (fun x hx => ⟨x, hx, 1, rfl⟩) (fun r => a r.val)
    apply top_unique
    rw [← htop]
    apply (closure_le H).mpr
    rintro _ ⟨r, rfl⟩
    exact ha r.val
