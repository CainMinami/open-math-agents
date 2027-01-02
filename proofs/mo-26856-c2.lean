import OMAStatements.S_mo_26856_c2

open Submodule OMA.S_mo_26856_c2

theorem OMA.solution : type_of% @OMA.S_mo_26856_c2.main := by
  intro R M _ _ _ _ _ _ _ p x hp hx hreg
  let L := scalarRange R M x
  obtain ⟨hprime, a, ha⟩ := isAssociatedPrime_iff.mp (show IsAssociatedPrime p.asIdeal M from hp)
  have kill (r : R) : r ∈ p.asIdeal ↔ r • a = 0 := by
    rw [ha, mem_colon_singleton, mem_bot]
  have ane : a ≠ 0 := by
    intro h
    apply hprime.ne_top
    exact top_unique (fun r _ => (kill r).mpr (by simp [h]))
  have inj : Function.Injective (fun y : M => x • y) := hreg
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hxann : x ∈ Module.annihilator R (M ⧸ L) := by
      rw [Module.mem_annihilator]
      intro z
      obtain ⟨y, rfl⟩ := L.mkQ_surjective z
      rw [← map_smul, ← LinearMap.mem_ker, ker_mkQ]
      exact ⟨y, rfl⟩
    exact ane (inj (((kill x).mp (Module.mem_support_iff_of_finite.mp h hxann)).trans
      (smul_zero x).symm))
  · let N : Submodule R M :=
      { carrier := { y | ∀ r ∈ p.asIdeal, r • y = 0 }
        zero_mem' := fun _ _ => smul_zero _
        add_mem' := fun {y z} hy hz r hr => by rw [smul_add, hy r hr, hz r hr, add_zero]
        smul_mem' := fun s y hy r hr => by rw [smul_comm r s, hy r hr, smul_zero] }
    have hn : ¬ N ≤ L := by
      intro h
      have hs : N ≤ IsLocalRing.maximalIdeal R • N := by
        intro y hy
        obtain ⟨z, hz⟩ := h hy
        change x • z = y at hz
        rw [← hz]
        apply Submodule.smul_mem_smul hx
        intro r hr
        apply inj
        change x • (r • z) = x • (0 : M)
        rw [smul_comm x r, hz, show r • y = 0 from hy r hr, smul_zero]
      have hb := eq_bot_of_le_smul_of_le_jacobson_bot _ N (IsNoetherian.noetherian N)
        hs (IsLocalRing.maximalIdeal_le_jacobson _)
      have hm : a ∈ N := fun r hr => (kill r).mp hr
      rw [hb, mem_bot] at hm
      exact ane hm
    obtain ⟨y, hy, hyl⟩ := SetLike.not_le_iff_exists.mp hn
    have hne : L.mkQ y ≠ 0 := by
      intro he
      rw [← LinearMap.mem_ker, ker_mkQ] at he
      exact hyl he
    obtain ⟨Q, hQ, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R _ hne
    refine ⟨⟨Q, hQ.isPrime⟩, ?_, hQ⟩
    intro r hr
    apply hle
    rw [mem_colon_singleton, mem_bot, ← map_smul, show r • y = 0 from hy r hr, map_zero]
  · intro q _ hq
    apply Module.mem_support_iff_of_finite.mpr
    rw [← Submodule.annihilator_top]
    exact (show IsAssociatedPrime q.asIdeal (M ⧸ L) from hq).annihilator_le
