import OMAStatements.S_mo_392320_c2

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_392320_c2.main := by
  classical
  intro f g hf hg hirr
  let : Fact (Irreducible g) := ⟨hirr⟩
  have hf0 : f ≠ 0 := by intro h; simp [h] at hf
  have hcard : Fintype.card (g.rootSet ℂ) = 3 :=
    (card_rootSet_eq_natDegree hirr.separable (IsAlgClosed.splits _)).trans hg
  let v : g.rootSet ℂ → ℂ := fun x => x.val
  have hv : Set.InjOn v (↑(Finset.univ : Finset (g.rootSet ℂ))) := Subtype.val_injective.injOn
  let e (x : g.rootSet ℂ) : AdjoinRoot g →ₐ[ℚ] ℂ :=
    AdjoinRoot.liftAlgHom g (Algebra.ofId ℚ ℂ) x.val (mem_rootSet.mp x.property).2
  have he (x : g.rootSet ℂ) (p : ℚ[X]) :
      e x (aeval (AdjoinRoot.root g) p) = eval (v x) (p.map (algebraMap ℚ ℂ)) := by
    rw [eval_map_algebraMap, ← aeval_algHom_apply (e x)]
    exact congrArg (fun z : ℂ => aeval z p)
      (AdjoinRoot.liftAlgHom_root g (Algebra.ofId ℚ ℂ) x.val (mem_rootSet.mp x.property).2)
  have hd : (f.map (algebraMap ℚ (AdjoinRoot g))).natDegree = 3 := by
    rw [natDegree_map, hf]
  refine (not_congr (irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) hd.le)).trans ?_
  have hroot (b : AdjoinRoot g) :
      b ∈ (f.map (algebraMap ℚ (AdjoinRoot g))).roots ↔ aeval b f = 0 := by
    rw [mem_roots (by intro h; simp [h] at hd), IsRoot.def, eval_map_algebraMap]
  constructor
  · intro h
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero h
    have hb' := (hroot b).mp hb
    let σ : g.rootSet ℂ → f.rootSet ℂ := fun x =>
      ⟨e x b, mem_rootSet.mpr ⟨hf0, by rw [aeval_algHom_apply, hb', map_zero]⟩⟩
    refine ⟨σ, ?_⟩
    obtain ⟨p, hp, hbP⟩ := (AdjoinRoot.powerBasis hirr.ne_zero).exists_eq_aeval b
    change p.natDegree < g.natDegree at hp
    change b = aeval (AdjoinRoot.root g) p at hbP
    apply (lifts_iff_coeffs_subset_range _).mp
    refine (mem_lifts _).mpr ⟨p, ?_⟩
    apply Lagrange.eq_interpolate_of_eval_eq _ hv
    · rw [Finset.card_univ, hcard]
      exact degree_le_natDegree.trans_lt (by rw [natDegree_map, ← hg]; exact_mod_cast hp)
    · intro x _
      change _ = e x b
      rw [hbP, he]
  · rintro ⟨σ, hσ⟩
    obtain ⟨p, hp⟩ := (mem_lifts _).mp ((lifts_iff_coeffs_subset_range _).mpr hσ)
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (g.rootSet ℂ) by omega)
    intro hz
    suffices aeval (aeval (AdjoinRoot.root g) p) f = 0 by
      have hm := (hroot _).mpr this
      simp [hz] at hm
    apply (e x).injective
    change e x (aeval (aeval (AdjoinRoot.root g) p) f) = e x 0
    rw [map_zero, ← aeval_algHom_apply (e x), he, hp,
      Lagrange.eval_interpolate_at_node _ hv (Finset.mem_univ x)]
    exact (mem_rootSet.mp (σ x).property).2
