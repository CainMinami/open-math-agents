import OMAStatements.S_mo_487812_c2

open OMA.S_mo_487812_c2 TensorProduct TensorAlgebra TwoSidedIdeal in
theorem OMA.solution : type_of% @OMA.S_mo_487812_c2.main := by
  intro k V F _ _ _ _ _ _ n ρ I q _ rfl hquad r
  have hu (g v) : r.act 0 g (r.u v) = r.u (ρ g v) := by
    obtain ⟨y, hy, he⟩ := (r.exact_first 1 _ <| sub_mem (r.act_deg 0 g 1 _ (r.u_deg v))
      (r.u_deg (ρ g v))).1 (by simp only [map_sub, r.eq_first, r.u_first, r.on_letters, sub_self])
    rw [← sub_eq_zero, ← he]
    simp_all [piece]
  have rel (t) : word k V t ∈ ker q ↔ _ := (mem_ker _).trans <|
    (by induction t <;> simp_all [r.j_pure, r.u_first, word] : r.first (r.j t) = q (word k V t)) ▸
      r.exact_first 2 (r.j t) (r.j_range ▸ ⟨t, rfl⟩)
  have equiv (g z t) (he : r.d 0 z = r.j t) : r.d 0 (r.act 1 g z) = r.j (map (ρ g) (ρ g) t) := by
    rw [r.eq_d, he]
    clear he
    induction t <;> simp only [*, map_zero, map_add, map_tmul, r.j_pure, r.compatible]
  refine ⟨fun t => (rel t).trans ⟨fun ⟨z, hz, he⟩ => ⟨z, ⟨hz, he⟩, fun y hy => ?_⟩, (·.exists)⟩,
    fun z hz => ?_, equiv, fun g x hx => ?_⟩
  · obtain ⟨w, hw, hw'⟩ := (r.exact_d 0 2 _ (sub_mem hy.1 hz)).1 (by simp [hy.2, he])
    rw [← sub_eq_zero, ← hw']
    simp_all [piece]
  · obtain ⟨t, ht⟩ := r.j_range ▸ r.d_deg 0 2 z hz
    exact ⟨t, ⟨(rel t).2 ⟨z, hz, ht.symm⟩, ht.symm⟩, fun s hs => r.j_inj (hs.2.symm.trans ht.symm)⟩
  · have natural (t) : lift k (ι k ∘ₗ ρ g) (word k V t) = word k V (map (ρ g) (ρ g) t) := by
      induction t <;> simp [*] <;> simp [word]
    refine (mem_comap _).1 (span_le.2 ?_ (hquad.le hx))
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨z, hz, he⟩ := (rel t).1 ht
    exact (mem_comap _).2 (natural t ▸ (rel _).2 ⟨_, r.act_deg 1 g 2 z hz, equiv g z t he⟩)
