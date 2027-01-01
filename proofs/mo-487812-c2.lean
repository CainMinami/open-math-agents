import OMAStatements.S_mo_487812_c2

open OMA.S_mo_487812_c2
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_487812_c2.main := by
  intro k V F _ _ _ _ _ _ n ρ I q _ hker hquad r
  -- There are no boundaries from the next term in the lowest degree.
  have hu (g : U n) (v : V) : r.act 0 g (r.u v) = r.u (ρ g v) := by
    apply sub_eq_zero.mp
    have hm := (piece q r.b 0 1).sub_mem
      (r.act_deg 0 g 1 _ (r.u_deg v)) (r.u_deg (ρ g v))
    obtain ⟨y, hy, he⟩ := (r.exact_first 1 _ hm).mp (by
      rw [map_sub, r.eq_first, r.u_first, r.u_first, r.on_letters, sub_self])
    have hy0 : y = 0 := by simpa [piece] using hy
    rw [hy0, map_zero] at he
    exact he.symm
  have hinj (x y : P F r.b 1) (hx : x ∈ piece q r.b 1 2)
      (hy : y ∈ piece q r.b 1 2) (he : r.d 0 x = r.d 0 y) : x = y := by
    apply sub_eq_zero.mp
    obtain ⟨z, hz, hz'⟩ := (r.exact_d 0 2 _ ((piece q r.b 1 2).sub_mem hx hy)).mp
      (by rw [map_sub, he, sub_self])
    have hz0 : z = 0 := by simpa [piece] using hz
    rw [hz0, map_zero] at hz'
    exact hz'.symm
  have mul (t : V ⊗[k] V) : r.first (r.j t) = q (word k V t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul v w =>
      rw [r.j_pure, map_smul, r.u_first]
      change q (TensorAlgebra.ι k v) * q (TensorAlgebra.ι k w) =
        q (TensorAlgebra.ι k v * TensorAlgebra.ι k w)
      exact (map_mul q _ _).symm
  have rel (t : V ⊗[k] V) : word k V t ∈ I ↔
      ∃ z ∈ piece q r.b 1 2, r.d 0 z = r.j t := by
    rw [hker, TwoSidedIdeal.mem_ker, ← mul]
    apply r.exact_first
    rw [← r.j_range]
    exact ⟨t, rfl⟩
  have equiv (g : U n) (z : P F r.b 1) (t : V ⊗[k] V) (he : r.d 0 z = r.j t) :
      r.d 0 (r.act 1 g z) = r.j (TensorProduct.map (ρ g) (ρ g) t) := by
    rw [r.eq_d, he]
    clear he
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul v w => rw [TensorProduct.map_tmul, r.j_pure, r.j_pure, r.compatible, hu]
  refine ⟨?_, ?_, equiv, ?_⟩
  · intro t
    rw [rel]
    constructor
    · rintro ⟨z, hz, he⟩
      exact ⟨z, ⟨hz, he⟩, fun y hy => hinj y z hy.1 hz (hy.2.trans he.symm)⟩
    · exact fun h => h.exists
  · intro z hz
    have hm := r.d_deg 0 2 z hz
    rw [← r.j_range] at hm
    obtain ⟨t, ht⟩ := hm
    exact ⟨t, ⟨(rel t).mpr ⟨z, hz, ht.symm⟩, ht.symm⟩,
      fun s hs => r.j_inj (hs.2.symm.trans ht.symm)⟩
  · intro g
    let f := TensorAlgebra.lift k ((TensorAlgebra.ι k).comp (ρ g))
    have natural (t : V ⊗[k] V) :
        f (word k V t) = word k V (TensorProduct.map (ρ g) (ρ g) t) := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul v w =>
        rw [TensorProduct.map_tmul]
        change f (TensorAlgebra.ι k v * TensorAlgebra.ι k w) =
          TensorAlgebra.ι k (ρ g v) * TensorAlgebra.ι k (ρ g w)
        rw [map_mul, TensorAlgebra.lift_ι_apply, TensorAlgebra.lift_ι_apply]
        rfl
    have stable : I ≤ TwoSidedIdeal.comap f I := by
      conv => lhs; rw [hquad]
      apply TwoSidedIdeal.span_le.mpr
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨z, hz, he⟩ := (rel t).mp ht
      apply (TwoSidedIdeal.mem_comap f).mpr
      rw [natural, rel]
      exact ⟨r.act 1 g z, r.act_deg 1 g 2 z hz, equiv g z t he⟩
    exact fun _ hx => (TwoSidedIdeal.mem_comap f).mp (stable hx)
