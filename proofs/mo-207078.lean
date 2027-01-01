import OMAStatements.S_mo_207078

-- Credit: @sashaMSU
open OMA.S_mo_207078

theorem OMA.solution : type_of% @OMA.S_mo_207078.main := by
  intro V _ _ _ k c hc Q T comm iso nil H pol flat deck
  let A := H Complex.I
  have hi : 0 < Complex.I.im := by simp
  obtain ⟨decomp, conj, _, _, pos⟩ := pol Complex.I hi
  change DirectSum.IsInternal A at decomp
  have upper (p : ℤ) (x : V) (hx : x ∈ A p) : T x ∈ Fil A p := by
    rw [show Fil A p = (Fil A p).map (T : V →ₗ[ℂ] V) from
      (flat _ _ hi (show 0 < (Complex.I+1).im by simp) p).trans (deck _ hi p)]
    exact Submodule.mem_map_of_mem ((le_iSup₂
      (f := fun a (_ : a ∈ Set.Ici p) => A a) p (Set.mem_Ici.mpr le_rfl)) hx)
  let N : Module.End ℂ V := (T : V →ₗ[ℂ] V) - LinearMap.id
  have diff (x) : N x = T x - x := rfl
  intro v
  apply sub_eq_zero.mp
  change v ∈ LinearMap.ker N
  suffices (⨆ p, A p) ≤ LinearMap.ker N by
    apply this
    rw [decomp.submodule_iSup_eq_top]
    trivial
  refine iSup_le fun p x hx => ?_
  -- Modularity cuts the upper filtration down to a single summand.
  let L := ⨆ a ∈ Set.Iic p, A a
  have low : A p ≤ L := le_iSup₂ (f := fun a (_ : a ∈ Set.Iic p) => A a) p (Set.mem_Iic.mpr le_rfl)
  have cut : Fil A p ⊓ L = A p := by
    have d : Disjoint (⨆ a ∈ Set.Ioi p, A a) L :=
      decomp.submodule_iSupIndep.disjoint_biSup_biSup (by
        exact Set.disjoint_left.mpr fun _ h h' => not_lt_of_ge (Set.mem_Iic.mp h') (Set.mem_Ioi.mp h))
    unfold Fil
    rw [show Set.Ici p = insert p (Set.Ioi p) by ext; simp [le_iff_eq_or_lt],
      iSup_insert, sup_inf_assoc_of_le _ low, d.eq_bot, sup_bot_eq]
  have stable (y : V) (hy : y ∈ A p) : N y ∈ A p := by
    have cl : Fil A (k-p) ≤ L.comap c := by
      refine iSup₂_le fun a ha w hw => ?_
      change k-p ≤ a at ha
      exact (le_iSup₂ (f := fun a (_ : a ∈ Set.Iic p) => A a)
        (k-a) (show k-a ≤ p by omega)) (conj a w hw)
    have h : c (T (c y)) ∈ L := cl (upper _ _ (conj p y hy))
    rw [comm, hc] at h
    exact (A p).sub_mem (cut ▸ (show T y ∈ Fil A p ⊓ L from ⟨upper p y hy, h⟩)) hy
  -- A fixed difference is orthogonal to its own conjugate.
  obtain ⟨n, hn⟩ := nil
  change N ^ n = 0 at hn
  have kill : (N ^ n) x = 0 := by simp [hn]
  clear hn
  change N x = 0
  induction n generalizing x with
  | zero =>
    change x = 0 at kill
    simp [kill]
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply] at kill
    have fixed : T (N x) = N x := sub_eq_zero.mp (ih _ (stable x hx) kill)
    have eq := iso x (c (N x))
    rw [comm, fixed] at eq
    have zero : Q (N x) (c (N x)) = 0 := by
      rw [diff x, map_sub, LinearMap.sub_apply, ← diff x, eq, sub_self]
    by_contra h
    have := pos p _ (stable x hx) h
    simp [zero] at this

