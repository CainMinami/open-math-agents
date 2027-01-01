import OMAStatements.S_mo_212332_c2

open OMA.S_mo_212332_c2

private theorem trivial_center_three (p : Equiv.Perm (Fin 3))
    (h : ∀ q, p * q = q * p) : p = 1 := by
  apply Equiv.ext
  intro i
  change p i = i
  by_contra ne
  have move : ∀ i j : Fin 3, j ≠ i → ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide
  obtain ⟨k, ki, kj⟩ := move i (p i) ne
  have e := DFunLike.congr_fun (h (Equiv.swap (p i) k)) i
  change p (Equiv.swap (p i) k i) = Equiv.swap (p i) k (p i) at e
  rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm ne) (Ne.symm ki), Equiv.swap_apply_left] at e
  exact kj e.symm

private theorem impossible_kernel {G : Type} [Group G] (f : G →* Equiv.Perm (Fin 3))
    (a : f.ker ≃* Multiplicative (ZMod 2)) (b : G ≃* Equiv.Perm (Fin 3)) : False := by
  let t : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  let x := a.symm t
  have hx : (x : G) ≠ 1 := by
    intro e
    have h : x = 1 := Subtype.ext e
    have ht : t = 1 := by rw [← a.apply_symm_apply t, show a.symm t = 1 from h, map_one]
    exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (congrArg Multiplicative.toAdd ht)
  have hc : b x.val = 1 := by
    apply trivial_center_three
    intro q
    obtain ⟨g, rfl⟩ := b.surjective q
    let y : f.ker := ⟨g * x.val * g⁻¹, by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, show f x.val = 1 from x.property]
      simp⟩
    have cases₂ : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have hy : y = x := by
      rcases cases₂ (a y).toAdd with hz | hz
      · have e : y = 1 := a.injective (by rw [map_one]; exact congrArg Multiplicative.ofAdd hz)
        have eq : g * x.val * g⁻¹ = 1 := congrArg Subtype.val e
        exact (hx (by simpa [mul_assoc] using congrArg (fun u => g⁻¹ * u * g) eq)).elim
      · apply a.injective
        rw [show x = a.symm t from rfl, a.apply_symm_apply]
        exact congrArg Multiplicative.ofAdd hz
    have eq : g * x.val * g⁻¹ = x.val := congrArg Subtype.val hy
    rw [← map_mul, ← map_mul]
    exact congrArg b ((mul_inv_eq_iff_eq_mul.mp eq).symm)
  exact hx (b.injective (hc.trans b.map_one.symm))

theorem OMA.solution : type_of% @OMA.S_mo_212332_c2.main := by
  apply Set.eq_empty_of_forall_notMem
  rintro w ⟨r, s, n, L, _, ⟨a⟩, ⟨b⟩, _⟩
  exact impossible_kernel (coordinateAction L) a b
