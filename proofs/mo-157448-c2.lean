import OMAStatements.S_mo_157448_c2

namespace MinimalCentralizers

variable {G X : Type} [Group G] [MulAction G X] [MulAction.IsPretransitive G X]

-- Transport a stabilizer-fixed element along the orbit.
theorem stabilizer_eq (x : X)
    (hc : ∀ f : X → G, (∀ (g : G) (y : X), f (g • y) = g * f y * g⁻¹) →
      ∀ y w, f y = f w) :
    Subgroup.centralizer (MulAction.stabilizer G x : Set G) = Subgroup.center G := by
  apply le_antisymm
  · intro z hz
    have transport (a b : G) (hab : a • x = b • x) :
        a * z * a⁻¹ = b * z * b⁻¹ := by
      have h : b⁻¹ * a ∈ MulAction.stabilizer G x := by
        rw [MulAction.mem_stabilizer_iff, mul_smul, hab, inv_smul_smul]
      calc
        _ = b * (b⁻¹ * a * z) * a⁻¹ := by group
        _ = b * (z * (b⁻¹ * a)) * a⁻¹ := by
          rw [Subgroup.mem_centralizer_iff.mp hz _ h]
        _ = _ := by group
    choose t ht using fun y : X => MulAction.exists_smul_eq G x y
    let f : X → G := fun y => t y * z * (t y)⁻¹
    have eval (a : G) : f (a • x) = a * z * a⁻¹ := transport _ _ (ht _)
    have equiv (g : G) (y : X) : f (g • y) = g * f y * g⁻¹ := by
      calc
        _ = g * t y * z * (g * t y)⁻¹ := transport _ _ (by rw [ht, mul_smul, ht])
        _ = _ := by unfold f; group
    apply Subgroup.mem_center_iff.mpr
    intro g
    have e := hc f equiv (g • x) ((1 : G) • x)
    rw [eval, eval, one_mul, inv_one, mul_one] at e
    exact mul_inv_eq_iff_eq_mul.mp e
  · intro z hz
    exact Subgroup.mem_centralizer_iff.mpr fun g _ => Subgroup.mem_center_iff.mp hz g

theorem coset_constant (H : Subgroup G)
    (h : Subgroup.centralizer (H : Set G) = Subgroup.center G)
    (f : G ⧸ H → G) (hf : ∀ (g : G) (x : G ⧸ H), f (g • x) = g * f x * g⁻¹) :
    ∀ x y, f x = f y := by
  let o : G ⧸ H := ↑(1 : G)
  have hz : f o ∈ Subgroup.center G := by
    rw [← h, Subgroup.mem_centralizer_iff]
    intro g hg
    have fix : g • o = o := by
      change (↑(g * 1) : G ⧸ H) = ↑(1 : G)
      symm
      rw [QuotientGroup.eq, inv_one, one_mul, mul_one]
      exact hg
    exact mul_inv_eq_iff_eq_mul.mp ((hf g o).symm.trans (congrArg f fix))
  have constant (x : G ⧸ H) : f x = f o := by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G o x
    rw [hf, Subgroup.mem_center_iff.mp hz g, mul_inv_cancel_right]
  exact fun x y => (constant x).trans (constant y).symm

end MinimalCentralizers

open MinimalCentralizers

theorem OMA.solution : type_of% @OMA.S_mo_157448_c2.main := by
  intro G inst
  ext g
  simp only [Subgroup.mem_iInf, MonoidHom.mem_ker]
  constructor
  · intro hg X act trans hc
    apply Equiv.ext
    intro x
    exact MulAction.mem_stabilizer_iff.mp
      (hg ⟨MulAction.stabilizer G x, stabilizer_eq x hc⟩)
  · intro hg H
    let K := H.val
    have e := hg (G ⧸ K) inferInstance inferInstance (coset_constant K H.property)
    have fix := DFunLike.congr_fun e (↑(1 : G) : G ⧸ K)
    change (↑(g * 1) : G ⧸ K) = ↑(1 : G) at fix
    simpa using (QuotientGroup.eq.mp fix.symm)
