-- Credit: @CainMinami
import OMAReductions.R_mo_348652_R1

namespace OMA.P_mo_348652_R1_H1

/-- Left-action wreath product `(Equiv.Perm Q) ⋉ (Q → A)`. -/
private structure Wreath (Q A : Type*) where
  perm : Equiv.Perm Q
  cocycle : Q → A

private theorem Wreath.ext {Q A : Type*} {x y : Wreath Q A}
    (hp : x.perm = y.perm) (hc : ∀ q, x.cocycle q = y.cocycle q) : x = y := by
  cases x; cases y; simp only [Wreath.mk.injEq]; exact ⟨hp, funext hc⟩

private instance {Q A : Type*} [Group A] : Group (Wreath Q A) where
  one := ⟨1, fun _ => 1⟩
  mul x y := ⟨x.perm * y.perm, fun q => x.cocycle (y.perm q) * y.cocycle q⟩
  inv x := ⟨x.perm⁻¹, fun q => (x.cocycle (x.perm⁻¹ q))⁻¹⟩
  mul_assoc a b c := Wreath.ext (mul_assoc a.perm b.perm c.perm) (fun _ => mul_assoc _ _ _)
  one_mul a := Wreath.ext (one_mul a.perm) (fun _ => one_mul _)
  mul_one a := Wreath.ext (mul_one a.perm) (fun _ => mul_one _)
  inv_mul_cancel a := Wreath.ext (inv_mul_cancel a.perm) (fun q => by
    show (a.cocycle (a.perm⁻¹ (a.perm q)))⁻¹ * a.cocycle q = 1
    simp)

private def Wreath.permHom {Q A : Type*} [Group A] : Wreath Q A →* Equiv.Perm Q where
  toFun x := x.perm
  map_one' := rfl
  map_mul' _ _ := rfl

private def Wreath.mapCocycle {Q A B : Type*} [Group A] [Group B] (f : A →* B) :
    Wreath Q A →* Wreath Q B where
  toFun x := ⟨x.perm, fun q => f (x.cocycle q)⟩
  map_one' := Wreath.ext rfl (fun _ => map_one f)
  map_mul' _ _ := Wreath.ext rfl (fun _ => map_mul f _ _)

/-- Reidemeister–Schreier presentation theorem: every finite-index subgroup of a
finitely presented group is finitely presented. -/
private theorem isFinitelyPresented_of_finiteIndex (G : Type) [Group G]
    [hG : Group.IsFinitelyPresented G] (H : Subgroup G) [H.FiniteIndex] :
    Group.IsFinitelyPresented H := by
  classical
  obtain ⟨n, π, hπ_surj, R, hR_fin, hR_ker⟩ := hG.out
  let Q := G ⧸ H
  let q₀ : Q := ((1 : G) : Q)
  have hQ_surj : ∀ q : Q, ∃ w : FreeGroup (Fin n), ((π w : G) : Q) = q := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨w, rfl⟩ := hπ_surj g
    exact ⟨w, rfl⟩
  let r : Q → FreeGroup (Fin n) := fun q =>
    if q = q₀ then 1 else Classical.choose (hQ_surj q)
  have hr_q₀ : r q₀ = 1 := if_pos rfl
  have hr_spec : ∀ q : Q, ((π (r q) : G) : Q) = q := by
    intro q
    dsimp only [r]
    split_ifs with hq
    · rw [hq, map_one]
    · exact Classical.choose_spec (hQ_surj q)
  let act : FreeGroup (Fin n) →* Equiv.Perm Q :=
    (MulAction.toPermHom G Q).comp π
  have hact_mk : ∀ (w : FreeGroup (Fin n)) (g : G),
      act w ((g : G) : Q) = ((π w * g : G) : Q) := fun _ _ => rfl
  have hact_r : ∀ q : Q, act (r q) q₀ = q := by
    intro q
    rw [hact_mk, mul_one, hr_spec q]
  have hact_r_inv : ∀ q : Q, act (r q)⁻¹ q = q₀ := by
    intro q
    have h := congrArg (act (r q)⁻¹) (hact_r q)
    simpa [← Equiv.Perm.mul_apply, ← map_mul] using h.symm
  let Φ : FreeGroup (Fin n) →* Wreath Q (FreeGroup (Q × Fin n)) :=
    FreeGroup.lift fun s => ⟨act (FreeGroup.of s), fun q => FreeGroup.of (q, s)⟩
  have hΦ_perm : ∀ w, (Φ w).perm = act w := by
    have h : Wreath.permHom.comp Φ = act := by
      apply FreeGroup.ext_hom
      intro s
      simp [Φ, Wreath.permHom]
    intro w
    exact DFunLike.congr_fun h w
  let τ : FreeGroup (Fin n) → Q → FreeGroup (Q × Fin n) := fun w q => (Φ w).cocycle q
  have hτ_one : ∀ q, τ 1 q = 1 := fun _ => rfl
  have hτ_mul : ∀ u v q, τ (u * v) q = τ u (act v q) * τ v q := by
    intro u v q
    show (Φ (u * v)).cocycle q = (Φ u).cocycle (act v q) * (Φ v).cocycle q
    rw [map_mul]
    show (Φ u).cocycle ((Φ v).perm q) * (Φ v).cocycle q = _
    rw [hΦ_perm]
  have hτ_inv : ∀ u q, τ u⁻¹ q = (τ u (act u⁻¹ q))⁻¹ := by
    intro u q
    show (Φ u⁻¹).cocycle q = ((Φ u).cocycle (act u⁻¹ q))⁻¹
    rw [map_inv]
    show ((Φ u).cocycle ((Φ u).perm⁻¹ q))⁻¹ = _
    rw [hΦ_perm, ← map_inv]
  have hτ_of : ∀ s q, τ (FreeGroup.of s) q = FreeGroup.of (q, s) := by
    intro s q
    simp [τ, Φ]
  let eval : FreeGroup (Q × Fin n) →* FreeGroup (Fin n) :=
    FreeGroup.lift fun qs => (r (act (FreeGroup.of qs.2) qs.1))⁻¹ * FreeGroup.of qs.2 * r qs.1
  have heval_τ : ∀ w q, eval (τ w q) = (r (act w q))⁻¹ * w * r q := by
    let ψ₀ : FreeGroup (Fin n) →* Wreath Q (FreeGroup (Fin n)) :=
      { toFun := fun w => ⟨act w, fun q => (r (act w q))⁻¹ * w * r q⟩
        map_one' := Wreath.ext (map_one act) (fun q => by
          change (r (act 1 q))⁻¹ * 1 * r q = 1
          simp)
        map_mul' := fun u v => Wreath.ext (map_mul act u v) (fun q => by
          change (r (act (u * v) q))⁻¹ * (u * v) * r q =
            ((r (act u (act v q)))⁻¹ * u * r (act v q)) * ((r (act v q))⁻¹ * v * r q)
          rw [map_mul, Equiv.Perm.mul_apply]
          group) }
    have hcomp : (Wreath.mapCocycle eval).comp Φ = ψ₀ := by
      apply FreeGroup.ext_hom
      intro s
      refine Wreath.ext ?_ (fun q => ?_)
      · simp [Wreath.mapCocycle, Φ, ψ₀]
      · simp [Wreath.mapCocycle, Φ, ψ₀, eval]
    intro w q
    exact congrArg (fun x : Wreath Q (FreeGroup (Fin n)) => x.cocycle q)
      (DFunLike.congr_fun hcomp w)
  have hmem_gen : ∀ qs : Q × Fin n, π (eval (FreeGroup.of qs)) ∈ H := by
    rintro ⟨q, s⟩
    simp only [eval, FreeGroup.lift_apply_of, map_mul, map_inv]
    rw [mul_assoc, ← QuotientGroup.eq]
    rw [hr_spec, ← hact_mk, hr_spec]
  let ψ : FreeGroup (Q × Fin n) →* H :=
    FreeGroup.lift fun qs => ⟨π (eval (FreeGroup.of qs)), hmem_gen qs⟩
  have hψ_val : ∀ x, ((ψ x : H) : G) = π (eval x) := by
    have h : H.subtype.comp ψ = π.comp eval := by
      apply FreeGroup.ext_hom
      intro qs
      simp [ψ]
    intro x
    exact DFunLike.congr_fun h x
  have hact_eval : ∀ x, act (eval x) q₀ = q₀ := by
    intro x
    rw [hact_mk, mul_one, ← hψ_val x]
    exact QuotientGroup.eq.mpr (by simp [(ψ x).property])
  have hψ_surj : Function.Surjective ψ := by
    intro h
    obtain ⟨w, hw⟩ := hπ_surj (h : G)
    refine ⟨τ w q₀, Subtype.ext ?_⟩
    have hact_w : act w q₀ = q₀ := by
      rw [hact_mk, mul_one, hw]
      exact QuotientGroup.eq.mpr (by simp [h.property])
    rw [hψ_val, heval_τ, hact_w, hr_q₀]
    simp [hw]
  let R₁ : Set (FreeGroup (Q × Fin n)) :=
    (fun p : FreeGroup (Fin n) × Q => τ p.1 p.2) '' (R ×ˢ Set.univ)
  let R₂ : Set (FreeGroup (Q × Fin n)) := Set.range fun q : Q => τ (r q) q₀
  let R' : Set (FreeGroup (Q × Fin n)) := R₁ ∪ R₂
  have hR'_fin : R'.Finite :=
    ((hR_fin.prod Set.finite_univ).image _).union (Set.finite_range _)
  let N' : Subgroup (FreeGroup (Q × Fin n)) := Subgroup.normalClosure R'
  have hR₁_sub : ∀ ρ ∈ R, ∀ q : Q, τ ρ q ∈ N' := fun ρ hρ q =>
    Subgroup.subset_normalClosure (Or.inl ⟨(ρ, q), ⟨hρ, trivial⟩, rfl⟩)
  have hR₂_sub : ∀ q : Q, τ (r q) q₀ ∈ N' := fun q =>
    Subgroup.subset_normalClosure (Or.inr ⟨q, rfl⟩)
  have hN'_le : N' ≤ ψ.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro x (⟨⟨ρ, q⟩, ⟨hρ, _⟩, rfl⟩ | ⟨q, rfl⟩)
    · change τ ρ q ∈ ψ.ker
      rw [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, hψ_val, heval_τ]
      have hπρ : π ρ = 1 := by
        rw [← MonoidHom.mem_ker, ← hR_ker]
        exact Subgroup.subset_normalClosure hρ
      have hactρ : act ρ q = q := by
        simp [act, hπρ]
      rw [hactρ, map_mul, map_mul, map_inv, hπρ]
      group
    · change τ (r q) q₀ ∈ ψ.ker
      rw [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, hψ_val, heval_τ, hact_r, hr_q₀]
      simp
  let retract : FreeGroup (Q × Fin n) →* FreeGroup (Q × Fin n) :=
    { toFun := fun x => τ (eval x) q₀
      map_one' := by simp [hτ_one]
      map_mul' := fun x y => by rw [map_mul, hτ_mul, hact_eval] }
  have hretract_mk : (QuotientGroup.mk' N').comp retract = QuotientGroup.mk' N' := by
    apply FreeGroup.ext_hom
    rintro ⟨q, s⟩
    simp only [MonoidHom.comp_apply, retract, MonoidHom.coe_mk, OneHom.coe_mk,
      eval, FreeGroup.lift_apply_of]
    set q' := act (FreeGroup.of s) q
    rw [hτ_mul, hact_r, hτ_mul, hτ_inv, hact_r_inv, hτ_of]
    simp only [map_mul, map_inv]
    have h1 : QuotientGroup.mk' N' (τ (r q') q₀) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (hR₂_sub q')
    have h2 : QuotientGroup.mk' N' (τ (r q) q₀) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (hR₂_sub q)
    rw [h1, h2]
    simp
  let K : Subgroup (FreeGroup (Fin n)) :=
    { carrier := {w | π w = 1 ∧ ∀ q : Q, τ w q ∈ N'}
      one_mem' := ⟨map_one π, fun q => by rw [hτ_one]; exact N'.one_mem⟩
      mul_mem' := fun {u v} hu hv => ⟨by rw [map_mul, hu.1, hv.1, mul_one], fun q => by
        rw [hτ_mul]; exact N'.mul_mem (hu.2 _) (hv.2 _)⟩
      inv_mem' := fun {u} hu => ⟨by rw [map_inv, hu.1, inv_one], fun q => by
        rw [hτ_inv]; exact N'.inv_mem (hu.2 _)⟩ }
  have hK_normal : K.Normal :=
    { conj_mem := fun w hw g => by
        refine ⟨by rw [map_mul, map_mul, map_inv, hw.1]; group, fun q => ?_⟩
        have hact_w : act w = 1 := by
          ext p
          simp [act, hw.1]
        have hact_wg : act (w * g⁻¹) q = act g⁻¹ q := by
          rw [map_mul, hact_w, one_mul]
        rw [mul_assoc, hτ_mul, hact_wg, hτ_mul, hτ_inv]
        simpa [mul_assoc] using
          (inferInstance : N'.Normal).conj_mem _ (hw.2 (act g⁻¹ q)) (τ g (act g⁻¹ q)) }
  have hker_le_K : π.ker ≤ K := by
    rw [← hR_ker]
    apply Subgroup.normalClosure_le_normal
    intro ρ hρ
    refine ⟨?_, hR₁_sub ρ hρ⟩
    rw [← MonoidHom.mem_ker, ← hR_ker]
    exact Subgroup.subset_normalClosure hρ
  have hker_le_N' : ψ.ker ≤ N' := by
    intro x hx
    have heval_ker : eval x ∈ π.ker := by
      rw [MonoidHom.mem_ker, ← hψ_val x]
      exact congrArg Subtype.val hx
    have hτ_mem : τ (eval x) q₀ ∈ N' := (hker_le_K heval_ker).2 q₀
    have hmk : QuotientGroup.mk' N' x = QuotientGroup.mk' N' (retract x) :=
      (DFunLike.congr_fun hretract_mk x).symm
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' N' x = 1
    rw [hmk]
    exact (QuotientGroup.eq_one_iff _).mpr hτ_mem
  exact Group.IsFinitelyPresented.of_surjective ψ hψ_surj
    ⟨R', hR'_fin, le_antisymm hN'_le hker_le_N'⟩

end OMA.P_mo_348652_R1_H1

theorem OMA.solution : OMA.R_mo_348652_R1.H1 := fun G _ _ H _ =>
  OMA.P_mo_348652_R1_H1.isFinitelyPresented_of_finiteIndex G H
