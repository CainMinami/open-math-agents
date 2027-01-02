import OMAStatements.S_mo_467983_c2
import Mathlib

namespace P467983
open OMA.S_mo_467983_c2

section
variable {R T : Type} [CommRing R] [AddCommGroup T] [Module R T]

lemma mem_inv (σ : T ≃ₗ[R] T) (x : T) : x ∈ inv σ ↔ mon σ x = 0 := by
  show σ x = x ↔ σ x - x = 0
  exact sub_eq_zero.symm

noncomputable def quotEquiv {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (K : Submodule R M) (hK : K = LinearMap.ker f) (hf : Function.Surjective f) :
    (M ⧸ K) ≃ₗ[R] N :=
  (Submodule.quotEquivOfEq _ _ hK).trans (f.quotKerEquivOfSurjective hf)

variable (σ : T ≃ₗ[R] T) (h : IsToric σ)

def n0 : T →ₗ[R] inv σ := (mon σ).codRestrict (inv σ) fun x => (mem_inv σ _).2 (h.sq x)

include h in
lemma part1 : ∃ n : (T ⧸ inv σ) →ₗ[R] inv σ, (∀ x : T, (n (Submodule.Quotient.mk x) : T) = mon σ x) ∧
      Function.Injective n ∧ LinearMap.range n = (LinearMap.range (mon σ)).submoduleOf (inv σ) := by
  have hle : inv σ ≤ LinearMap.ker (n0 σ h) := fun x hx =>
    LinearMap.mem_ker.2 (Subtype.ext ((mem_inv σ x).1 hx))
  refine ⟨(inv σ).liftQ (n0 σ h) hle, fun x => rfl, ?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot]
    intro x hx
    exact (mem_inv σ x).2 (congrArg Subtype.val hx)
  · rw [Submodule.range_liftQ]
    ext w
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x, rfl⟩
    · rintro ⟨x, hx⟩; exact ⟨x, Subtype.ext hx⟩

variable [IsDomain R] [Module.IsTorsionFree R T]

include h in
lemma part2 : ∃ e : Phi σ ≃ₗ[R] Submodule.torsion R (T ⧸ LinearMap.range (mon σ)),
      ∀ w : inv σ, (e (Submodule.Quotient.mk w) : T ⧸ LinearMap.range (mon σ)) = Submodule.Quotient.mk (w : T) := by
  let f : inv σ →ₗ[R] Submodule.torsion R (T ⧸ LinearMap.range (mon σ)) :=
    ((Submodule.mkQ _).comp (inv σ).subtype).codRestrict _ fun w => by
      obtain ⟨a, ha, hw⟩ := h.toric w w.2
      rw [Submodule.mem_torsion_iff]
      exact ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩, (Submodule.Quotient.mk_eq_zero _).2 hw⟩
  refine ⟨quotEquiv f _ ?_ ?_, fun w => rfl⟩
  · ext w
    rw [LinearMap.mem_ker, ← Subtype.coe_inj]
    exact (Submodule.Quotient.mk_eq_zero (LinearMap.range (mon σ))).symm
  · rintro ⟨q, hq⟩
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      rw [Submodule.mem_torsion_iff] at hq
      obtain ⟨a, ha⟩ := hq
      obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero (LinearMap.range (mon σ))).1 ha
      have h1 : (a : R) • mon σ x = 0 := by
        have h2 : mon σ ((a : R) • x) = 0 := by
          rw [← h.sq y]; exact congrArg _ hy.symm
        rwa [map_smul] at h2
      have h3 : mon σ x = 0 := (smul_eq_zero.1 h1).resolve_left (nonZeroDivisors.coe_ne_zero a)
      exact ⟨⟨x, (mem_inv σ x).2 h3⟩, rfl⟩

include h in
lemma part3 (a : R) (ha : a ≠ 0) : Nonempty
      ((LinearMap.ker (monMod σ a) ⧸ ((inv σ).map (Submodule.mkQ (mul T a))).submoduleOf (LinearMap.ker (monMod σ a)))
        ≃ₗ[R] Submodule.torsionBy R (Phi σ) a) := by
  let S : Submodule R T := (mul T a).comap (mon σ)
  have hS : ∀ x : S, ∃ y : T, a • y = mon σ x := fun x => x.2
  choose y hy using hS
  have cancel : ∀ u v : T, a • u = a • v → u = v := fun u v huv => by
    have : a • (u - v) = 0 := by rw [smul_sub, huv, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left ha)
  have hinv : ∀ x, y x ∈ inv σ := fun x => (mem_inv σ _).2 (cancel _ _ (by
    rw [← map_smul, hy, h.sq, smul_zero]))
  let g : S →ₗ[R] inv σ :=
    { toFun := fun x => ⟨y x, hinv x⟩
      map_add' := fun u v => Subtype.ext (cancel _ _ (by
        show a • y (u + v) = a • (y u + y v)
        rw [smul_add, hy, hy, hy]; exact map_add (mon σ) _ _))
      map_smul' := fun c u => Subtype.ext (cancel _ _ (by
        show a • y (c • u) = a • (c • y u)
        rw [smul_comm, hy, hy]; exact map_smul (mon σ) _ _)) }
  let f2 : S →ₗ[R] Submodule.torsionBy R (Phi σ) a :=
    ((Submodule.mkQ _).comp g).codRestrict _ fun x => by
      rw [Submodule.mem_torsionBy_iff]
      exact (Submodule.Quotient.mk_eq_zero ((LinearMap.range (mon σ)).submoduleOf (inv σ))).2 ⟨x, (hy x).symm⟩
  let f1 : S →ₗ[R] LinearMap.ker (monMod σ a) :=
    ((Submodule.mkQ (mul T a)).comp S.subtype).codRestrict _ fun x =>
      (Submodule.Quotient.mk_eq_zero (mul T a)).2 x.2
  have hf2 : Function.Surjective f2 := by
    rintro ⟨q, hq⟩
    induction q using Submodule.Quotient.induction_on with
    | _ w =>
      rw [Submodule.mem_torsionBy_iff] at hq
      obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero ((LinearMap.range (mon σ)).submoduleOf (inv σ))).1 hq
      have hx' : mon σ x = a • (w : T) := hx
      refine ⟨⟨x, ⟨w, hx'.symm⟩⟩, Subtype.ext (congrArg Submodule.Quotient.mk (Subtype.ext ?_))⟩
      exact cancel _ _ ((hy _).trans hx')
  have hf1 : Function.Surjective f1 := by
    rintro ⟨q, hq⟩
    induction q using Submodule.Quotient.induction_on with
    | _ x => exact ⟨⟨x, (Submodule.Quotient.mk_eq_zero (mul T a)).1 hq⟩, rfl⟩
  have hk : LinearMap.ker ((Submodule.mkQ (((inv σ).map (Submodule.mkQ (mul T a))).submoduleOf
      (LinearMap.ker (monMod σ a)))).comp f1) = LinearMap.ker f2 := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, ← Subtype.coe_inj]
    refine Iff.trans ?_ (Submodule.Quotient.mk_eq_zero ((LinearMap.range (mon σ)).submoduleOf (inv σ))).symm
    constructor
    · rintro ⟨w, hw, hwx⟩
      obtain ⟨z, hz⟩ := (Submodule.Quotient.eq (mul T a)).1 hwx
      have hz' : a • z = w - x := hz
      refine ⟨-z, cancel _ _ ?_⟩
      show a • mon σ (-z) = a • y x
      rw [hy, ← map_smul, smul_neg, hz', map_neg, map_sub, (mem_inv σ w).1 hw]; simp
    · rintro ⟨z, hz⟩
      have hz' : mon σ z = y x := hz
      refine ⟨x - a • z, (mem_inv σ _).2 ?_, (Submodule.Quotient.eq (mul T a)).2 ⟨-z, ?_⟩⟩
      · rw [map_sub, map_smul, hz', hy, sub_self]
      · show a • (-z) = (x - a • z) - x
        rw [smul_neg]; abel
  exact ⟨(quotEquiv ((Submodule.mkQ _).comp f1) _ rfl ((Submodule.mkQ_surjective _).comp hf1)).symm.trans
    (quotEquiv f2 _ hk hf2)⟩
end

end P467983

theorem OMA.solution : type_of% @OMA.S_mo_467983_c2.main := by
  intro R T _ _ _ _ _ _ _ σ h
  exact ⟨P467983.part1 σ h, P467983.part2 σ h, fun a ha => P467983.part3 σ h a ha⟩
