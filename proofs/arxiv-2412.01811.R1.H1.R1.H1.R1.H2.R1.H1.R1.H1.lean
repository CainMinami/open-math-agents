import OMAReductions.R_arxiv_2412_01811_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! A finite set of determining evaluations gives an actual basis of local sections. -/

open Set OMA.S_arxiv_2412_01811
open scoped BigOperators ContDiff Manifold

set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_arxiv_2412_01811_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  classical
  intro n X _ _ U D hU ht hn
  obtain ⟨T,hT⟩ := ht
  let V : Submodule ℂ (X → ℂ) :=
    { carrier := {g | ∃ h, IsSection U D h ∧ ∀ x, atPoint h x = g x}
      zero_mem' := by
        refine ⟨fun _ _ => 0, ⟨fun _ => differentiableOn_const _,?_⟩,fun _ => rfl⟩
        intro a b x hx
        exact (mul_zero _).symm
      add_mem' := by
        rintro _ _ ⟨h,hh,eh⟩ ⟨k,hk,ek⟩
        refine ⟨fun a z => h a z + k a z, ⟨fun a => (hh.1 a).add (hk.1 a),?_⟩,?_⟩
        · intro a b x hx
          simp only [hh.2 a b x hx,hk.2 a b x hx,mul_add]
        · intro x
          exact congrArg₂ (· + ·) (eh x) (ek x)
      smul_mem' := by
        rintro c _ ⟨h,hh,eh⟩
        refine ⟨fun a z => c * h a z, ⟨fun a => (hh.1 a).const_mul c,?_⟩,?_⟩
        · intro a b x hx
          dsimp only
          rw [hh.2 a b x hx]
          ring
        · intro x
          exact congrArg (c * ·) (eh x) }
  let E : V →ₗ[ℂ] (↥T → ℂ) :=
    { toFun := fun f x => f.val x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective E := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro f hf
    obtain ⟨h,hh,eh⟩ := f.property
    have hz := hT h hh fun x hx => (eh x).trans (congrFun hf ⟨x,hx⟩)
    exact Subtype.ext (funext fun x => (eh x).symm.trans (hz x))
  let : FiniteDimensional ℂ V := FiniteDimensional.of_injective E hinj
  have : Nontrivial V := by
    obtain ⟨h,hh,x,hx⟩ := hn
    let f : V := ⟨atPoint h, h,hh,fun _ => rfl⟩
    exact ⟨⟨f,0,fun e => hx (congrFun (congrArg Subtype.val e) x)⟩⟩
  let k := Module.finrank ℂ V
  let B : Module.Basis (Fin k) ℂ V := Module.finBasis ℂ V
  have hb (i : Fin k) : ∃ h, IsSection U D h ∧ ∀ x, atPoint h x = (B i).val x :=
    (B i).property
  choose a ha ea using hb
  have ev (c : Fin k → ℂ) (x : X) :
      (B.equivFun.symm c).val x = ∑ i, c i * atPoint (a i) x := by
    rw [B.equivFun_symm_apply]
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
      Pi.smul_apply, smul_eq_mul, ea]
  refine ⟨k,a,Module.finrank_pos,ha,?_⟩
  intro h hh
  let f : V := ⟨atPoint h,h,hh,fun _ => rfl⟩
  refine ⟨B.equivFun f,?_,?_⟩
  · rintro b _ ⟨x,hx,rfl⟩
    have hx' : x ∈ U b ∩ U x := ⟨hx,(hU x).2.1⟩
    have et := ev (B.equivFun f) x
    rw [B.equivFun.symm_apply_apply] at et
    change atPoint h x = _ at et
    calc
      _ = D b x (chartAt (Coordinates n) b x) * atPoint h x := hh.2 b x x hx'
      _ = _ := by
        rw [et, Finset.mul_sum]
        unfold combine
        apply Finset.sum_congr rfl
        intro i _
        rw [(ha i).2 b x x hx']
        unfold atPoint
        ring
  · intro c hc
    apply B.equivFun.symm.injective
    rw [B.equivFun.symm_apply_apply]
    apply Subtype.ext
    funext x
    rw [ev]
    exact (hc x _ ⟨x,(hU x).2.1,rfl⟩).symm

