import OMAStatements.S_mo_99815
import Mathlib.Algebra.Module.LinearMap.FiniteRange
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Normed.Algebra.Basic

noncomputable section

open ContinuousLinearMap BoundedContinuousFunction

private abbrev H := ℕ →ᵇ ℂ
private abbrev Op := H →L[ℂ] H
private abbrev Big := (H × H) →L[ℂ] (H × H)
private abbrev Ambient := Big × Op

private theorem sz (f : Big) : (f - f).toLinearMap.HasFiniteRange := by simp

-- Pairs whose first component is, up to finite rank, diagonal with the second as lower block.
private def raw : Subalgebra ℂ Ambient where
  carrier := {p | ∃ a : Op, (p.1 - a.prodMap p.2).toLinearMap.HasFiniteRange}
  algebraMap_mem' z := ⟨algebraMap ℂ Op z, sz _⟩
  add_mem' := fun {p q} ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by
    have : (p.1 - a.prodMap p.2 + (q.1 - b.prodMap q.2)).toLinearMap.HasFiniteRange := ha.add hb
    rwa [← add_sub_add_comm] at this⟩
  mul_mem' := fun {p q} ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, by
    have : ((p.1 - a.prodMap p.2) * q.1 + a.prodMap p.2 * (q.1 - b.prodMap q.2)).toLinearMap.HasFiniteRange :=
      (ha.comp_right q.1.toLinearMap).add (hb.comp_left (a.prodMap p.2).toLinearMap)
    rwa [sub_mul, mul_sub, sub_add_sub_cancel] at this⟩

private abbrev A := raw.topologicalClosure

-- R duplicates the first coordinate, L drops it, and P = 1 - R * L has rank one.
private def R : Op := compContinuousCLM ℂ ℂ ⟨Nat.pred, by fun_prop⟩
private def L : Op := compContinuousCLM ℂ ℂ ⟨Nat.succ, by fun_prop⟩
private def P : Op := 1 - R * L
private theorem LR (x : H) : L (R x) = x := rfl

private def spike : H :=
  ofNormedAddCommGroupDiscrete (fun n => if n = 0 then 1 else 0) 1 fun n => by split <;> simp

private theorem not_surj_R : ¬ Function.Surjective R := fun h =>
  let ⟨_, hx⟩ := h spike
  one_ne_zero (α := ℂ) (congr($hx 0).symm.trans congr($hx 1))

private theorem Pc (f : Big) (i : H →L[ℂ] H × H) (j : H × H →L[ℂ] H) :
    (f + i ∘L P ∘L j - f).toLinearMap.HasFiniteRange := by
  rw [add_sub_cancel_left, show P = (toSpanSingleton ℂ spike).comp (evalCLM ℂ 0 - evalCLM ℂ 1) by
    ext x n; cases n <;> simp [P, R, L, spike]]
  exact ((LinearMap.HasFiniteRange.of_finite_dom.comp_right _).comp_right j.toLinearMap).comp_left
    i.toLinearMap

private def E (a b : Op) (T : Big) (h : (T - a.prodMap b).toLinearMap.HasFiniteRange) : A :=
  ⟨(T, b), raw.le_topologicalClosure ⟨a, h⟩⟩

private abbrev D (a b : Op) : A := E a b _ (sz (a.prodMap b))

-- An idempotent is in the closure of the units, and this persists under left multiplication.
private theorem key {B} [NormedRing B] [NormedAlgebra ℂ B] (a e : B) (he : e * e = e) {S : Set B}
    (h : ∀ u : Bˣ, a * u ∈ S) : a * e ∈ closure S := by
  have hm (z w : ℂ) (hzw : w * z = 1) : (e + z • (1 - e)) * (e + w • (1 - e)) = 1 := by
    simp [add_mul, mul_add, sub_mul, mul_sub, he, smul_smul, hzw]
  have := map_mem_closure (f := fun z : ℂ => a * (e + z • (1 - e))) (t := S) (by fun_prop)
    (dense_compl_singleton 0 0) fun z hz =>
      h ⟨_, _, hm z z⁻¹ (inv_mul_cancel₀ hz), hm z⁻¹ z (mul_inv_cancel₀ hz)⟩
  simpa using this

private theorem fp (f : Big) (hf : (f - 1).toLinearMap.HasFiniteRange) (hi : Function.Injective f) :
    Function.Surjective f := by
  have := Module.Finite.of_fg hf
  have hm (v) (hv : v ∈ (f - 1).range) : f v ∈ (f - 1).range := by
    simpa using add_mem (⟨v, rfl⟩ : (f - 1) v ∈ (f - 1).range) hv
  intro x
  obtain ⟨⟨v, _⟩, hv⟩ := LinearMap.injective_iff_surjective.mp
    (fun a b h => Subtype.ext (hi (congrArg Subtype.val h)) : Function.Injective (f.toLinearMap.restrict hm))
    ⟨f x - x, x, rfl⟩
  refine ⟨x - v, ?_⟩
  rw [map_sub, show f v = f x - x from congrArg Subtype.val hv, sub_sub_cancel]

private def corner (f : Big) : Op := fst ℂ H H ∘L f ∘L inl ℂ H H

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_99815.main) := by
  intro h
  let : CompleteSpace A := raw.isClosed_topologicalClosure.completeSpace_coe
  -- `r * s = 1`, and `r * D 1 0 = D R 0` is the element separating the two sides.
  let r := E R L (R.prodMap L + inl ℂ H H ∘L P ∘L snd ℂ H H) (Pc _ _ _)
  let s := E L R (L.prodMap R + inr ℂ H H ∘L P ∘L fst ℂ H H) (Pc _ _ _)
  have hrs : r * s = 1 := by
    refine Subtype.ext (Prod.ext (ContinuousLinearMap.ext fun x => ?_) rfl)
    show (R (L x.1 + 0) + P (R x.2 + P x.1), L (R x.2 + P x.1) + 0) = x
    simp [P, LR]
  have hr : r * D 1 0 = D R 0 := by
    refine Subtype.ext (Prod.ext (ContinuousLinearMap.ext fun x => ?_) (mul_zero _))
    show (R x.1 + P 0, L 0 + 0) = (R x.1, 0)
    simp
  have ht : D R 0 ∈ closure {x : A | IsUnit x} := by
    rw [← h A]
    exact ⟨key (D R 1) (D 1 0) rfl fun u => ⟨↑u⁻¹ * D L 1, by
      rw [mul_assoc, ← mul_assoc (D L 1), show D L 1 * D R 1 = 1 from rfl, one_mul, u.inv_mul]⟩,
      hr ▸ key r (D 1 0) rfl fun u => ⟨↑u⁻¹ * s, by simp [← mul_assoc, hrs]⟩⟩
  have : (D R 0 : Ambient) ∈ closure (closure ({x | IsUnit x} ∩ raw)) :=
    map_mem_closure continuous_subtype_val ht fun w hw =>
      (Units.isOpen (R := Ambient)).inter_closure ⟨hw.map A.val, w.2⟩
  rw [closure_closure] at this
  have hO := (Units.isOpen (R := Op)).preimage
    (by unfold corner; fun_prop : Continuous fun p : Ambient => 1 + (corner p.1 - R) * L)
  obtain ⟨p, hp, hu, a, ha⟩ := mem_closure_iff.mp this _ hO (show IsUnit (1 + (R - R) * L) by simp)
  -- A unit `p` of `raw` near `D R 0` would make `R` surjective.
  have hav (x : H) : (1 + (corner p.1 - R) * L) (R x) = corner p.1 x := by simp [LR]
  have hv := isUnit_iff_bijective.mp hp
  let g := (corner p.1).prodMap p.2
  have hg : Function.Injective g :=
    (show Function.Injective (corner p.1) from fun x y h => Function.LeftInverse.injective LR
      (hv.1 ((hav x).trans (h.trans (hav y).symm)))).prodMap
      (isUnit_iff_bijective.mp (hu.map (RingHom.snd Big Op))).1
  have hK : (g - p.1).toLinearMap.HasFiniteRange := by
    let q := (inl ℂ H H ∘L fst ℂ H H).toLinearMap
    refine (congrArg LinearMap.HasFiniteRange ?_).mp (((ha.comp_right q).comp_left q).sub ha)
    refine LinearMap.ext fun x => Prod.ext ?_ ?_ <;> simp [q, g, corner]
  obtain ⟨u, hu1⟩ := hu.map (RingHom.fst Big Op)
  have hk : (↑u⁻¹ * g - 1).toLinearMap.HasFiniteRange := by
    rw [← u.inv_mul, hu1, ← mul_sub]
    exact hK.comp_left _
  have hw := (isUnit_iff_bijective.mp u⁻¹.isUnit).1
  refine not_surj_R fun y => ?_
  obtain ⟨x, hx⟩ := fp _ hk (hw.comp hg) (u⁻¹.1 ((1 + (corner p.1 - R) * L) y, 0))
  exact ⟨x.1, hv.1 ((hav _).trans (congrArg Prod.fst (hw hx)))⟩

end
