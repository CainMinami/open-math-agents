import OMAStatements.S_mo_413403_c2
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Moment uniqueness for translates

Source: https://mathoverflow.net/questions/413403
The sampled translates give every power of a separating real coordinate
against a fixed weighted density. The kernel of a continuous functional is
closed, so Stone-Weierstrass extends the vanishing to every continuous test.
-/

open MeasureTheory Set OMA.S_mo_413403_c2

namespace OMA.P_mo_413403_c2

theorem moments {T : Type} [TopologicalSpace T] [CompactSpace T]
    [MeasurableSpace T] [BorelSpace T] {μ : Measure T} {f : T → ℂ} (hf : Integrable f μ)
    (u : C(T, ℂ)) (hstar : star u = u) (hu : Function.Injective u)
    (hm : ∀ n : ℕ, (∫ t, u t ^ n * f t ∂μ) = 0) (v : C(T, ℂ)) :
    (∫ t, v t * f t ∂μ) = 0 := by
  have hi (h : C(T, ℂ)) : Integrable (fun t => h t * f t) μ :=
    hf.bdd_mul h.continuous.aestronglyMeasurable (Filter.Eventually.of_forall h.norm_coe_le_norm)
  let L : C(T, ℂ) →ₗ[ℂ] ℂ := {
    toFun h := ∫ t, h t * f t ∂μ
    map_add' h k := by
      simpa only [ContinuousMap.add_apply, add_mul] using
        integral_add (hi h) (hi k)
    map_smul' a h := by
      simpa only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc] using
        integral_const_mul a (fun t => h t * f t) (μ := μ) }
  have bd (h : C(T, ℂ)) : ‖L h‖ ≤ (∫ t, ‖f t‖ ∂μ) * ‖h‖ := by
    rw [mul_comm, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (f := fun t => h t * f t) (hf.norm.const_mul ‖h‖)
      (Filter.Eventually.of_forall fun t => (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (h.norm_coe_le_norm t) (norm_nonneg _)))
  let A := StarAlgebra.adjoin ℂ ({u} : Set C(T, ℂ))
  have hsep : A.SeparatesPoints := fun p q hpq =>
    ⟨u, ⟨u, StarAlgebra.self_mem_adjoin_singleton ℂ u, rfl⟩, hu.ne hpq⟩
  have hcl : v ∈ closure (A : Set C(T, ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe,
      ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep]
    exact Set.mem_univ _
  refine closure_minimal ?_ (L.mkContinuous _ bd).isClosed_ker hcl
  change A.toSubalgebra.toSubmodule ≤ LinearMap.ker L
  simp only [A, StarAlgebra.adjoin_toSubalgebra, Set.star_singleton, hstar, Set.union_self,
    Algebra.adjoin_eq_span, Submodule.span_le]
  exact fun _ hy => (Submonoid.mem_closure_singleton.mp hy).elim fun n h =>
    h ▸ (show u ^ n ∈ LinearMap.ker L from hm n)

theorem kernel_rec (A d : ℝ) (B : ℂ) (h : ℂ → ℂ)
    (hp : ∀ z : ℂ, h (z - (d : ℂ)) = h z) (t : ℝ) :
    quadraticKernel A B h (t - (d : ℂ)) =
    Complex.exp (A * (d : ℂ) ^ 2 - B * d) * (Real.exp (-2 * A * d * t) : ℂ) *
      quadraticKernel A B h t := by
  rw [quadraticKernel, hp, quadraticKernel, Complex.ofReal_exp, ← Complex.exp_add,
    ← mul_assoc, ← Complex.exp_add]
  push_cast
  congr 2
  ring

end OMA.P_mo_413403_c2

open OMA.P_mo_413403_c2

theorem OMA.solution : type_of% @OMA.S_mo_413403_c2.main := by
  refine (and_iff_left_of_imp ?_).mpr ?_
  · intro sampling lo hi μ f hf A d B h hA hd hh hn hp
    refine sampling lo hi μ f hf (quadraticKernel A B h) ?_
      (fun t ht => mul_ne_zero (Complex.exp_ne_zero _) (hn t ht))
      d (fun t => Real.exp (-2 * A * d * t)) (by fun_prop) ?_
      (Real.exp (2 * A * d ^ 2)) (Real.exp_pos _).ne' ?_ _ (Complex.exp_ne_zero _)
      (kernel_rec A d B h hp)
    · exact (show Continuous (fun z : ℂ => Complex.exp (A * z ^ 2 + B * z)) by fun_prop).mul hh
    · exact fun _ _ _ _ he => mul_left_cancel₀ (mul_ne_zero
        (mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0) hA) hd) (Real.exp_injective he)
    · exact fun t => (congrArg Real.exp (show -2 * A * d * (t - d) =
        2 * A * d ^ 2 + -2 * A * d * t by ring)).trans (Real.exp_add _ _)
  intro a b μ f hf g hg hn d u hu hinj r hr hshift β hb hrec hs z
  have rep (n : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ ∀ t : ℝ,
        g ((t : ℂ) - n * (d : ℂ)) = c * (u t : ℂ) ^ n * g t := by
    induction n
    case zero => exact ⟨1, one_ne_zero, fun t => by simp⟩
    case succ n ih =>
      obtain ⟨c, hc, h⟩ := ih
      refine ⟨c * (r : ℂ) ^ n * β, mul_ne_zero (mul_ne_zero hc
        (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr))) hb, fun t => ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul, add_comm _ (d : ℂ), ← sub_sub,
        ← Complex.ofReal_sub, h, hshift, Complex.ofReal_mul, mul_pow, Complex.ofReal_sub, hrec, pow_succ]
      ring
  have hm (n : ℕ) : (∫ t in Icc a b, (u t : ℂ) ^ n * (g t * f t) ∂μ) = 0 := by
    obtain ⟨c, hc, h⟩ := rep n
    exact (mul_eq_zero.mp (show c * (∫ t in Icc a b,
      (u t : ℂ) ^ n * (g t * f t) ∂μ) = 0 by
        simpa only [h, mul_assoc, integral_const_mul] using hs n)).resolve_left hc
  let U : C(Icc a b, ℂ) := ⟨fun t => (u t : ℂ), by fun_prop⟩
  let W : C(Icc a b, ℂ) := ⟨fun t => g t, by fun_prop⟩
  let H : C(Icc a b, ℂ) := ⟨fun t => g (t - z) / g t,
    (show Continuous (fun t : Icc a b => g (t - z)) by fun_prop).div W.continuous (fun t => hn t t.2)⟩
  have hU : star U = U := ContinuousMap.ext fun t => by simp [U]
  have hi : Function.Injective U := fun x y h =>
    Subtype.ext (hinj x.2 y.2 (Complex.ofReal_injective h))
  have hfw := (integrableOn_iff_comap_subtypeVal measurableSet_Icc |>.mp hf).bdd_mul
    W.continuous.aestronglyMeasurable (Filter.Eventually.of_forall W.norm_coe_le_norm)
  have hzero := moments hfw U hU hi (fun n =>
    (integral_subtype_comap (μ := μ) (measurableSet_Icc (a := a) (b := b))
      (fun t => (u t : ℂ) ^ n * (g t * f t))).trans (hm n)) H
  rw [← integral_subtype_comap measurableSet_Icc]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall ?_)) hzero
  exact fun t => show g (t - z) * f t = g (t - z) / g t * (g t * f t) by
    rw [← mul_assoc, div_mul_cancel₀ _ (hn t t.2)]
