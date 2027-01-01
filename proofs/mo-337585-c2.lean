import OMAStatements.S_mo_337585_c2
import Mathlib

namespace PA337585
open Metric OMA.S_mo_337585_c2

lemma inner_pres {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : sphere (0 : E) 1 → sphere (0 : E) 1) (hf : Isometry f) (x y : sphere (0 : E) 1) :
    inner ℝ (f x : E) (f y : E) = inner ℝ (x : E) (y : E) := by
  have h := hf.dist_eq x y
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm] at h
  have h1 := norm_sub_sq_real (f x : E) (f y : E)
  have h2 := norm_sub_sq_real (x : E) (y : E)
  have n : ∀ z : sphere (0 : E) 1, ‖(z : E)‖ = 1 := fun z => by simp
  rw [n, n] at h1 h2
  rw [h] at h1
  linarith

lemma antipode {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MulAction G (sphere (0 : E) 1)] (h : FreeIsometric G E) (t : G) (ht : t ^ 2 = 1) (h1 : t ≠ 1)
    (x : sphere (0 : E) 1) : ((t • x : sphere (0 : E) 1) : E) = -(x : E) := by
  by_contra hne
  have h0 : (x : E) + ((t • x : sphere (0 : E) 1) : E) ≠ 0 := fun h => hne (by
    rw [add_comm] at h; exact eq_neg_of_add_eq_zero_left h)
  have hn : ‖(x : E) + ((t • x : sphere (0 : E) 1) : E)‖ ≠ 0 := norm_ne_zero_iff.2 h0
  set c := ‖(x : E) + ((t • x : sphere (0 : E) 1) : E)‖ with hc
  let m : sphere (0 : E) 1 := ⟨c⁻¹ • ((x : E) + ((t • x : sphere (0 : E) 1) : E)), by
    rw [mem_sphere_zero_iff_norm, norm_smul, ← hc, norm_inv, Real.norm_eq_abs, abs_of_nonneg (by rw [hc]; positivity)]
    exact inv_mul_cancel₀ hn⟩
  have tt : ∀ y : sphere (0 : E) 1, t • t • y = y := fun y => by
    rw [smul_smul, ← pow_two, ht, one_smul]
  have ip := inner_pres (fun y => t • y) (h.1 t)
  have key : ∀ y : sphere (0 : E) 1,
      inner ℝ ((t • m : sphere (0 : E) 1) : E) (y : E) = inner ℝ (m : E) (y : E) := by
    intro y
    have e1 := ip m (t • y)
    have e2 := ip x (t • y)
    have e3 := ip x y
    simp only [tt] at e1 e2 e3
    rw [e1]
    change inner ℝ (c⁻¹ • _) _ = inner ℝ (c⁻¹ • _) _
    rw [real_inner_smul_left, real_inner_smul_left, inner_add_left, inner_add_left, e3, ← e2, add_comm]
  have hm : t • m = m := by
    have e1 := key (t • m)
    have e2 := key m
    have n : ∀ z : sphere (0 : E) 1, ‖(z : E)‖ = 1 := fun z => by simp
    apply Subtype.ext
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
    rw [inner_sub_right, inner_sub_left, inner_sub_left]
    rw [e1, e2]; ring
  exact h1 (h.2 t m hm)

lemma central {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    [MulAction G (sphere (0 : E) 1)] (h : FreeIsometric G E) (t : G) (ht : t ^ 2 = 1) (h1 : t ≠ 1)
    (g : G) : t * g = g * t := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let x : sphere (0 : E) 1 := ⟨(‖v‖)⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)⟩
  have hc : (g⁻¹ * t * g) ^ 2 = 1 := by
    have : (g⁻¹ * t * g) ^ 2 = g⁻¹ * t ^ 2 * g := by simp [pow_two, mul_assoc]
    rw [this, ht]; simp
  have hc1 : g⁻¹ * t * g ≠ 1 := fun e => h1 (by
    have : t = g * (g⁻¹ * t * g) * g⁻¹ := by group
    rw [this, e]; simp)
  have e : t • x = (g⁻¹ * t * g) • x := Subtype.ext (by
    rw [antipode h t ht h1, antipode h _ hc hc1])
  have e2 : (t⁻¹ * (g⁻¹ * t * g)) • x = x := by
    rw [mul_smul, ← e, smul_smul]; simp
  have e3 := h.2 _ _ e2
  have e4 : g⁻¹ * t * g = t := (inv_mul_eq_one.1 e3).symm
  calc t * g = g * (g⁻¹ * t * g) := by group
    _ = g * t := by rw [e4]

end PA337585

open Metric OMA.S_mo_337585_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_337585_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G E _ _ _ _ _ h t ht h1
    exact ⟨PA337585.antipode h t ht h1, PA337585.central h t ht h1⟩
  · intro E _ _ _ _ h
    have := PA337585.central h (Equiv.swap 0 1) (by decide) (by decide) (Equiv.swap 1 2)
    revert this; decide
  · intro k
    have tn : ∀ a : ZMod 6, ‖((ZMod.toCircle a : Circle) : ℂ)‖ = 1 := fun a => Circle.norm_coe _
    let act : MulAction (Multiplicative (ZMod 6)) (sphere (0 : EuclideanSpace ℂ (Fin k)) 1) :=
      { smul := fun g x => ⟨((ZMod.toCircle g.toAdd : Circle) : ℂ) • (x : EuclideanSpace ℂ (Fin k)), by
          rw [mem_sphere_zero_iff_norm, norm_smul, tn]; simp⟩
        one_smul := fun x => Subtype.ext (by
          change ((ZMod.toCircle (0 : ZMod 6) : Circle) : ℂ) • (x : EuclideanSpace ℂ (Fin k)) = x
          simp)
        mul_smul := fun g h x => Subtype.ext (by
          change ((ZMod.toCircle (g.toAdd + h.toAdd) : Circle) : ℂ) • (x : EuclideanSpace ℂ (Fin k)) =
            ((ZMod.toCircle g.toAdd : Circle) : ℂ) • ((ZMod.toCircle h.toAdd : Circle) : ℂ) • (x : EuclideanSpace ℂ (Fin k))
          rw [AddChar.map_add_eq_mul, smul_smul]; simp) }
    have sm : ∀ (g : Multiplicative (ZMod 6)) (x : sphere (0 : EuclideanSpace ℂ (Fin k)) 1),
        ((g • x : sphere (0 : EuclideanSpace ℂ (Fin k)) 1) : EuclideanSpace ℂ (Fin k)) =
          ((ZMod.toCircle g.toAdd : Circle) : ℂ) • (x : EuclideanSpace ℂ (Fin k)) := fun _ _ => rfl
    refine ⟨act, ?_, ?_⟩
    · intro g
      refine Isometry.of_dist_eq fun x y => ?_
      rw [Subtype.dist_eq, Subtype.dist_eq, sm, sm, dist_smul₀, tn, one_mul]
    · intro g x hx
      have h := congrArg Subtype.val hx
      rw [sm] at h
      have hx0 : (x : EuclideanSpace ℂ (Fin k)) ≠ 0 := by
        intro h0
        have := x.2
        rw [mem_sphere_zero_iff_norm, h0] at this
        simp at this
      have h2 : (((ZMod.toCircle g.toAdd : Circle) : ℂ) - 1) • (x : EuclideanSpace ℂ (Fin k)) = 0 := by
        rw [sub_smul, h, one_smul, sub_self]
      have h3 := (smul_eq_zero.1 h2).resolve_right hx0
      have h4 : ZMod.toCircle g.toAdd = ZMod.toCircle (0 : ZMod 6) := by
        apply Circle.ext; rw [sub_eq_zero.1 h3]; simp
      exact Multiplicative.toAdd.injective (ZMod.injective_toCircle h4)
