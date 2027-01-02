import OMAStatements.S_mo_263675_c2
import Mathlib

namespace W263675

open OMA.S_mo_263675_c2

theorem yukawa {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Q : E →L[ℂ] E →L[ℂ] ℂ) (U : Set ℂ) (z : ℂ → E) (hU : IsOpen U) (hz : DifferentiableOn ℂ z U)
    (h2 : ∀ s ∈ U, Q (z s) (deriv (deriv z) s) = 0) (s : ℂ) (hs : s ∈ U) :
    Q (deriv z s) (deriv (deriv z) s) = -Q (z s) (deriv (deriv (deriv z)) s) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  have hz1 : DifferentiableOn ℂ (deriv z) U := hz.deriv hU
  have hz2 : DifferentiableOn ℂ (deriv (deriv z)) U := hz1.deriv hU
  have hn : U ∈ nhds s := hU.mem_nhds hs
  have da : HasDerivAt z (deriv z s) s := ((hz s hs).differentiableAt hn).hasDerivAt
  have db : HasDerivAt (deriv (deriv z)) (deriv (deriv (deriv z)) s) s :=
    ((hz2 s hs).differentiableAt hn).hasDerivAt
  have hd := ContinuousLinearMap.hasDerivAt_of_bilinear (B := Q) (fun _ => da) (fun _ => db)
  have heq : (fun t => Q (z t) (deriv (deriv z) t)) =ᶠ[nhds s] fun _ => (0 : ℂ) := by
    filter_upwards [hn] with t ht using h2 t ht
  have h0 := (hd.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_const s (0 : ℂ))
  linear_combination h0

end W263675

theorem OMA.solution : type_of% @OMA.S_mo_263675_c2.main := by
  intro E _ _ _ hdim Q hskew hnd U z hU hz h1 h2 s hs
  have hY := W263675.yukawa Q U z hU hz h2 s hs
  have hQQ : ∀ u : E, Q u u = 0 := fun u => by
    have := hskew u u
    linear_combination this / 2
  set z0 := z s
  set z1 := deriv z s
  set z2 := deriv (deriv z) s
  set z3 := deriv (deriv (deriv z)) s
  have e01 : Q z0 z1 = 0 := h1 s hs
  have e02 : Q z0 z2 = 0 := h2 s hs
  constructor
  · intro hli hY0
    have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp [hdim])
    have hzero : ((Q z0 : E →L[ℂ] ℂ) : E →ₗ[ℂ] ℂ) = 0 := by
      apply LinearMap.ext_on_range hspan
      intro i
      fin_cases i
      · simp [hQQ]
      · simpa using e01
      · simpa using e02
      · simpa using hY0
    have hz0 : z0 = 0 := hnd z0 (fun v => by
      have := LinearMap.congr_fun hzero v
      simpa using this)
    exact hli.ne_zero 0 (by simpa using hz0)
  · intro hY0
    rw [Fintype.linearIndependent_iff]
    intro g hg
    replace hg : g 0 • z0 + g 1 • z1 + g 2 • z2 + g 3 • z3 = 0 := by
      simpa [Fin.sum_univ_four] using hg
    have k0 := congrArg (Q z0) hg
    have k1 := congrArg (Q z1) hg
    have k2 := congrArg (Q z2) hg
    simp only [map_add, map_smul, smul_eq_mul, map_zero] at k0 k1 k2
    have a10 : Q z1 z0 = 0 := by rw [hskew, e01, neg_zero]
    have a20 : Q z2 z0 = 0 := by rw [hskew, e02, neg_zero]
    have a21 : Q z2 z1 = Q z0 z3 := by rw [hskew, hY, neg_neg]
    rw [hQQ, e01, e02] at k0
    rw [a10, hQQ, hY] at k1
    rw [a20, a21, hQQ] at k2
    have g3 : g 3 = 0 := by
      have : g 3 * Q z0 z3 = 0 := by linear_combination k0
      exact (mul_eq_zero.mp this).resolve_right hY0
    have g2 : g 2 = 0 := by
      have : g 2 * Q z0 z3 = 0 := by
        have := k1; rw [g3] at this; linear_combination -this
      exact (mul_eq_zero.mp this).resolve_right hY0
    have g1 : g 1 = 0 := by
      have : g 1 * Q z0 z3 = 0 := by
        have := k2; rw [g3, g2] at this; linear_combination this
      exact (mul_eq_zero.mp this).resolve_right hY0
    have hz0 : z0 ≠ 0 := by
      intro h; apply hY0; rw [h]; simp
    have g0 : g 0 = 0 := by
      rw [g1, g2, g3] at hg
      simp only [zero_smul, add_zero] at hg
      exact (smul_eq_zero.mp hg).resolve_right hz0
    intro i; fin_cases i <;> assumption
